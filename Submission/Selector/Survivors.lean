import Submission.Selector.Planner
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

/-! # Surviving free volume

The exact-mass selector cancels every odd type `h = (h_i)` whose binomial mass
`π(h) = 3^(-L) ∏ 2^(h_i) C(n, h_i)` is at least `2^(-θL)`. The residual calls run only on
the difference sets `S` that survive. Grouping by type bounds their incidence weight:
`∑_{S survives} 2^|S| ≤ (n+1)^d · 3^L · 2^(-θL) ≤ (n+1)^d · B`
(`research/dft_path_review/transfer.md`, "Mask and endpoint costs").

A difference set over `d` blocks of length `n` is a function `S : Fin d → Finset (Fin n)`;
its type is `i ↦ |S i|`. `sum_by_type` is the exact grouping and `survivor_sum_le` the bound
for any type predicate whose terms are small. `three_pow_le_budget` is the last step:
`3^L · 2^(-θL) ≤ 2^β` follows from the planner's length test. -/

namespace Selector.Survivors

open Finset

variable {d n : ℕ}

/-- The type of a difference set: the size of its trace on each block. -/
def type (S : Fin d → Finset (Fin n)) : Fin d → ℕ := fun i => (S i).card

/-- Sets of type `h` are exactly the products of the `h i`-subsets. -/
lemma fiber_eq (h : Fin d → ℕ) :
    (Fintype.piFinset (fun _ : Fin d => (univ : Finset (Finset (Fin n))))).filter
        (fun S => type S = h) =
      Fintype.piFinset (fun i => powersetCard (h i) (univ : Finset (Fin n))) := by
  ext S
  simp [type, mem_powersetCard, funext_iff]

/-- Grouping a type-dependent sum of `∏ 2^|S i|` by type. -/
theorem sum_by_type (G : (Fin d → ℕ) → Prop) [DecidablePred G] :
    ∑ S ∈ Fintype.piFinset (fun _ : Fin d => (univ : Finset (Finset (Fin n)))),
        (if G (type S) then ∏ i, 2 ^ (S i).card else 0) =
      ∑ h ∈ Fintype.piFinset (fun _ : Fin d => range (n + 1)),
        (if G h then ∏ i, (n.choose (h i) * 2 ^ (h i)) else 0) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := type)
    (t := Fintype.piFinset (fun _ : Fin d => range (n + 1)))]
  · apply Finset.sum_congr rfl
    intro h _
    rw [fiber_eq]
    by_cases hG : G h
    · have : ∀ S ∈ Fintype.piFinset (fun i => powersetCard (h i) (univ : Finset (Fin n))),
          (if G (type S) then ∏ i, 2 ^ (S i).card else 0) = ∏ i, 2 ^ (h i) := by
        intro S hS
        have hT : type S = h := by
          have := (fiber_eq (n := n) h).symm ▸ hS
          exact (Finset.mem_filter.mp this).2
        have hG' : G (type S) := hT ▸ hG
        simp only [hG', ↓reduceIte]
        apply Finset.prod_congr rfl
        intro i _; rw [← hT]; rfl
      simp only [hG, ↓reduceIte]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Fintype.card_piFinset,
        smul_eq_mul, Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    · simp only [hG, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro S hS
      have hT : type S = h := by
        have := (fiber_eq (n := n) h).symm ▸ hS
        exact (Finset.mem_filter.mp this).2
      have hG' : ¬ G (type S) := hT ▸ hG
      simp only [hG', ↓reduceIte]
  · intro S _
    simp only [Fintype.mem_piFinset, mem_range]
    intro i
    have := card_le_univ (S i)
    simp only [Fintype.card_fin] at this
    exact Nat.lt_succ_of_le this

/-- **Surviving incidence bound.** If every type passing `G` has
`∏ C(n,h_i) 2^(h_i) ≤ τ · 3^(d n)` (mass below `τ`), then
`∑_{S : G (type S)} ∏ 2^|S i| ≤ (n+1)^d · 3^(d n) · τ`. -/
theorem survivor_sum_le (G : (Fin d → ℕ) → Prop) [DecidablePred G] {τ : ℝ} (hτ : 0 ≤ τ)
    (hmass : ∀ h : Fin d → ℕ, G h →
      ((∏ i, (n.choose (h i) * 2 ^ (h i)) : ℕ) : ℝ) ≤ τ * 3 ^ (d * n)) :
    ((∑ S ∈ Fintype.piFinset (fun _ : Fin d => (univ : Finset (Finset (Fin n)))),
        (if G (type S) then ∏ i, 2 ^ (S i).card else 0) : ℕ) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ d * (3 ^ (d * n) * τ) := by
  rw [sum_by_type]
  push_cast
  calc ∑ h ∈ Fintype.piFinset (fun _ : Fin d => range (n + 1)),
        (if G h then ∏ i, ((n.choose (h i) : ℝ) * 2 ^ (h i)) else 0)
      ≤ ∑ _h ∈ Fintype.piFinset (fun _ : Fin d => range (n + 1)), 3 ^ (d * n) * τ := by
        apply Finset.sum_le_sum
        intro h _
        split_ifs with hG
        · have := hmass h hG; push_cast at this; linarith
        · simp; positivity
    _ = ((n : ℝ) + 1) ^ d * (3 ^ (d * n) * τ) := by
        rw [Finset.sum_const, Fintype.card_piFinset]
        simp [Finset.prod_const, card_range]

/-- The margin `3^L · 2^(-θL) ≤ B`: with `θ = θn/θd` it is the planner's length test. -/
theorem three_pow_le_budget (P : Planner.Params) {β len : ℕ} (h : Planner.Fits P β len) :
    (3 : ℝ) ^ len * (2 : ℝ) ^ (-((P.θn : ℝ) / P.θd * len)) ≤ 2 ^ (β : ℝ) := by
  rw [Planner.fits_iff] at h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  unfold Planner.N' at h
  nlinarith

end Selector.Survivors
