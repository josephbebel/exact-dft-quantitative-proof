import Submission.Multiscale.Labels

set_option autoImplicit false

/-! # Surviving difference sets of a label shape, grouped by type

The selector's free volume runs only on difference sets `D ⊆ Fin L` whose *type*
`i ↦ |D ∩ block i|` survives the exact-mass cancellation. When all `d` blocks have the
common size `n`, there are `Π_i C(n, h_i)` difference sets of type `h`, so

`Σ_{D : G(type D)} 2^|D| = Σ_{h ∈ [0,n]^d} [G h] Π_i C(n, h_i) 2^(h_i)`  (`sum_two_pow_type`)

and, if every surviving type has `Π_i C(n,h_i) 2^(h_i) ≤ τ · 3^(dn)` (binomial mass below `τ`),

`Σ_{D : G(type D)} 2^|D| ≤ (n+1)^d · 3^(dn) · τ`  (`survivor_count_le`).

This is `Selector.Survivors.survivor_sum_le` stated for difference sets of a `Shape`
(`research/dft_path_review/transfer.md`, "Mask and endpoint costs"). With `G = ⊤` and `τ = 1`
it recovers the accepted count `Σ_D 2^|D| = 3^L` up to the factor `(n+1)^d`. -/

namespace Multiscale.Shape
open Finset

variable (S : Shape)

/-- The type of a difference set: the size of its trace on each block. -/
def dtype (D : Finset (Fin S.L)) : Fin S.d → ℕ := fun i => (D ∩ S.block i).card

/-- Reassemble a difference set from its block traces. -/
def glue (E : Fin S.d → Finset (Fin S.L)) : Finset (Fin S.L) :=
  univ.filter fun p => p ∈ E ⟨S.blk p, S.blk_lt p⟩

theorem mem_block_iff (p : Fin S.L) (i : Fin S.d) : p ∈ S.block i ↔ (⟨S.blk p, S.blk_lt p⟩ : Fin S.d) = i := by
  unfold block
  simp [Fin.ext_iff]

theorem card_eq_sum_dtype (D : Finset (Fin S.L)) : D.card = ∑ i, S.dtype D i := by
  unfold dtype
  rw [card_eq_sum_card_fiberwise (f := fun p => (⟨S.blk p, S.blk_lt p⟩ : Fin S.d)) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ext p
  simp [mem_block_iff]

/-- There are `Π_i C(|block i|, h_i)` difference sets of type `h`. -/
theorem card_dtype_fiber (h : Fin S.d → ℕ) :
    (univ.filter fun D : Finset (Fin S.L) => S.dtype D = h).card =
      ∏ i : Fin S.d, (S.block i).card.choose (h i) := by
  classical
  have hc : ∏ i : Fin S.d, (S.block i).card.choose (h i) =
      (Fintype.piFinset fun i : Fin S.d => powersetCard (h i) (S.block i)).card := by
    rw [Fintype.card_piFinset]; simp only [card_powersetCard]
  rw [hc]
  have hglue : ∀ E : Fin S.d → Finset (Fin S.L), (∀ i, E i ⊆ S.block i) →
      ∀ i : Fin S.d, S.glue E ∩ S.block i = E i := by
    intro E hE i
    ext p
    simp only [glue, mem_inter, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_block_iff] at h2
      rwa [h2] at h1
    · intro hp
      have hb := hE i hp
      refine ⟨?_, hb⟩
      rw [mem_block_iff] at hb
      rwa [hb]
  refine card_nbij' (fun D i => D ∩ S.block i) (S.glue) ?_ ?_ ?_ ?_
  · intro D hD
    have hD : S.dtype D = h := (mem_filter.mp (mem_coe.mp hD)).2
    refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => mem_powersetCard.mpr ?_)
    exact ⟨inter_subset_right, by rw [← hD]; rfl⟩
  · intro E hE
    have hE : ∀ i, E i ⊆ S.block i ∧ (E i).card = h i := fun i =>
      mem_powersetCard.mp (Fintype.mem_piFinset.mp (mem_coe.mp hE) i)
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    funext i
    unfold dtype
    rw [hglue E (fun i => (hE i).1) i, (hE i).2]
  · intro D _
    ext p
    simp only [glue, mem_filter, mem_univ, true_and, mem_inter]
    constructor
    · exact fun h1 => h1.1
    · intro hp; exact ⟨hp, (mem_block_iff S p _).mpr rfl⟩
  · intro E hE
    have hE : ∀ i, E i ⊆ S.block i := fun i =>
      (mem_powersetCard.mp (Fintype.mem_piFinset.mp (mem_coe.mp hE) i)).1
    funext i
    exact hglue E hE i

theorem dtype_le (D : Finset (Fin S.L)) (i : Fin S.d) : S.dtype D i ≤ (S.block i).card :=
  card_le_card inter_subset_right

/-- **Grouping by type.** For blocks of common size `n`,
`Σ_{D : G(type D)} 2^|D| = Σ_{h ∈ [0,n]^d} [G h] Π_i C(n,h_i) 2^(h_i)`. -/
theorem sum_two_pow_dtype {n : ℕ} (hn : ∀ i : Fin S.d, (S.block i).card = n)
    (G : (Fin S.d → ℕ) → Prop) [DecidablePred G] :
    ∑ D ∈ univ.filter (fun D : Finset (Fin S.L) => G (S.dtype D)), 2 ^ D.card =
      ∑ h ∈ Fintype.piFinset (fun _ : Fin S.d => range (n + 1)),
        if G h then ∏ i, (n.choose (h i) * 2 ^ (h i)) else 0 := by
  classical
  rw [sum_filter]
  rw [← sum_fiberwise_of_maps_to (g := S.dtype)
    (t := Fintype.piFinset (fun _ : Fin S.d => range (n + 1)))]
  · refine sum_congr rfl fun h _ => ?_
    have hfib : ∀ D ∈ univ.filter (fun D : Finset (Fin S.L) => S.dtype D = h),
        (if G (S.dtype D) then 2 ^ D.card else 0) = if G h then ∏ i, 2 ^ (h i) else 0 := by
      intro D hD
      have hT : S.dtype D = h := (mem_filter.mp hD).2
      rw [hT, S.card_eq_sum_dtype D, hT, prod_pow_eq_pow_sum]
    rw [sum_congr rfl hfib, sum_const, card_dtype_fiber, smul_eq_mul]
    split_ifs
    · rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by rw [hn i]
    · simp
  · intro D _
    simp only [Fintype.mem_piFinset, mem_range]
    intro i
    have := S.dtype_le D i
    rw [hn i] at this
    omega

/-- **Surviving incidence bound.** For blocks of common size `n`, if every type passing `G`
has `Π_i C(n,h_i) 2^(h_i) ≤ τ · 3^(d n)`, then `Σ_{D : G(type D)} 2^|D| ≤ (n+1)^d · 3^(dn) · τ`. -/
theorem survivor_count_le {n : ℕ} (hn : ∀ i : Fin S.d, (S.block i).card = n)
    (G : (Fin S.d → ℕ) → Prop) [DecidablePred G] {τ : ℝ} (hτ : 0 ≤ τ)
    (hmass : ∀ h : Fin S.d → ℕ, G h →
      ((∏ i, (n.choose (h i) * 2 ^ (h i)) : ℕ) : ℝ) ≤ τ * 3 ^ (S.d * n)) :
    ((∑ D ∈ univ.filter (fun D : Finset (Fin S.L) => G (S.dtype D)), 2 ^ D.card : ℕ) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ S.d * (3 ^ (S.d * n) * τ) := by
  rw [S.sum_two_pow_dtype hn G]
  push_cast
  calc ∑ h ∈ Fintype.piFinset (fun _ : Fin S.d => range (n + 1)),
        (if G h then ∏ i, ((n.choose (h i) : ℝ) * 2 ^ (h i)) else 0)
      ≤ ∑ _h ∈ Fintype.piFinset (fun _ : Fin S.d => range (n + 1)), 3 ^ (S.d * n) * τ := by
        apply sum_le_sum
        intro h _
        split_ifs with hG
        · have := hmass h hG; push_cast at this; linarith
        · positivity
    _ = ((n : ℝ) + 1) ^ S.d * (3 ^ (S.d * n) * τ) := by
        rw [sum_const, Fintype.card_piFinset]
        simp [prod_const, card_range]

end Multiscale.Shape
