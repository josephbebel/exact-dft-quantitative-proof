import Submission.Selector.MassOrder

set_option autoImplicit false

/-! # The integer survivor test

The rank lemma (`Selector.selector_charMask_at_cutoff`) cancels every odd difference type `h`
whose binomial mass satisfies the real condition `Σ_i −ln(π(h_i))/n ≤ c·d·ln 2`, where
`π(h_i) = mass n h_i / 3^n` and `mass n h = 2^h C(n,h)`. The machine decides it by the integer
test `Heavy`: at the cutoff `c = θn/θd`, with `L = d n`,

`(Π_i mass n h_i)^θd · 2^(θn L) ≥ 3^(L θd)`.

* `heavy_iff`: `Heavy` is exactly the rank lemma's condition.
* `light_mass`: a type that is not heavy has `Π_i C(n,h_i) 2^(h_i) ≤ 2^(−cL) · 3^L`. This is the
  per-type mass hypothesis of `Multiscale.Shape.survivor_count_le` and
  `Cube.CountingLabels.surv_sum_le_of_mass` with `τ = 2^(−cL)`.

So the free calls run on the odd types that are not heavy, and the heavy odd types are
cancelled by the mask. -/

namespace Selector.SurvivorTest

open Finset

variable {d : ℕ}

/-- The integer heavy-type test at the cutoff `θn/θd`. -/
def Heavy (θn θd n : ℕ) (h : Fin d → ℕ) : Prop :=
  3 ^ (d * n * θd) ≤ (∏ i, mass n (h i)) ^ θd * 2 ^ (θn * (d * n))

instance (θn θd n : ℕ) (h : Fin d → ℕ) : Decidable (Heavy θn θd n h) := by
  unfold Heavy; infer_instance

private lemma prod_mass_pos (n : ℕ) (h : Fin d → ℕ) (hh : ∀ i, h i ≤ n) :
    0 < ∏ i, mass n (h i) :=
  prod_pos fun i _ => Nat.mul_pos (pow_pos two_pos _) (Nat.choose_pos (hh i))

/-- The heavy test in logarithmic form: `ln(3^L) ≤ ln(Π mass) + c L ln 2`. -/
theorem heavy_iff_log (θn θd n : ℕ) (hθd : 0 < θd) (h : Fin d → ℕ) (hh : ∀ i, h i ≤ n) :
    Heavy θn θd n h ↔
      ((d * n : ℕ) : ℝ) * Real.log 3 ≤
        Real.log (∏ i, mass n (h i) : ℕ) + (θn : ℝ) / θd * (d * n : ℕ) * Real.log 2 := by
  have hP := prod_mass_pos n h hh
  have hPr : (0 : ℝ) < (∏ i, mass n (h i) : ℕ) := by exact_mod_cast hP
  have hθ : (0 : ℝ) < θd := by exact_mod_cast hθd
  have hPr' : (0 : ℝ) < ∏ i, (mass n (h i) : ℝ) := by push_cast at hPr; exact hPr
  unfold Heavy
  rw [← Nat.cast_le (α := ℝ), ← Real.log_le_log_iff (by positivity) (by push_cast; positivity)]
  push_cast
  rw [Real.log_pow, Real.log_mul (pow_pos hPr' _).ne' (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  constructor
  · intro H
    have : ((d : ℝ) * n * θd) * Real.log 3 ≤
        θd * (Real.log (∏ i, (mass n (h i) : ℝ)) + (θn : ℝ) / θd * (d * n) * Real.log 2) := by
      rw [mul_add]
      have e : (θd : ℝ) * ((θn : ℝ) / θd * (d * n) * Real.log 2) = θn * (d * n) * Real.log 2 := by
        field_simp
      rw [e]; linarith
    have h3 : (d : ℝ) * n * θd * Real.log 3 = θd * ((d * n) * Real.log 3) := by ring
    rw [h3] at this
    exact le_of_mul_le_mul_left this hθ
  · intro H
    have := mul_le_mul_of_nonneg_left H hθ.le
    rw [mul_add] at this
    have e : (θd : ℝ) * ((θn : ℝ) / θd * (d * n) * Real.log 2) = θn * (d * n) * Real.log 2 := by
      field_simp
    rw [e] at this
    linarith

/-- **`Heavy` is the rank lemma's cancellation condition**
`Σ_i −ln(mass n h_i / 3^n)/n ≤ (θn/θd)·d·ln 2` (`selector_charMask_at_cutoff`). -/
theorem heavy_iff (θn θd n : ℕ) (hθd : 0 < θd) (hn : 1 ≤ n) (h : Fin d → ℕ) (hh : ∀ i, h i ≤ n) :
    Heavy θn θd n h ↔
      ∑ i, -Real.log ((mass n (h i) : ℝ) / 3 ^ n) / (n : ℕ) ≤ (θn : ℝ) / θd * d * Real.log 2 := by
  rw [heavy_iff_log θn θd n hθd h hh]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : ∀ i, (0 : ℝ) < mass n (h i) := fun i => by
    exact_mod_cast Nat.mul_pos (pow_pos two_pos _) (Nat.choose_pos (hh i))
  have hsum : ∑ i, -Real.log ((mass n (h i) : ℝ) / 3 ^ n) / (n : ℕ) =
      ((d * n : ℕ) * Real.log 3 - Real.log (∏ i, mass n (h i) : ℕ)) / n := by
    rw [← sum_div]
    congr 1
    push_cast
    rw [Real.log_prod (fun i _ => (hm i).ne')]
    simp only [Real.log_div (hm _).ne' (by positivity : (3 : ℝ) ^ n ≠ 0), Real.log_pow,
      neg_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, div_le_iff₀ hnr]
  push_cast
  constructor <;> intro H <;> nlinarith

/-- **Light types have small mass**: if `h` is not heavy, then
`Π_i C(n,h_i) 2^(h_i) ≤ 2^(−cL) · 3^L` with `c = θn/θd`, `L = d n`. -/
theorem light_mass (θn θd n : ℕ) (hθd : 0 < θd) (h : Fin d → ℕ) (hh : ∀ i, h i ≤ n)
    (hl : ¬ Heavy θn θd n h) :
    ((∏ i, (n.choose (h i) * 2 ^ (h i)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (-((θn : ℝ) / θd * (d * n : ℕ))) * 3 ^ (d * n) := by
  rw [heavy_iff_log θn θd n hθd h hh, not_le] at hl
  have hP := prod_mass_pos n h hh
  have hPr : (0 : ℝ) < (∏ i, mass n (h i) : ℕ) := by exact_mod_cast hP
  have heq : (∏ i, (n.choose (h i) * 2 ^ (h i)) : ℕ) = ∏ i, mass n (h i) :=
    prod_congr rfl fun i _ => by unfold mass; ring
  rw [heq, ← Real.log_le_log_iff hPr (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by norm_num), Real.log_pow]
  push_cast at hl ⊢
  linarith

end Selector.SurvivorTest
