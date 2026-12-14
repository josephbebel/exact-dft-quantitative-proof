import Submission.Multiscale.SelectorSplit
import Submission.Selector.SolveCutoff

set_option autoImplicit false

/-! # The band in integers

The selector's columns are the weighted band `|Σ_i w_i (u_i − n/2)| ≤ β_band`
(`Selector.weightedBand`, a real test). For the planner's weights `w_i = r_i / (2β)` (integer
bits `r_i`, budget `β`) and the band `β_band = 2δM` with `δ = δn/δd`, the test is the integer
word

  `bandN : |2 ω(u) − ω(n)| · δd ≤ 8 δn M β`,  `ω(u) = Σ_i r_i u_i` (`typeWeight`),

checked as two one-sided comparisons of naturals (`mem_weightedBand_iff`). Hence
`Selector.Solve.bandCols` is the filter of the box list by this word (`bandCols_eq`), and the
RAM never needs a real comparison.

The one-sided half is the charged-set test of a shape: a weight vanishing off
`2ω ≤ ω(univ) + b`, `b = ⌊8 δn M β / δd⌋`, has its charged sets there too (`coeffw_type_band`).
`bandN_upper` gives this side from `bandN`, `x0_support` from the base weight. -/

namespace Multiscale.SelectorBand
open Finset Multiscale.SelectorSplit

variable {d : ℕ}

/-- **The integer band word** on types (two one-sided comparisons). -/
def bandN (rw : Fin d → ℕ) (n δn δd M : ℕ) (u : Fin d → ℕ) : Prop :=
  δd * (2 * typeWeight rw u) ≤ δd * typeWeight rw (fun _ => n) + 8 * δn * M ∧
    δd * typeWeight rw (fun _ => n) ≤ δd * (2 * typeWeight rw u) + 8 * δn * M

instance (rw : Fin d → ℕ) (n δn δd M : ℕ) : DecidablePred (bandN rw n δn δd M) := fun _ => by
  unfold bandN; infer_instance

/-- The band width in label bits: `⌊8 δn M / δd⌋`. -/
def bandBits (δn δd M : ℕ) : ℕ := 8 * δn * M / δd

theorem weighted_sum_eq (rw : Fin d → ℕ) (n β : ℕ) (hβ : 0 < β) (u : Fin d → ℕ) :
    ∑ i, (rw i : ℝ) / (2 * β) * ((u i : ℝ) - n / 2) =
      (2 * (typeWeight rw u : ℝ) - typeWeight rw (fun _ => n)) / (4 * β) := by
  have hβr : (0 : ℝ) < β := by exact_mod_cast hβ
  unfold typeWeight
  push_cast
  rw [mul_sum, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  field_simp
  ring

/-- **The real band is the integer band word** (planner weights `r_i/(2β)`, band `2(δn/δd)M`). -/
theorem mem_weightedBand_iff (rw : Fin d → ℕ) (n δn δd M β : ℕ) (hβ : 0 < β) (hδd : 0 < δd)
    (u : Fin d → ℕ) (hu : ∀ i, u i ≤ n) :
    u ∈ Selector.weightedBand d n (fun i => (rw i : ℝ) / (2 * β)) (2 * ((δn : ℝ) / δd) * M) ↔
      bandN rw n δn δd (M * β) u := by
  rw [Selector.mem_weightedBand, weighted_sum_eq rw n β hβ u]
  have hβr : (0 : ℝ) < β := by exact_mod_cast hβ
  have h4 : (0 : ℝ) < 4 * β := by linarith
  have hd : (0 : ℝ) < δd := by exact_mod_cast hδd
  set a : ℝ := (typeWeight rw u : ℝ) with ha
  set c : ℝ := (typeWeight rw (fun _ => n) : ℝ) with hc
  have e : (δd : ℝ) * (2 * ((δn : ℝ) / δd) * M * (4 * β)) = 8 * δn * (M * β) := by
    field_simp; ring
  unfold bandN
  constructor
  · rintro ⟨-, h⟩
    rw [abs_le, le_div_iff₀ h4, div_le_iff₀ h4] at h
    obtain ⟨h1, h2⟩ := h
    have m1 := mul_le_mul_of_nonneg_left h1 hd.le
    have m2 := mul_le_mul_of_nonneg_left h2 hd.le
    constructor
    · have : ((δd * (2 * typeWeight rw u) : ℕ) : ℝ) ≤
          ((δd * typeWeight rw (fun _ => n) + 8 * δn * (M * β) : ℕ) : ℝ) := by
        push_cast; rw [← ha, ← hc]; nlinarith
      exact_mod_cast this
    · have : ((δd * typeWeight rw (fun _ => n) : ℕ) : ℝ) ≤
          ((δd * (2 * typeWeight rw u) + 8 * δn * (M * β) : ℕ) : ℝ) := by
        push_cast; rw [← ha, ← hc]; nlinarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨hu, ?_⟩
    have c1 : ((δd * (2 * typeWeight rw u) : ℕ) : ℝ) ≤
        ((δd * typeWeight rw (fun _ => n) + 8 * δn * (M * β) : ℕ) : ℝ) := by exact_mod_cast h1
    have c2 : ((δd * typeWeight rw (fun _ => n) : ℕ) : ℝ) ≤
        ((δd * (2 * typeWeight rw u) + 8 * δn * (M * β) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at c1 c2
    rw [← ha, ← hc] at c1 c2
    rw [abs_le, le_div_iff₀ h4, div_le_iff₀ h4]
    constructor
    · refine le_of_mul_le_mul_left ?_ hd
      nlinarith
    · refine le_of_mul_le_mul_left ?_ hd
      nlinarith

/-- **`bandCols` is the box list filtered by the integer band word.** -/
theorem bandCols_eq (rw : Fin d → ℕ) (n δn δd M β : ℕ) (hβ : 0 < β) (hδd : 0 < δd) :
    Selector.Solve.bandCols n (fun i => (rw i : ℝ) / (2 * β)) (2 * ((δn : ℝ) / δd) * M) =
      (Selector.Solve.boxList d n).filter fun u => decide (bandN rw n δn δd (M * β) u) := by
  unfold Selector.Solve.bandCols
  refine List.filter_congr fun u hu => ?_
  rw [Selector.Solve.mem_boxList] at hu
  exact decide_eq_decide.2 (mem_weightedBand_iff rw n δn δd M β hβ hδd u hu)

/-- The upper side of the band word, in label bits. -/
theorem bandN_upper (rw : Fin d → ℕ) (n δn δd K : ℕ) (hδd : 0 < δd) (u : Fin d → ℕ)
    (h : bandN rw n δn δd K u) :
    2 * typeWeight rw u ≤ typeWeight rw (fun _ => n) + bandBits δn δd K := by
  have h1 := h.1
  have h2 : δd * (2 * typeWeight rw u - typeWeight rw (fun _ => n)) ≤ 8 * δn * K := by
    rw [Nat.mul_sub]; omega
  have h3 : 2 * typeWeight rw u - typeWeight rw (fun _ => n) ≤ 8 * δn * K / δd := by
    have := Nat.div_le_div_right (c := δd) h2
    rwa [Nat.mul_div_cancel_left _ hδd] at this
  unfold bandBits; omega

/-- The base weight is supported on the lower half. -/
theorem x0_support (rw : Fin d → ℕ) (n : ℕ) (u : Fin d → ℕ) (h : x0 rw n u ≠ 0) :
    2 * typeWeight rw u ≤ typeWeight rw (fun _ => n) := by
  unfold x0 at h
  by_contra hc
  rw [if_neg (by omega), if_neg (by omega)] at h
  simp at h

section Sets
variable {L n : ℕ} (e : Fin L ≃ Fin d × Fin n)

/-- **Charged sets of a type weight in a band.** If the type weight `xt` vanishes off
`2ω ≤ ω(n) + b`, the charged sets of `xt ∘ typeOf` satisfy `2ω(J) ≤ ω(univ) + b`. -/
theorem coeffw_type_band (r : Fin L → ℕ) (rw : Fin d → ℕ) (hr : ∀ p, r p = rw (e p).1) (b : ℕ)
    (xt : (Fin d → ℕ) → ℚ)
    (hx : ∀ u, xt u ≠ 0 → 2 * typeWeight rw u ≤ typeWeight rw (fun _ => n) + b)
    (J : Finset (Fin L)) (h : ChargedMask.coeffw (fun U => xt (typeOf e U)) J ≠ 0) :
    2 * ChargedMask.omega r J ≤ ChargedMask.omega r univ + b := by
  refine ChargedMask.coeffw_band r b (fun U hU => ?_) h
  rw [omega_typeOf e r rw hr, omega_univ_typeOf e r rw hr]
  exact hx _ hU

end Sets

end Multiscale.SelectorBand
