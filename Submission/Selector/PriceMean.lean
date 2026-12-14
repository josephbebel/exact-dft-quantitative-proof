import Submission.Selector.PriceRow
import Submission.Selector.PriceLayer

/-!
# Averaging over `v` (E6, mean side)

entropy.md, "Reading the finite certificate": each indicator of a row is averaged over the
parameter `v ∈ [0, 1]` of its affine threshold `((1-v) A + v B)/144`, which gives the ramp
`ind A B x` of `PriceRow.lean` (`ind_eq_integral`). Summed over the grid points of one layer,
an averaged indicator becomes the average over `v` of the count `F((A + (B-A)v)/144) N`
(`sum_ind_eq_integral`). Hence any bound on a term that holds for every `v ∈ [0, 1]` holds for
its layer sum (`sum_Sreal_ge`): this is "This finite sum is linear and respects pointwise
inequalities".
-/

namespace Selector

open MeasureTheory Set Finset

/-- The step `1[x < A + (B - A) v]` as a function of `v`. -/
noncomputable def stepV (A B : ℤ) (x v : ℝ) : ℝ := if x < A + (B - A) * v then 1 else 0

theorem integral_indicator_Ioi (t : ℝ) :
    ∫ v in (0 : ℝ)..1, (Ioi t).indicator (fun _ => (1 : ℝ)) v = max 0 (min 1 (1 - t)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioi,
    setIntegral_const, Ioc_inter_Ioi]
  simp only [smul_eq_mul, mul_one]
  rw [Real.volume_real_Ioc]
  rw [max_def, max_def, max_def, min_def]
  split_ifs <;> linarith

theorem ind_symm (A B : ℤ) (x : ℝ) : ind A B x = ind B A x := by
  unfold ind
  by_cases h : A = B
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), max_comm A B, abs_sub_comm]

theorem stepV_mono {A B : ℤ} (h : A ≤ B) (x : ℝ) : Monotone (stepV A B x) := by
  intro v v' hv
  unfold stepV
  have hAB : (0 : ℝ) ≤ (B : ℝ) - A := by
    have : (A : ℝ) ≤ B := by exact_mod_cast h
    linarith
  by_cases h1 : x < A + (B - A) * v
  · have : x < A + (B - A) * v' := by nlinarith
    rw [ite_eq_left h1, ite_eq_left this]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

theorem stepV_anti {A B : ℤ} (h : B ≤ A) (x : ℝ) : Antitone (stepV A B x) := by
  intro v v' hv
  unfold stepV
  have hAB : (B : ℝ) - A ≤ 0 := by
    have : (B : ℝ) ≤ A := by exact_mod_cast h
    linarith
  by_cases h1 : x < A + (B - A) * v'
  · have : x < A + (B - A) * v := by nlinarith
    rw [ite_eq_left h1, ite_eq_left this]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

theorem stepV_intervalIntegrable (A B : ℤ) (x : ℝ) :
    IntervalIntegrable (stepV A B x) volume 0 1 := by
  rcases le_total A B with h | h
  · exact (stepV_mono h x).intervalIntegrable
  · exact (stepV_anti h x).intervalIntegrable

theorem ind_eq_integral_of_lt {A B : ℤ} (h : A < B) (x : ℝ) :
    ind A B x = ∫ v in (0 : ℝ)..1, stepV A B x v := by
  have hd : (0 : ℝ) < (B : ℝ) - A := by
    have : (A : ℝ) < B := by exact_mod_cast h
    linarith
  have e : ∀ v, stepV A B x v = (Ioi ((x - A) / ((B : ℝ) - A))).indicator (fun _ => (1 : ℝ)) v := by
    intro v
    have hiff : x < A + (B - A) * v ↔ (x - A) / ((B : ℝ) - A) < v := by
      rw [div_lt_iff₀ hd]; constructor <;> intro h' <;> linarith
    unfold stepV
    rw [Set.indicator_apply]
    by_cases hv : x < A + (B - A) * v
    · rw [ite_eq_left hv, ite_eq_left (Set.mem_Ioi.mpr (hiff.mp hv))]
    · rw [ite_eq_right hv, ite_eq_right (fun h' => hv (hiff.mpr (Set.mem_Ioi.mp h')))]
  simp_rw [e]
  rw [integral_indicator_Ioi]
  unfold ind
  have hAB : ((A : ℝ) - B) < 0 := by linarith
  rw [ite_eq_right h.ne, max_eq_right h.le, abs_of_neg hAB, neg_sub]
  congr 2
  field_simp
  ring

theorem ind_eq_integral (A B : ℤ) (x : ℝ) : ind A B x = ∫ v in (0 : ℝ)..1, stepV A B x v := by
  rcases lt_trichotomy A B with h | h | h
  · exact ind_eq_integral_of_lt h x
  · subst h
    unfold ind stepV
    simp only [ite_true, sub_self, zero_mul, add_zero]
    rw [intervalIntegral.integral_const]
    simp
  · rw [ind_symm, ind_eq_integral_of_lt h x]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (stepV B A x) 1
    simp only [sub_zero, sub_self] at this
    rw [← this]
    congr 1
    ext v
    unfold stepV
    congr 1
    apply propext
    constructor <;> intro h' <;> linarith

/-! ### Summing over the grid -/

/-- The count `N F(s)` of the strict sublevel, as a real number. -/
noncomputable def cntR (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (s : ℝ) : ℝ := ((absLevel N α Q s).card : ℝ)

theorem sum_stepV (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (A B : ℤ) (v : ℝ) :
    ∑ X ∈ Ico α (α + N), stepV A B (144 * Q ((X : ℝ) / N)) v =
      cntR N α Q ((A + (B - A) * v) / 144) := by
  unfold cntR absLevel
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold stepV
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

theorem cntR_mono (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) : Monotone (cntR N α Q) := by
  intro s s' h
  unfold cntR
  exact_mod_cast Finset.card_le_card (absLevel_mono N α Q h)

theorem cntR_thr_intervalIntegrable (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (A B : ℤ) :
    IntervalIntegrable (fun v => cntR N α Q ((A + (B - A) * v) / 144)) volume 0 1 := by
  rcases le_total A B with h | h
  · apply Monotone.intervalIntegrable
    intro v v' hv
    apply cntR_mono
    have : (0 : ℝ) ≤ (B : ℝ) - A := by
      have : (A : ℝ) ≤ B := by exact_mod_cast h
      linarith
    have := mul_le_mul_of_nonneg_left hv this
    linarith
  · apply Antitone.intervalIntegrable
    intro v v' hv
    apply cntR_mono
    have : (B : ℝ) - A ≤ 0 := by
      have : (B : ℝ) ≤ A := by exact_mod_cast h
      linarith
    have := mul_le_mul_of_nonpos_left hv this
    linarith

theorem sum_ind_eq_integral (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (A B : ℤ) :
    ∑ X ∈ Ico α (α + N), ind A B (144 * Q ((X : ℝ) / N)) =
      ∫ v in (0 : ℝ)..1, cntR N α Q ((A + (B - A) * v) / 144) := by
  simp_rw [ind_eq_integral]
  rw [← intervalIntegral.integral_finsetSum (fun X _ => stepV_intervalIntegrable A B _)]
  congr 1
  ext v
  exact sum_stepV N α Q A B v

/-- The count form of a term `(c₀, l)` at parameter `v`:
`N c₀ + ∑ c · N F((A + (B-A) v)/144)`. -/
noncomputable def termCnt (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (e : ℚ × Inds) (v : ℝ) : ℝ :=
  N * (e.1 : ℝ) + (e.2.map fun f => (f.1 : ℝ) * cntR N α Q ((f.2.1 + (f.2.2 - f.2.1) * v) / 144)).sum

theorem termCnt_intervalIntegrable (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (e : ℚ × Inds) :
    IntervalIntegrable (termCnt N α Q e) volume 0 1 := by
  unfold termCnt
  refine IntervalIntegrable.add intervalIntegrable_const ?_
  induction e.2 with
  | nil => simp
  | cons f l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((cntR_thr_intervalIntegrable N α Q f.2.1 f.2.2).const_mul _).add ih

theorem sum_sumR_eq (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (l : Inds) :
    ∑ X ∈ Ico α (α + N), sumR l (144 * Q ((X : ℝ) / N)) =
      ∫ v in (0 : ℝ)..1, (l.map fun f => (f.1 : ℝ) * cntR N α Q ((f.2.1 + (f.2.2 - f.2.1) * v) / 144)).sum := by
  induction l with
  | nil => simp [sumR]
  | cons f l ih =>
    simp only [sumR, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih, ← Finset.mul_sum, sum_ind_eq_integral,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · exact (cntR_thr_intervalIntegrable N α Q f.2.1 f.2.2).const_mul _
    · clear ih
      induction l with
      | nil => simp
      | cons f' l ih' =>
        simp only [List.map_cons, List.sum_cons]
        exact ((cntR_thr_intervalIntegrable N α Q f'.2.1 f'.2.2).const_mul _).add ih'

/-- **Layer sum of a term.** -/
theorem sum_Sreal_eq (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (e : ℚ × Inds) :
    ∑ X ∈ Ico α (α + N), Sreal e (144 * Q ((X : ℝ) / N)) = ∫ v in (0 : ℝ)..1, termCnt N α Q e v := by
  unfold Sreal termCnt
  rw [Finset.sum_add_distrib, sum_sumR_eq, intervalIntegral.integral_add intervalIntegrable_const]
  · simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, intervalIntegral.integral_const,
      sub_zero, one_smul]
    rw [show α + (N : ℤ) - α = N by ring, Int.toNat_natCast]
  · have := termCnt_intervalIntegrable N α Q e
    unfold termCnt at this
    have h2 := this.sub (intervalIntegrable_const (c := (N : ℝ) * (e.1 : ℝ)))
    simpa using h2

/-- **Pointwise in `v` implies on average** (entropy.md: "This finite sum is linear and respects
pointwise inequalities"). -/
theorem sum_Sreal_ge (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (e : ℚ × Inds) {L : ℝ}
    (h : ∀ v ∈ Icc (0 : ℝ) 1, L ≤ termCnt N α Q e v) :
    L ≤ ∑ X ∈ Ico α (α + N), Sreal e (144 * Q ((X : ℝ) / N)) := by
  rw [sum_Sreal_eq]
  have := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (termCnt_intervalIntegrable N α Q e) h
  simpa using this

end Selector
