import Submission.Selector.Planner
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

/-! # Capacity certificates for the selector parameters

Capacity certificates for three parameter sets:

* `eightRow_capacity`: length shift `θ = 0.1206795`, `D = 10^32 + 1`, `δ = 10^-10`,
  capacity `F = 0.6194020314`;
* `finalRow_capacity`: `θ = 0.125722192`, `D = 10^35 + 1`, `δ = 10^-10`, `F = 0.6202738442`;
* `sharedRow_capacity`: `θ = 0.12581974`, `D = 10^35 + 1`, `δ = 10^-10`, `F = 0.6202906819`.

Each certificate shows `F < 1/N' − M/(2N'²) − 3/D − 4δ` with `N' = ln 3 − θ ln 2` and
`M = ln(17/8)` (`capacity_cert`); `side_conditions` gives the side conditions of
`Planner.capacity_band`. The margins are about `1.6·10^-11`, `8.3·10^-11` and `5.7·10^-11`, so
35-digit bounds on the logarithms suffice. The bounds use Mathlib's finite `atanh` series with
a geometric tail (`Real.sum_range_le_log_div`, `Real.log_div_le_sum_range_add`), as in
`Multiscale/Numerics.lean`. -/

namespace Selector.Numerics
open Finset
noncomputable section

def l3lo : ℝ := 109861228866810969139524523692252570 / 10 ^ 35
def l3hi : ℝ := 109861228866810969139524523692252571 / 10 ^ 35
def l2lo : ℝ := 69314718055994530941723212145817656 / 10 ^ 35
def l2hi : ℝ := 69314718055994530941723212145817657 / 10 ^ 35
def mlo : ℝ := 75377180237638015199783825349859683 / 10 ^ 35
def mhi : ℝ := 75377180237638015199783825349859684 / 10 ^ 35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option exponentiation.threshold 512 in
theorem log3_gt : l3lo < Real.log 3 := by
  have h := Real.sum_range_le_log_div (x := (1/2 : ℝ)) (by norm_num) (by norm_num) 64
  rw [show (1 + (1/2 : ℝ)) / (1 - 1/2) = 3 by norm_num] at h
  have hs : l3lo < (2 : ℝ) * ∑ i ∈ range 64, (1/2 : ℝ) ^ (2*i+1) / (2*(i:ℝ)+1) := by
    norm_num [l3lo, Finset.sum_range_succ]
  linarith only [h, hs]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option exponentiation.threshold 512 in
theorem log3_lt : Real.log 3 < l3hi := by
  have h := Real.log_div_le_sum_range_add (x := (1/2 : ℝ)) (by norm_num) (by norm_num) 64
  rw [show (1 + (1/2 : ℝ)) / (1 - 1/2) = 3 by norm_num] at h
  have hs : (2 : ℝ) * ((∑ i ∈ range 64, (1/2 : ℝ) ^ (2*i+1) / (2*(i:ℝ)+1)) +
      (1/2 : ℝ) ^ (2*64+1) / (1 - (1/2 : ℝ) ^ 2)) < l3hi := by
    norm_num [l3hi, Finset.sum_range_succ]
  linarith only [h, hs]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option exponentiation.threshold 512 in
theorem log2_gt : l2lo < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 40
  rw [show (1 + (1/3 : ℝ)) / (1 - 1/3) = 2 by norm_num] at h
  have hs : l2lo < (2 : ℝ) * ∑ i ∈ range 40, (1/3 : ℝ) ^ (2*i+1) / (2*(i:ℝ)+1) := by
    norm_num [l2lo, Finset.sum_range_succ]
  linarith only [h, hs]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option exponentiation.threshold 512 in
theorem log2_lt : Real.log 2 < l2hi := by
  have h := Real.log_div_le_sum_range_add (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 40
  rw [show (1 + (1/3 : ℝ)) / (1 - 1/3) = 2 by norm_num] at h
  have hs : (2 : ℝ) * ((∑ i ∈ range 40, (1/3 : ℝ) ^ (2*i+1) / (2*(i:ℝ)+1)) +
      (1/3 : ℝ) ^ (2*40+1) / (1 - (1/3 : ℝ) ^ 2)) < l2hi := by
    norm_num [l2hi, Finset.sum_range_succ]
  linarith only [h, hs]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option exponentiation.threshold 512 in
theorem logM_lt : Real.log (17/8) < mhi := by
  have h := Real.log_div_le_sum_range_add (x := (9/25 : ℝ)) (by norm_num) (by norm_num) 44
  rw [show (1 + (9/25 : ℝ)) / (1 - 9/25) = 17/8 by norm_num] at h
  have hs : (2 : ℝ) * ((∑ i ∈ range 44, (9/25 : ℝ) ^ (2*i+1) / (2*(i:ℝ)+1)) +
      (9/25 : ℝ) ^ (2*44+1) / (1 - (9/25 : ℝ) ^ 2)) < mhi := by
    norm_num [mhi, Finset.sum_range_succ]
  linarith only [h, hs]

/-- Generic certificate: with `θ ≥ 0` and rational interval bounds on `N'`, the capacity
limit exceeds `F` as soon as the corresponding rational inequality holds. -/
theorem capacity_cert (θ : ℝ) (hθ : 0 ≤ θ) (D δ F : ℝ)
    (hrat : F < 1 / (l3hi - θ * l2lo) - mhi / (2 * (l3lo - θ * l2hi) ^ 2) - 3 / D - 4 * δ)
    (hlo : 0 < l3lo - θ * l2hi) :
    F < 1 / (Real.log 3 - θ * Real.log 2) -
      Real.log (17/8) / (2 * (Real.log 3 - θ * Real.log 2) ^ 2) - 3 / D - 4 * δ := by
  have a := log3_gt; have b := log3_lt; have c := log2_gt; have e := log2_lt
  have f := logM_lt
  have hM0 : 0 ≤ Real.log (17/8) := Real.log_nonneg (by norm_num)
  set N := Real.log 3 - θ * Real.log 2
  have hNhi : N ≤ l3hi - θ * l2lo := by
    have := mul_le_mul_of_nonneg_left c.le hθ; simp only [N]; linarith
  have hNlo : l3lo - θ * l2hi ≤ N := by
    have := mul_le_mul_of_nonneg_left e.le hθ; simp only [N]; linarith
  have hN0 : 0 < N := lt_of_lt_of_le hlo hNlo
  have h1 : 1 / (l3hi - θ * l2lo) ≤ 1 / N := one_div_le_one_div_of_le hN0 hNhi
  have h2 : Real.log (17/8) / (2 * N ^ 2) ≤ mhi / (2 * (l3lo - θ * l2hi) ^ 2) := by
    apply div_le_div₀ (hM0.trans f.le) f.le (by positivity)
    have := pow_le_pow_left₀ hlo.le hNlo 2
    linarith
  linarith

/-- The capacity `F = 0.6194020314` at `θ = 0.1206795`, `D = 10^32 + 1`. -/
theorem eightRow_capacity :
    (6194020314 / 10 ^ 10 : ℝ) <
      1 / (Real.log 3 - (1206795 / 10 ^ 7 : ℝ) * Real.log 2) -
      Real.log (17/8) / (2 * (Real.log 3 - (1206795 / 10 ^ 7 : ℝ) * Real.log 2) ^ 2) -
      3 / (10 ^ 32 + 1 : ℝ) - 4 * (1 / 10 ^ 10 : ℝ) :=
  capacity_cert _ (by norm_num) _ _ _
    (by norm_num [l3hi, l3lo, l2lo, l2hi, mhi]) (by norm_num [l3lo, l2hi])

/-- The capacity `F = 0.6202738442` at `θ = 0.125722192`, `D = 10^35 + 1`. -/
theorem finalRow_capacity :
    (6202738442 / 10 ^ 10 : ℝ) <
      1 / (Real.log 3 - (125722192 / 10 ^ 9 : ℝ) * Real.log 2) -
      Real.log (17/8) / (2 * (Real.log 3 - (125722192 / 10 ^ 9 : ℝ) * Real.log 2) ^ 2) -
      3 / (10 ^ 35 + 1 : ℝ) - 4 * (1 / 10 ^ 10 : ℝ) :=
  capacity_cert _ (by norm_num) _ _ _
    (by norm_num [l3hi, l3lo, l2lo, l2hi, mhi]) (by norm_num [l3lo, l2hi])

/-- Side conditions of the planner theorems for a length shift `0 ≤ θ ≤ 13/100` and `D ≥ 3`. -/
theorem side_conditions (θ : ℝ) (_hθ0 : 0 ≤ θ) (hθ : θ ≤ 13/100) (D : ℝ) (hD : 3 ≤ D) :
    1 ≤ Real.log 3 - θ * Real.log 2 ∧
      Real.log (17/8) * (1 + 1 / D) ≤ Real.log 3 - θ * Real.log 2 := by
  have a := log3_gt; have e := log2_lt; have f := logM_lt
  have hM0 : 0 ≤ Real.log (17/8) := Real.log_nonneg (by norm_num)
  have h1 : θ * Real.log 2 ≤ 13/100 * l2hi := by
    have h20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc θ * Real.log 2 ≤ 13/100 * Real.log 2 := mul_le_mul_of_nonneg_right hθ h20
      _ ≤ 13/100 * l2hi := by linarith
  have hN : 1 ≤ Real.log 3 - θ * Real.log 2 := by
    have : (1 : ℝ) + 13/100 * l2hi ≤ l3lo := by norm_num [l3lo, l2hi]
    linarith
  refine ⟨hN, ?_⟩
  have hD' : 1 / D ≤ 1/3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have : Real.log (17/8) * (1 + 1 / D) ≤ mhi * (1 + 1/3) := by
    apply mul_le_mul f.le (by linarith) (by positivity) (by norm_num [mhi])
  have : mhi * (1 + 1/3) ≤ 1 + 6/1000 := by norm_num [mhi]
  have h3 : (1 : ℝ) + 6/1000 ≤ Real.log 3 - θ * Real.log 2 := by
    have : (1 : ℝ) + 6/1000 + 13/100 * l2hi ≤ l3lo := by norm_num [l3lo, l2hi]
    linarith
  linarith

/-- The capacity at the 150-row parameters: `F = 0.6202906819` at `θ = 0.12581974`,
`D = 10^35 + 1`, `δ = 10^-10`. The margin is about `5.7·10^-11`. -/
theorem sharedRow_capacity :
    (6202906819 / 10 ^ 10 : ℝ) <
      1 / (Real.log 3 - (12581974 / 10 ^ 8 : ℝ) * Real.log 2) -
      Real.log (17/8) / (2 * (Real.log 3 - (12581974 / 10 ^ 8 : ℝ) * Real.log 2) ^ 2) -
      3 / (10 ^ 35 + 1 : ℝ) - 4 * (1 / 10 ^ 10 : ℝ) :=
  capacity_cert _ (by norm_num) _ _ _
    (by norm_num [l3hi, l3lo, l2lo, l2hi, mhi]) (by norm_num [l3lo, l2hi])

/-- Integer closure condition `16 F B³ > 9` at the capacity `F = 0.6202906819` of
`sharedRow_capacity` and the rounded coefficient `B = 0.96792660` (excess about `1.2·10^-7`). -/
theorem integer_closure_cond :
    (9 : ℝ) < 16 * (6202906819 / 10 ^ 10) * (96792660 / 10 ^ 8) ^ 3 := by norm_num

/-- DFT closure condition `F C² > 3/2` and `(F C² − 3/2)² > 2`, i.e.
`C > (1 + 1/√2)/√F`, at the capacity of `sharedRow_capacity` and `C = 2.167519728`. -/
theorem dft_closure_cond :
    (3 / 2 : ℝ) < (6202906819 / 10 ^ 10) * (2167519728 / 10 ^ 9) ^ 2 ∧
      (2 : ℝ) < ((6202906819 / 10 ^ 10) * (2167519728 / 10 ^ 9) ^ 2 - 3 / 2) ^ 2 := by
  constructor <;> norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option exponentiation.threshold 512 in
theorem logM_gt : mlo < Real.log (17/8) := by
  have h := Real.sum_range_le_log_div (x := (9/25 : ℝ)) (by norm_num) (by norm_num) 44
  rw [show (1 + (9/25 : ℝ)) / (1 - 9/25) = 17/8 by norm_num] at h
  have hs : mlo < (2 : ℝ) * ∑ i ∈ range 44, (9/25 : ℝ) ^ (2*i+1) / (2*(i:ℝ)+1) := by
    norm_num [mlo, Finset.sum_range_succ]
  linarith only [h, hs]

/-- The grid origin `a* = N'/M − 1` lies in the rows' interval `(0.341786, 0.341787)`, with
room `10^-9` at the bottom, for every length shift `σ ∈ [0.1258195, 0.12582]`. -/
theorem aStar_window (σ : ℝ) (h1 : 1258195 / 10 ^ 7 ≤ σ) (h2 : σ ≤ 12582 / 10 ^ 5) :
    341786 / 10 ^ 6 + 1 / 10 ^ 9 < (Real.log 3 - σ * Real.log 2) / Real.log (17/8) - 1 ∧
      (Real.log 3 - σ * Real.log 2) / Real.log (17/8) - 1 < 341787 / 10 ^ 6 := by
  have a := log3_gt; have b := log3_lt; have c := log2_gt; have e := log2_lt
  have f := logM_lt; have g := logM_gt
  have hM : 0 < Real.log (17/8) := Real.log_pos (by norm_num)
  have hσ0 : 0 ≤ σ := le_trans (by norm_num) h1
  have hNlo : l3lo - 12582 / 10 ^ 5 * l2hi ≤ Real.log 3 - σ * Real.log 2 := by
    have : σ * Real.log 2 ≤ 12582 / 10 ^ 5 * l2hi := by
      have h20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc σ * Real.log 2 ≤ 12582 / 10 ^ 5 * Real.log 2 := mul_le_mul_of_nonneg_right h2 h20
        _ ≤ 12582 / 10 ^ 5 * l2hi := by nlinarith
    linarith
  have hNhi : Real.log 3 - σ * Real.log 2 ≤ l3hi - 1258195 / 10 ^ 7 * l2lo := by
    have : 1258195 / 10 ^ 7 * l2lo ≤ σ * Real.log 2 := by
      have hl0 : (0 : ℝ) ≤ l2lo := by norm_num [l2lo]
      calc 1258195 / 10 ^ 7 * l2lo ≤ σ * l2lo := mul_le_mul_of_nonneg_right h1 hl0
        _ ≤ σ * Real.log 2 := mul_le_mul_of_nonneg_left c.le hσ0
    linarith
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hM]
    have : (341786 / 10 ^ 6 + 1 / 10 ^ 9 + 1 : ℝ) * mhi < l3lo - 12582 / 10 ^ 5 * l2hi := by
      norm_num [mhi, l3lo, l2hi]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hM]
    have : l3hi - 1258195 / 10 ^ 7 * l2lo < (341787 / 10 ^ 6 + 1 : ℝ) * mlo := by
      norm_num [mlo, l3hi, l2lo]
    nlinarith

end

end Selector.Numerics
