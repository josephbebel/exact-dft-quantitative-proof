import Submission.Selector.Numerics
import Submission.Multiscale.Numerics

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # Capacity at the limit length shift

At the exact rate `ρ* = sharedRateExact`, `entropyStatement_of_layerBound` admits every cutoff
`c` with `c · ln 2 ≤ (1 − 2K/D)(ρ* − 1/(1.6 K))`; `Selector.shared_final_exact` checks this
numerically at the fixed cutoff `c = 0.12581986`. The supremum
`c_sup = 0.125819862506557345163320511243258003864146232821012639449522950585376632312…` is
irrational (it is a rational divided by `ln 2`). Survivors are counted at the cutoff and the
planner's length test runs at the shift `σ`, so `σ ≤ c` and the best choice is `σ = c`.

`sigmaStar` is `c_sup` rounded down to 90 decimals, through a 100-digit upper bound on `ln 2`.
At `σ★ = sigmaStar`, with `D = 10^35 + 1` and `δ = 10^-10` (the parameters of the price
certificate), the capacity `1/N − ln(17/8)/(2N²) − 3/D − 4δ`, `N = ln 3 − σ★ ln 2`, is
`0.62029070310218245199596101701728357640986…`; `limitRow_capacity` bounds it below by
`limitFlo`.

The 100-digit bounds on `ln 2` use Mathlib's `atanh` series at `x = 1/3` with a geometric tail,
as in `Selector.Numerics.log2_gt/lt`. The bounds on `ln 3` and `ln(17/8)` are the 100-digit
ones of `Multiscale.Numerics` and `OptimalCoefficientNumerics`. -/

namespace Selector.Numerics
open Finset
noncomputable section

/-- `ln 2` from below, 100 digits. -/
def l2lo100 : ℝ :=
  6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875 / 10 ^ 100

/-- `ln 2` from above, 100 digits. -/
def l2hi100 : ℝ :=
  6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186876 / 10 ^ 100

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
set_option exponentiation.threshold 1024 in
theorem log2_gt100 : l2lo100 < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 110
  rw [show (1 + (1/3 : ℝ)) / (1 - 1/3) = 2 by norm_num] at h
  have hs : l2lo100 < (2 : ℝ) * ∑ i ∈ range 110, (1/3 : ℝ) ^ (2*i+1) / (2*(i:ℝ)+1) := by
    norm_num [l2lo100, Finset.sum_range_succ]
  linarith only [h, hs]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
set_option exponentiation.threshold 1024 in
theorem log2_lt100 : Real.log 2 < l2hi100 := by
  have h := Real.log_div_le_sum_range_add (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 110
  rw [show (1 + (1/3 : ℝ)) / (1 - 1/3) = 2 by norm_num] at h
  have hs : (2 : ℝ) * ((∑ i ∈ range 110, (1/3 : ℝ) ^ (2*i+1) / (2*(i:ℝ)+1)) +
      (1/3 : ℝ) ^ (2*110+1) / (1 - (1/3 : ℝ) ^ 2)) < l2hi100 := by
    norm_num [l2hi100, Finset.sum_range_succ]
  linarith only [h, hs]

/-- Numerator of the limit length shift `σ★ = sigmaStarNum / 10^90`. -/
def sigmaStarNum : ℕ :=
  125819862506557345163320511243258003864146232821012639449522950585376632312227802135743817

/-- The limit length shift: the exact-rate cutoff supremum `c_sup`, rounded down to 90 digits. -/
def sigmaStar : ℝ := (sigmaStarNum : ℝ) / 10 ^ 90

theorem sigmaStar_window : 1258195 / 10 ^ 7 ≤ sigmaStar ∧ sigmaStar ≤ 12582 / 10 ^ 5 := by
  unfold sigmaStar sigmaStarNum; constructor <;> norm_num

/-- A lower bound for the capacity at `σ★` (exact rational, `≈ 0.6202907031021824519959610170`). -/
def limitFlo : ℝ :=
  1 / (AdaptiveDFT.OptimalCoefficientNumerics.logUpper - sigmaStar * l2lo100) -
    Multiscale.Numerics.logRatioUpper /
      (2 * (Multiscale.Numerics.logThreeLower - sigmaStar * l2hi100) ^ 2) -
    3 / (10 ^ 35 + 1 : ℝ) - 4 * (1 / 10 ^ 10 : ℝ)

/-- **The capacity at the limit shift** is at least `limitFlo`. -/
theorem limitRow_capacity :
    limitFlo ≤
      1 / (Real.log 3 - sigmaStar * Real.log 2) -
      Real.log (17/8) / (2 * (Real.log 3 - sigmaStar * Real.log 2) ^ 2) -
      3 / (10 ^ 35 + 1 : ℝ) - 4 * (1 / 10 ^ 10 : ℝ) := by
  have a := Multiscale.Numerics.log_three_gt
  have b := AdaptiveDFT.OptimalCoefficientNumerics.log_three_lt
  have c := log2_gt100
  have e := log2_lt100
  have f := Multiscale.Numerics.log_ratio_lt
  have hσ : 0 ≤ sigmaStar := by unfold sigmaStar; positivity
  have hM0 : 0 ≤ Real.log (17/8) := Real.log_nonneg (by norm_num)
  set N := Real.log 3 - sigmaStar * Real.log 2
  have hNhi : N ≤ AdaptiveDFT.OptimalCoefficientNumerics.logUpper - sigmaStar * l2lo100 := by
    have := mul_le_mul_of_nonneg_left c.le hσ; simp only [N]; linarith
  have hNlo : Multiscale.Numerics.logThreeLower - sigmaStar * l2hi100 ≤ N := by
    have := mul_le_mul_of_nonneg_left e.le hσ; simp only [N]; linarith
  have hlo : 0 < Multiscale.Numerics.logThreeLower - sigmaStar * l2hi100 := by
    unfold sigmaStar sigmaStarNum Multiscale.Numerics.logThreeLower l2hi100; norm_num
  have hN0 : 0 < N := lt_of_lt_of_le hlo hNlo
  have h1 : 1 / (AdaptiveDFT.OptimalCoefficientNumerics.logUpper - sigmaStar * l2lo100) ≤ 1 / N :=
    one_div_le_one_div_of_le hN0 hNhi
  have h2 : Real.log (17/8) / (2 * N ^ 2) ≤ Multiscale.Numerics.logRatioUpper /
      (2 * (Multiscale.Numerics.logThreeLower - sigmaStar * l2hi100) ^ 2) := by
    apply div_le_div₀ (hM0.trans f.le) f.le (by positivity)
    have := pow_le_pow_left₀ hlo.le hNlo 2
    linarith
  unfold limitFlo
  linarith

end

end Selector.Numerics
