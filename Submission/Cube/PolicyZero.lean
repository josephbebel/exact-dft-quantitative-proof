import Submission.Cube.Numerics

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The zero-shift configuration of the cube policy

`cfgZero : Cube.Policy.Cfg` is the setup `D = 10^90 + 1`, `σ = 0`, `δ = 0`. Its limit is
`Flim = F_∞ − 3/(10^90+1)` (`Flim_eq`), with `F_∞ = 1/log 3 - log(17/8)/(2 (log 3)^2)`, and
its coefficient `cubeC` is below `cubeUpper` (`cubeC_lt_cubeUpper`), a rational with
40-digit numerator and denominator above `C_∞ = 1 / (2 (1 - 1/√2) √F_∞) ≈ 2.20759218529742`.
The proof uses the 100-digit bounds on `log 3` and `log (17/8)` from `Multiscale.Numerics` and
a 100-digit upper bound on `√2`. The selector hypothesis holds trivially (`θn = 0`: nothing is
heavy). -/

namespace Cube.PolicyZero
open Selector.Planner (Params N')

/-- The odd block-count floor. -/
def Dz : ℕ := 10 ^ 90 + 1

/-- The planner parameters at length shift `σ = 0`. -/
def zeroParams : Params where
  D := Dz
  θn := 0
  θd := 1
  hD := ⟨5 * 10 ^ 89, by norm_num [Dz]⟩
  hθd := Nat.one_pos

theorem zeroParams_N' : N' zeroParams = Real.log 3 := by
  simp [N', zeroParams]

theorem Dz_real : ((zeroParams.D : ℕ) : ℝ) = 10 ^ 90 + 1 := by
  simp only [zeroParams, Dz]; push_cast; ring

private lemma one_lt_log3 : 1 < Real.log 3 := by
  have := Multiscale.Numerics.log_three_gt
  have : (1 : ℝ) < Multiscale.Numerics.logThreeLower := by
    norm_num [Multiscale.Numerics.logThreeLower]
  linarith

private lemma log3_le_two : Real.log 3 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith

/-- The limit at `zeroParams` is `F_∞ - 3/Dz`. -/
theorem limit_eq :
    SelectorPolicy.limit zeroParams 0 1 = Multiscale.Policy.Finf - 3 / (10 ^ 90 + 1 : ℝ) := by
  unfold SelectorPolicy.limit Multiscale.Policy.Finf
  rw [zeroParams_N', Dz_real]
  simp

private lemma limit_pos : 0 < SelectorPolicy.limit zeroParams 0 1 := by
  rw [limit_eq]
  have h := Multiscale.Numerics.Finf_gt
  have hlo : (3 : ℝ) / (10 ^ 90 + 1) <
      1 / AdaptiveDFT.OptimalCoefficientNumerics.logUpper -
        Multiscale.Numerics.logRatioUpper / (2 * Multiscale.Numerics.logThreeLower ^ 2) := by
    norm_num [AdaptiveDFT.OptimalCoefficientNumerics.logUpper, Multiscale.Numerics.logRatioUpper,
      Multiscale.Numerics.logThreeLower]
  linarith

/-- The setup: `D = 10^90 + 1`, `σ = 0`, `δ = 0`. -/
def zeroSetup : SelectorPolicy.Setup where
  P := zeroParams
  δn := 0
  δd := 1
  hδd := Nat.one_pos
  hN1 := by rw [zeroParams_N']; exact one_lt_log3.le
  hD3 := by simp only [zeroParams, Dz]; norm_num
  hDN := by rw [zeroParams_N', Dz_real]; have := log3_le_two; nlinarith
  hMN := by
    rw [zeroParams_N', Dz_real]
    have hM := Multiscale.Numerics.log_ratio_lt
    have hM0 : 0 < Real.log (17 / 8) := Real.log_pos (by norm_num)
    have hU : Multiscale.Numerics.logRatioUpper < 4 / 5 := by
      norm_num [Multiscale.Numerics.logRatioUpper]
    have hD : 1 / (10 ^ 90 + 1 : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num
    have := one_lt_log3
    nlinarith
  hpos := limit_pos

theorem zero_axis : SelectorPolicy.axisLimit zeroSetup < N' zeroSetup.P := by
  apply SelectorPolicy.axisLimit_lt_N'
  have hF : SelectorPolicy.Flim zeroSetup = _ := limit_eq
  change 1 < 4 * SelectorPolicy.Flim zeroSetup * N' zeroParams ^ 2
  rw [zeroParams_N', hF]
  have h := Multiscale.Numerics.Finf_gt
  have hlo : (1 : ℝ) / 2 <
      1 / AdaptiveDFT.OptimalCoefficientNumerics.logUpper -
        Multiscale.Numerics.logRatioUpper / (2 * Multiscale.Numerics.logThreeLower ^ 2) -
          3 / (10 ^ 90 + 1 : ℝ) := by
    norm_num [AdaptiveDFT.OptimalCoefficientNumerics.logUpper, Multiscale.Numerics.logRatioUpper,
      Multiscale.Numerics.logThreeLower]
  have h3 := one_lt_log3
  have : (1 : ℝ) < Real.log 3 ^ 2 := by nlinarith
  nlinarith

theorem zero_shape : 1 / 2 ≤ (1 / N' zeroSetup.P - 2 / zeroSetup.P.D) * Real.log 2 := by
  change 1 / 2 ≤ (1 / N' zeroParams - 2 / ((zeroParams.D : ℕ) : ℝ)) * Real.log 2
  rw [zeroParams_N', Dz_real]
  have hu := AdaptiveDFT.OptimalCoefficientNumerics.log_three_lt
  have hU : AdaptiveDFT.OptimalCoefficientNumerics.logUpper ≤ 11 / 10 := by
    norm_num [AdaptiveDFT.OptimalCoefficientNumerics.logUpper]
  have h3 := one_lt_log3
  have hinv : 10 / 11 ≤ 1 / Real.log 3 := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hD : 2 / (10 ^ 90 + 1 : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num
  have hl2 := Real.log_two_gt_d9
  nlinarith

/-- **The zero-shift configuration** (`D = 10^90 + 1`, `σ = 0`, `δ = 0`). -/
noncomputable def cfgZero : Policy.Cfg where
  S := zeroSetup
  hAx := zero_axis
  hShape := zero_shape
  hSel := Or.inl rfl

attribute [local instance] cfgZero

theorem Flim_eq : Policy.Flim = Multiscale.Policy.Finf - 3 / (10 ^ 90 + 1 : ℝ) := limit_eq

/-- A rational above `cubeC` with 40-digit numerator and denominator (`cubeC_lt_cubeUpper`). -/
def cubeUpper : ℚ :=
  9409002501120211902568056984452382989669 / 4262110802794192620739628339405243827532

/-- The fraction defining `cubeUpper` is reduced. -/
theorem cubeUpper_coprime :
    Nat.Coprime 9409002501120211902568056984452382989669
      4262110802794192620739628339405243827532 := by
  norm_num

theorem cubeUpper_num_den :
    cubeUpper.num = 9409002501120211902568056984452382989669 ∧
      cubeUpper.den = 4262110802794192620739628339405243827532 := by
  have he : cubeUpper = ((9409002501120211902568056984452382989669 : ℤ) : ℚ) /
      ((4262110802794192620739628339405243827532 : ℤ) : ℚ) := by
    unfold cubeUpper; push_cast; rfl
  have hc : Nat.Coprime (9409002501120211902568056984452382989669 : ℤ).natAbs
      (4262110802794192620739628339405243827532 : ℤ).natAbs := cubeUpper_coprime
  rw [he]
  refine ⟨Rat.num_div_eq_of_coprime (by norm_num) hc, ?_⟩
  have := Rat.den_div_eq_of_coprime (by norm_num) hc
  exact_mod_cast this

/-- `√2` from above, 100 digits. -/
noncomputable def sqrtTwoUpper : ℝ :=
  (14142135623730950488016887242096980785696718753769480731766797379907324784621070388503875343276415728 : ℝ) / 10^100

theorem sqrt_two_lt : Real.sqrt 2 < sqrtTwoUpper :=
  (Real.sqrt_lt' (by norm_num [sqrtTwoUpper])).2 (by norm_num [sqrtTwoUpper])

open AdaptiveDFT.OptimalCoefficientNumerics (logUpper) in
theorem cubeC_lt_cubeUpper : Numerics.cubeC < (cubeUpper : ℝ) := by
  have hF : 1 / logUpper - Multiscale.Numerics.logRatioUpper / (2 * Multiscale.Numerics.logThreeLower ^ 2) -
      3 / (10 ^ 90 + 1 : ℝ) < Cube.Policy.Flim := by
    rw [Flim_eq]; linarith [Multiscale.Numerics.Finf_gt]
  have hF0 := Cube.Policy.Flim_pos
  have h2 := sqrt_two_lt
  have hq : (cubeUpper : ℝ) = (9409002501120211902568056984452382989669 : ℝ) /
      4262110802794192620739628339405243827532 := by
    unfold cubeUpper; push_cast; ring
  set q : ℝ := (cubeUpper : ℝ) with hqdef
  have hFL0 : (0 : ℝ) < 1 / logUpper - Multiscale.Numerics.logRatioUpper / (2 * Multiscale.Numerics.logThreeLower ^ 2) -
      3 / (10 ^ 90 + 1 : ℝ) := by
    norm_num [logUpper, Multiscale.Numerics.logRatioUpper, Multiscale.Numerics.logThreeLower]
  have hnum : 1 < q ^ 2 * (6 - 4 * sqrtTwoUpper) *
      (1 / logUpper - Multiscale.Numerics.logRatioUpper / (2 * Multiscale.Numerics.logThreeLower ^ 2) -
        3 / (10 ^ 90 + 1 : ℝ)) := by
    rw [hq]
    norm_num [sqrtTwoUpper, logUpper, Multiscale.Numerics.logRatioUpper, Multiscale.Numerics.logThreeLower]
  have hq0 : (0 : ℝ) < q := by rw [hq]; norm_num
  have hs6 : (0 : ℝ) < 6 - 4 * sqrtTwoUpper := by norm_num [sqrtTwoUpper]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < 2 - Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hsF0 : 0 < Real.sqrt Cube.Policy.Flim := Real.sqrt_pos.2 hF0
  have hsF : Real.sqrt Cube.Policy.Flim ^ 2 = Cube.Policy.Flim := Real.sq_sqrt hF0.le
  have hsq : (q * ((2 - Real.sqrt 2) * Real.sqrt Cube.Policy.Flim)) ^ 2 =
      q ^ 2 * (6 - 4 * Real.sqrt 2) * Cube.Policy.Flim := by
    have h62 : (2 - Real.sqrt 2) ^ 2 = 6 - 4 * Real.sqrt 2 := by nlinarith
    rw [mul_pow, mul_pow, hsF, h62]; ring
  have hA : q ^ 2 * (6 - 4 * sqrtTwoUpper) ≤ q ^ 2 * (6 - 4 * Real.sqrt 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB : q ^ 2 * (6 - 4 * sqrtTwoUpper) *
      (1 / logUpper - Multiscale.Numerics.logRatioUpper / (2 * Multiscale.Numerics.logThreeLower ^ 2) -
        3 / (10 ^ 90 + 1 : ℝ)) ≤
      q ^ 2 * (6 - 4 * Real.sqrt 2) * Cube.Policy.Flim :=
    mul_le_mul hA hF.le hFL0.le (by nlinarith)
  have hkey : (1 : ℝ) ^ 2 < (q * ((2 - Real.sqrt 2) * Real.sqrt Cube.Policy.Flim)) ^ 2 := by
    rw [hsq]; linarith
  have hlt : 1 < q * ((2 - Real.sqrt 2) * Real.sqrt Cube.Policy.Flim) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hkey
  unfold Numerics.cubeC
  rw [Numerics.two_sub_sqrt_two, div_lt_iff₀ (by positivity)]
  exact hlt


end Cube.PolicyZero
