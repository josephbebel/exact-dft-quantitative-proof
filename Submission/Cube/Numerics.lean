import Submission.Multiscale.Numerics
import Submission.Cube.Policy
set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The full-cube coefficient of the configured policy

(Phase B7: `cubeC` is the coefficient of the configured policy `Cube.Policy.Cfg`;
`cube_margins_of_gt` is parametric. The `cubeUpper` part below, the numerics of the former
fixed setup, is now in `Cube/PolicyZero.lean`.)

`C_∞ = 1 / (2 (1 - 1/√2) √F_∞)`, `F_∞ = 1/log 3 - log(17/8)/(2 (log 3)^2)`, equals
`2.2075921852974291773004845697984122355847354699712075388016638866305632928508934…`.
Among rationals with numerator and denominator of at most 40 decimal digits, the
closest one above `C_∞` is `cubeUpper` below (its excess is about `1.35·10^-80`).

The policy (`Cube.Policy`, the exact-mass planner at `σ = 0`) has the limit
`Flim = F_∞ - 3/(10^90+1)` (`Cube.Policy.Flim_eq`), so its coefficient
`cubeC = 1 / (2 (1 - 1/√2) √Flim)` exceeds `C_∞` by about `5.5·10^-90`, far below the
excess of `cubeUpper`; `cubeC < cubeUpper` still holds.
The proof reuses the 100-digit bounds on `log 3` and `log (17/8)` from
`Multiscale.Numerics` (their errors are below `10^-100`), plus a 100-digit upper
bound on `√2`; the numeric slack is about `1.2·10^-80`. -/

namespace Cube.Numerics
variable [Cube.Policy.Cfg]
open Multiscale
noncomputable section

/-- The full-cube limit coefficient. -/
def cubeC : ℝ := 1 / (2 * (1 - 1 / Real.sqrt 2) * Real.sqrt Cube.Policy.Flim)

theorem Finf_pos : 0 < Multiscale.Policy.Finf := Multiscale.Policy.Finf_pos

theorem two_sub_sqrt_two : 2 * (1 - 1 / Real.sqrt 2) = 2 - Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linear_combination h2

private lemma cubeC_mul :
    cubeC * (1 - Real.sqrt (1 / 2)) = Real.sqrt (1 / (4 * Cube.Policy.Flim)) := by
  have hF := Cube.Policy.Flim_pos
  have hfp : 0 < Real.sqrt Cube.Policy.Flim := Real.sqrt_pos.2 hF
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht : 0 < 1 - 1 / Real.sqrt 2 := by
    rw [sub_pos, div_lt_one h2p]; nlinarith
  unfold cubeC
  have hne : Real.sqrt 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one,
    Real.sqrt_mul (by norm_num), h4]
  field_simp
  try exact div_self hne

theorem cubeC_pos : 0 < cubeC := by
  have hF := Cube.Policy.Flim_pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  have ht : 0 < 1 - 1 / Real.sqrt 2 := by
    rw [sub_pos, div_lt_one h2p]; nlinarith
  have hfp : 0 < Real.sqrt Cube.Policy.Flim := Real.sqrt_pos.2 hF
  unfold cubeC; positivity

/-- Any coefficient above `cubeC` leaves room for an axis coefficient above the
local limit `√(1/(4F_∞))` and a contraction above `1/2`. -/
theorem cube_margins_of_gt {C : ℝ} (hC : cubeC < C) :
    ∃ a ρ : ℝ, Real.sqrt (1 / (4 * Cube.Policy.Flim)) < a ∧ 1 / 2 < ρ ∧ ρ < 1 ∧
      a + C * Real.sqrt ρ < C := by
  have hC0 : 0 < C := cubeC_pos.trans hC
  set s := Real.sqrt (1 / 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hs1 : s < 1 := by rw [hs, Real.sqrt_lt' (by norm_num)]; norm_num
  have hid := cubeC_mul
  set g := C * (1 - s) - Real.sqrt (1 / (4 * Cube.Policy.Flim)) with hg
  have hg0 : 0 < g := by
    rw [hg, ← hid]; nlinarith
  set δ := min (g / (2 * C)) ((1 - s) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by linarith)
  have hδ1 : δ ≤ g / (2 * C) := min_le_left _ _
  have hδ2 : δ ≤ (1 - s) / 2 := min_le_right _ _
  have hCδ : C * δ ≤ g / 2 := by
    calc C * δ ≤ C * (g / (2 * C)) := mul_le_mul_of_nonneg_left hδ1 hC0.le
      _ = g / 2 := by field_simp
  refine ⟨Real.sqrt (1 / (4 * Cube.Policy.Flim)) + g / 4, (s + δ) ^ 2, by linarith,
    by nlinarith, by nlinarith, ?_⟩
  rw [Real.sqrt_sq (by linarith)]
  nlinarith

end
end Cube.Numerics

