import Submission.Cube.SelectorPolicy
import Submission.Selector.Allocation

set_option autoImplicit false

/-! # The selector hypotheses of a policy setup

Phase B7. The hypotheses under which the solved selector weight cancels every odd heavy type
and divides validly (`Cube.SelectorCore.exists_good`), stated on a `SelectorPolicy.Setup`
alone, so that they can be carried by the policy configuration `Cube.Policy.Cfg`:

* `EntropyStatement K D a* c δE` at the setup's block floor `D`, at the planner's grid origin
  `a* = N'/ln(17/8) − 1`, and at a cutoff `c ≥ θn/θd`;
* the numeric side conditions of `Selector.Planner.weights_eventually` and
  `Selector.Planner.band_eventually`: `selMargin K < δE/4`, `8K < 11 δE D`, `2K ≤ D`, and
  `0 < δE ≤ δn/δd`. -/

namespace Cube.SelectorPolicy
open Selector.Planner (N')

/-- The margin of `Planner.weights_eventually` for the grid `K`. -/
noncomputable def selMargin (S : Setup) (K : ℕ) : ℝ :=
  1 / (Real.log (17 / 8) * (1 / N' S.P - 2 / S.P.D)) -
    N' S.P / Real.log (17 / 8) + 2 / (2 * (S.P.D / (2 * K)) : ℕ) + 3 * K / S.P.D

/-- The selector hypotheses at a setup. -/
structure SelHyp (S : Setup) (K : ℕ) (aStar cutoff δE : ℝ) : Prop where
  hK : 0 < K
  hKD : 2 * K ≤ S.P.D
  hE : Selector.EntropyStatement K S.P.D aStar cutoff δE
  haStar : aStar = N' S.P / Real.log (17 / 8) - 1
  hcut : (S.P.θn : ℝ) / S.P.θd ≤ cutoff
  hδE : 0 < δE
  hη : selMargin S K < δE / 4
  hKδ : 8 * (K : ℝ) < 11 * δE * S.P.D
  hδ : δE ≤ (S.δn : ℝ) / S.δd

end Cube.SelectorPolicy
