import Submission.Multiscale.PlanStageTrees
import Submission.Multiscale.PlanStageLocalCodesDry

set_option autoImplicit false

/-! # Stage D2: the local-label numerics and the trees stage

`localCodes` is the `LocalCodes` interface of `PlanStageTreesDry` (red source codes `srcCN`,
destination test `dstWN`, packed local index `pkWN` of `PlanStageLocalCodesMath`, with the
`Dry` derivations of `PlanStageLocalCodesDry`), and `stage_trees` is the `trees` field of
`PlannerSpec.Stages`. -/

namespace Multiscale.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM Multiscale.PlannerSpec

/-- The local-label numerics of the free rectangles. -/
noncomputable def localCodes : LocalCodes where
  srcC := srcCN
  dstW := dstWN
  pkW := pkWN
  src_spec := fun k e l he hl => src_spec' k e l he hl
  dst_spec := fun k j v hj => dst_spec' k j v hj
  pk_spec := fun k j v hj _ => pk_spec' k j v hj
  src_dry := by intro κ c π hc e l he hl _ _; exact src_dryL hc he hl
  dst_dry := by intro κ c π hc j u hj hu _ _; exact dst_dryL hc hj hu
  pk_dry := by intro κ c π hc j u hj hu _ _; exact pk_dryL hc hj hu

/-- **Stage D2**: the `trees` field of `PlannerSpec.Stages`. -/
theorem stage_trees : b3.Dry small TTrees trees := stage_trees' localCodes

end Multiscale.PlanStageTrees
