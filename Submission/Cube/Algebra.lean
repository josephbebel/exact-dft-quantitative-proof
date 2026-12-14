import Submission.AdaptiveNative.MiddleLayer
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option autoImplicit false

/-! # Full-cube subset sums: the abstract algebra

Over a ring `R` acting on a module `M`, a commuting family `Q : ι → R` gives the
weighted subset sums
* `up c x X   = ∑_{Y ⊆ X} c^{|X \ Y|} Q_{X \ Y} x_Y`   (ascending, step weight `c Q_j`),
* `down x Y   = ∑_{X ⊇ Y} Q_{X \ Y} x_X`                (descending),
* `gradeSign x S = (-1)^{|S|} x_S`.
For involutions, `up 1 ∘ gradeSign ∘ down ∘ up (-1)` sends `x` to `S ↦ Q_ι x_{Sᶜ}`
(`three_pass_proof`). This is a tensor product of the single-symbol identity `[[I,0],[Q,I]] diag(I,-I) [[I,Q],[0,I]] [[I,0],[-Q,I]] = [[0,Q],[Q,0]]`.

Edge-ordered execution: `runRows c es x` processes a list of single-symbol edges in
order, adding `c • Q_j` times the current source row to the destination row.
`runRows_paths_proof` expands the result over time-increasing paths, counted by
`pathCount`. When every interval has exactly one rising path (`RisingUp`, `RisingDown`), the
result is the subset sum (`runRows_up_proof`, `runRows_down_proof`).

The theorems are proved in `Submission/Cube/AlgebraProofs.lean`. -/

namespace Cube.Algebra
open Finset

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [AddCommGroup M] [Module R M]
variable (Q : ι → R) (hc : ∀ i j, Commute (Q i) (Q j))

/-- Product of the queries of a subset (order irrelevant). -/
abbrev word (S : Finset ι) : R := AdaptiveDFT.MiddleLayer.word Q hc S

/-- Ascending weighted subset sum with integer step weight `c`. -/
def up (c : ℤ) (x : Finset ι → M) (X : Finset ι) : M :=
  ∑ Y ∈ X.powerset, (c ^ (X \ Y).card) • (word Q hc (X \ Y) • x Y)

/-- Descending weighted subset sum. -/
def down (x : Finset ι → M) (Y : Finset ι) : M :=
  ∑ X ∈ univ.filter (fun X => Y ⊆ X), word Q hc (X \ Y) • x X

/-- The grade sign `(-1)^{|S|}`. -/
def gradeSign (x : Finset ι → M) (S : Finset ι) : M := ((-1 : ℤ) ^ S.card) • x S

/-- The three subset-sum passes in temporal order: ascending with `-Q`,
descending with `Q`, grade sign, ascending with `Q`. -/
def threePass (x : Finset ι → M) : Finset ι → M :=
  up Q hc 1 (gradeSign (down Q hc (up Q hc (-1) x)))

/-! `three_pass_proof` (`threePass Q hc x S = word Q hc univ • x Sᶜ` for involutions) and
`up_neg_proof` (`up Q hc (-1) x = gradeSign (up Q hc 1 (gradeSign x))`) are in
`Submission/Cube/AlgebraProofs.lean`. -/

/-! ## Edge-ordered execution -/

/-- A single-symbol edge of the Boolean lattice. `up = true`: `src → insert sym src`;
`up = false`: `src → src.erase sym`. -/
structure Edge (ι : Type*) where
  src : Finset ι
  sym : ι
  up : Bool

variable {Q hc}

def Edge.dst (e : Edge ι) : Finset ι := if e.up then insert e.sym e.src else e.src.erase e.sym

/-- A valid edge changes its source by exactly its symbol. -/
def Edge.Valid (e : Edge ι) : Prop := if e.up then e.sym ∉ e.src else e.sym ∈ e.src

variable (Q)

/-- One sequential event: `x_dst += c • Q_sym • x_src`. -/
def stepRows (c : ℤ) (e : Edge ι) (x : Finset ι → M) : Finset ι → M :=
  Function.update x e.dst (x e.dst + c • (Q e.sym • x e.src))

/-- The sequential edge-ordered algorithm. -/
def runRows (c : ℤ) (es : List (Edge ι)) (x : Finset ι → M) : Finset ι → M :=
  es.foldl (fun y e => stepRows Q c e y) x

/-- Number of paths `S → T` whose edges occur in increasing list order. -/
def pathCount (es : List (Edge ι)) : Finset ι → Finset ι → ℕ :=
  es.foldl (fun N e => fun S T => N S T + if T = e.dst then N S e.src else 0)
    (fun S T => if S = T then 1 else 0)

variable (hc)

/-! The path expansion is `runRows_paths_proof` in `Submission/Cube/AlgebraProofs.lean`. -/

/-- The rising-path property for an upward list: exactly one rising path for
every interval `S ⊆ T`, none otherwise. -/
def RisingUp (es : List (Edge ι)) : Prop :=
  ∀ S T, pathCount es S T = if S ⊆ T then 1 else 0

def RisingDown (es : List (Edge ι)) : Prop :=
  ∀ S T, pathCount es S T = if T ⊆ S then 1 else 0

/-! Rising edge lists compute the subset sums: `runRows_up_proof`, `runRows_down_proof` in
`Submission/Cube/AlgebraProofs.lean`. -/

end Cube.Algebra
