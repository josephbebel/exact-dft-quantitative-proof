import Submission.Selector.SolveGram
import Submission.Multiscale.PlanStageSpectraGrain

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # The weight solve on the machine: elimination without pivoting on scalar tapes

Phase B, step B6b-3 (`notes/dft-phaseB-design.md`, "Status B6b", plan item 3). Generic `Dry`
derivations, on any bench, of the loop form of `Selector.Solve` (`SolveElim.lean`):

* tables: a size-`m` square table `A` is the tape `sq m A` (entry `(i,j)` at `i·m + j`), a
  vector is `vec m v`, an `a × b` table is `rect a b M`;
* `fwdG`: the forward loop, state `fwd m A v k = (sq (m−k) (stage A k), vec (m−k) (stageRhs A v k))`,
  one `schur` step per iteration (`fwd_succ`, from `stage_succ'`/`stageRhs_succ'`); every
  `inv` is of a pivot, so the run is valid when the pivots are nonzero;
* `solveG`: the descending back-substitution loop (`bsub_succ`, from `solve_backsub`); at
  step `s` the stage `k = m−1−s` is recomputed by `fwdG`;
* `gramG`: the Gram table `sq a (gram b M)` from `rect a b M`;
* `csumG`, `cprodG`: scalar sums and products over `j < n`.

The cost is `poly(S)` (the `Dry` judgment); the sizes `m`, `a`, `b` only need `Small S`. -/

namespace Cube.WeightElim
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Selector.Solve
open Multiscale.PlanCanParams (grain_sub grain_lift)

noncomputable section

/-! ## Tables as tapes -/

/-- A square table of size `m` as a tape (row-major). -/
def sq (m : ℕ) (A : ℕ → ℕ → ℂ) : Tape ℂ := Tape.tab (m * m) fun e => A (e / m) (e % m)

/-- An `a × b` table as a tape (row-major). -/
def rect (a b : ℕ) (M : ℕ → ℕ → ℂ) : Tape ℂ := Tape.tab (a * b) fun e => M (e / b) (e % b)

/-- A vector of length `m` as a tape. -/
def vec (m : ℕ) (v : ℕ → ℂ) : Tape ℂ := Tape.tab m v

theorem idx_div {i j m : ℕ} (hj : j < m) : (i * m + j) / m = i := by
  have hm : 0 < m := by omega
  rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, zero_add]

theorem idx_mod {i j m : ℕ} (hj : j < m) : (i * m + j) % m = j := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem idx_lt {i j a m : ℕ} (hi : i < a) (hj : j < m) : i * m + j < a * m := by
  have : (i + 1) * m ≤ a * m := Nat.mul_le_mul_right _ hi
  rw [add_mul, one_mul] at this
  omega

theorem rect_look (a b : ℕ) (M : ℕ → ℕ → ℂ) {i j : ℕ} (hi : i < a) (hj : j < b) :
    (rect a b M).look (i * b + j) 0 = M i j := by
  rw [rect, Tape.look_tab, if_pos (idx_lt hi hj), idx_div hj, idx_mod hj]

theorem sq_look (m : ℕ) (A : ℕ → ℕ → ℂ) {i j : ℕ} (hi : i < m) (hj : j < m) :
    (sq m A).look (i * m + j) 0 = A i j :=
  rect_look m m A hi hj

theorem sq_look0 (m : ℕ) (A : ℕ → ℕ → ℂ) {j : ℕ} (hj : j < m) : (sq m A).look j 0 = A 0 j := by
  have := sq_look m A (i := 0) (by omega) hj
  rwa [zero_mul, zero_add] at this

theorem sq_lookc (m : ℕ) (A : ℕ → ℕ → ℂ) {i : ℕ} (hi : i < m) :
    (sq m A).look (i * m) 0 = A i 0 := by
  have := sq_look m A hi (j := 0) (by omega)
  rwa [add_zero] at this

theorem vec_look (m : ℕ) (v : ℕ → ℂ) {i : ℕ} (hi : i < m) : (vec m v).look i 0 = v i := by
  rw [vec, Tape.look_tab, if_pos hi]

theorem sq_ext (m : ℕ) (A : ℕ → ℕ → ℂ) (f : ℕ → ℂ) (h : ∀ e < m * m, A (e / m) (e % m) = f e) :
    sq m A = Tape.tab (m * m) f :=
  Multiscale.PlanCanList.tab_congr h

theorem vec_ext (m : ℕ) (v f : ℕ → ℂ) (h : ∀ i < m, v i = f i) : vec m v = Tape.tab m f :=
  Multiscale.PlanCanList.tab_congr h

/-! ## The machine step on tapes -/

/-- One elimination step on the square tape of size `M` (machine form of `schur`). -/
def stepT (M : ℕ) (T : Tape ℂ) : Tape ℂ :=
  Tape.tab ((M - 1) * (M - 1)) fun e =>
    T.look ((e / (M - 1) + 1) * M + (e % (M - 1) + 1)) 0 -
      T.look ((e / (M - 1) + 1) * M) 0 * (T.look (e % (M - 1) + 1) 0 * (T.look 0 0)⁻¹)

/-- One elimination step on the right side (machine form of `schurRhs`). -/
def stepR (M : ℕ) (T R : Tape ℂ) : Tape ℂ :=
  Tape.tab (M - 1) fun i => R.look (i + 1) 0 - T.look ((i + 1) * M) 0 * (R.look 0 0 * (T.look 0 0)⁻¹)

/-- The forward state after `k` steps. -/
def fwd (m : ℕ) (A : ℕ → ℕ → ℂ) (v : ℕ → ℂ) (k : ℕ) : Tape ℂ × Tape ℂ :=
  (sq (m - k) (stage A k), vec (m - k) (stageRhs A v k))

theorem fwd_zero (m : ℕ) (A : ℕ → ℕ → ℂ) (v : ℕ → ℂ) : fwd m A v 0 = (sq m A, vec m v) := by
  simp [fwd, stage, stageRhs]

theorem fwd_piv (m : ℕ) (A : ℕ → ℕ → ℂ) (v : ℕ → ℂ) {k : ℕ} (hk : k < m) :
    (fwd m A v k).1.look 0 0 = pivot A k :=
  sq_look0 (m - k) (stage A k) (by omega)

/-- **The forward loop body** is the machine step. -/
theorem fwd_succ (m : ℕ) (A : ℕ → ℕ → ℂ) (v : ℕ → ℂ) {k : ℕ} (hk : k < m) :
    fwd m A v (k + 1) = (stepT (m - k) (fwd m A v k).1,
      stepR (m - k) (fwd m A v k).1 (fwd m A v k).2) := by
  have hM : m - k - 1 = m - (k + 1) := by omega
  unfold fwd stepT stepR
  simp only [← hM]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · refine sq_ext _ _ _ fun e he => ?_
    have hm1 : 0 < m - k - 1 := by
      rcases Nat.eq_zero_or_pos (m - k - 1) with h | h
      · rw [h] at he; simp at he
      · exact h
    have hi : e / (m - k - 1) < m - k - 1 := by
      rw [Nat.div_lt_iff_lt_mul hm1]; exact he
    have hj : e % (m - k - 1) < m - k - 1 := Nat.mod_lt _ hm1
    rw [stage_succ', sq_look _ _ (by omega) (by omega), sq_lookc _ _ (by omega),
      sq_look0 _ _ (by omega), sq_look0 _ _ (by omega)]
    simp only [schur, div_eq_mul_inv, mul_assoc]
  · refine vec_ext _ _ _ fun i hi => ?_
    rw [stageRhs_succ', vec_look _ _ (by omega), vec_look _ _ (by omega),
      sq_lookc _ _ (by omega), sq_look0 _ _ (by omega)]
    simp only [schurRhs, div_eq_mul_inv, mul_assoc]

/-- The back-substitution state after `s` steps: the unknowns from `m − s` on. -/
def bsub (m : ℕ) (A : ℕ → ℕ → ℂ) (v : ℕ → ℂ) (s : ℕ) : Tape ℂ :=
  vec m fun i => if m - s ≤ i then solve m A v i else 0

/-- The unknown computed at step `s` (`k = m − 1 − s`), machine form of `solve_backsub`. -/
def ystep (m : ℕ) (A : ℕ → ℕ → ℂ) (v : ℕ → ℂ) (s : ℕ) (Y : Tape ℂ) : ℂ :=
  ((fwd m A v (m - 1 - s)).2.look 0 0 -
    ∑ j ∈ range (m - (m - 1 - s) - 1),
      (fwd m A v (m - 1 - s)).1.look (j + 1) 0 * Y.look (m - 1 - s + 1 + j) 0) *
    ((fwd m A v (m - 1 - s)).1.look 0 0)⁻¹

theorem bsub_succ (m : ℕ) (A : ℕ → ℕ → ℂ) (v : ℕ → ℂ) {s : ℕ} (hs : s < m) :
    bsub m A v (s + 1) = Tape.tab m fun i =>
      if (if i = m - 1 - s then 1 else 0) = 0 then (bsub m A v s).look i 0
      else ystep m A v s (bsub m A v s) := by
  unfold bsub vec
  refine Multiscale.PlanCanList.tab_congr fun i hi => ?_
  by_cases hik : i = m - 1 - s
  · subst hik
    rw [if_pos (by omega), if_pos rfl, if_neg one_ne_zero]
    rw [solve_backsub m A v (m - 1 - s) (by omega)]
    unfold ystep fwd
    rw [vec_look _ _ (by omega), sq_look0 _ _ (by omega), div_eq_mul_inv]
    congr 2
    · refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [sq_look0 _ _ (by omega), Tape.look_tab, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg hik, if_pos rfl, Tape.look_tab, if_pos hi]
    by_cases h : m - s ≤ i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem bsub_m (m : ℕ) (A : ℕ → ℕ → ℂ) (v : ℕ → ℂ) : bsub m A v m = vec m (solve m A v) := by
  unfold bsub; simp

/-! ## Derivations -/

section Gen
variable {ι : Type} {b : Bench false ι} {S : ι → ℕ}

/-- Scalar sums over `j < n` of a family derivable on the scan bench. -/
theorem csumG {n : ι → ℕ} (hn : b.Grain S n) (hnS : Small S n) (g : ι → ℕ → ℂ)
    (hg : (b.scan n).Dry (fun d => S d.i) sc fun d => g d.i d.j) :
    b.Dry S sc fun i => ∑ j ∈ range (n i), g i j := by
  let F : ι → ℕ → T sc := fun i j => ∑ l ∈ range j, g i l
  have isc := Multiscale.PlanCanList.climbs_scan b n hn.small sc F
  have tok := Dry.token (t := sc) b n S F
  have gc := Dry.transfer hg isc
  exact cycleG hn hnS F (Dry.congr (PolyCan.zero (cl := .scalar)) fun _ => by simp [F])
    (Dry.congr (PolyCan.add tok gc) fun d => by simp [F, sum_range_succ])

/-- Scalar products over `j < n` of a family derivable on the scan bench. -/
theorem cprodG {n : ι → ℕ} (hn : b.Grain S n) (hnS : Small S n) (g : ι → ℕ → ℂ)
    (hg : (b.scan n).Dry (fun d => S d.i) sc fun d => g d.i d.j) :
    b.Dry S sc fun i => ∏ j ∈ range (n i), g i j := by
  let F : ι → ℕ → T sc := fun i j => ∏ l ∈ range j, g i l
  have isc := Multiscale.PlanCanList.climbs_scan b n hn.small sc F
  have tok := Dry.token (t := sc) b n S F
  have gc := Dry.transfer hg isc
  exact cycleG hn hnS F (Dry.congr Dry.one fun _ => by simp [F])
    (Dry.congr (Dry.mul tok gc) fun d => by simp [F, prod_range_succ])

theorem lookD {T : ι → Tape ℂ} {n : ι → ℕ} (hT : b.Dry S (a sc) T) (hn : b.Grain S n) :
    b.Dry S sc fun i => (T i).look (n i) 0 :=
  Dry.look hT hn.dry

/-- **One elimination step on tapes.** -/
theorem stepG {M : ι → ℕ} (hM : b.Grain S M) (hMS : Small S M) {T R : ι → Tape ℂ}
    (hT : b.Dry S (a sc) T) (hR : b.Dry S (a sc) R) (hp : ∀ i, (T i).look 0 0 ≠ 0) :
    b.Dry S (p (a sc) (a sc)) fun i => (stepT (M i) (T i), stepR (M i) (T i) (R i)) := by
  have hip : b.Dry S sc fun i => ((T i).look 0 0)⁻¹ := PolyCan.inv (lookD hT (Grain.wc 0)) hp
  have hM1 : b.Grain S fun i => M i - 1 := grain_sub hM (Grain.wc 1)
  have hM1S : Small S fun i => M i - 1 := hMS.mono fun _ => Nat.sub_le _ _
  -- the table
  have hn2 : b.Grain S fun i => (M i - 1) * (M i - 1) := hM1.mul hM1
  have hn2S : Small S fun i => (M i - 1) * (M i - 1) := hM1S.mul hM1S
  have tT := Dry.transfer hT (Instant.scan b fun i => (M i - 1) * (M i - 1))
  have tip := Dry.transfer hip (Instant.scan b fun i => (M i - 1) * (M i - 1))
  have e := chopG hn2
  have m1 := grain_lift (n := fun i => (M i - 1) * (M i - 1)) hM1
  have mM := grain_lift (n := fun i => (M i - 1) * (M i - 1)) hM
  have row := (e.div m1).add (Grain.wc 1)
  have col := (e.residue m1).add (Grain.wc 1)
  have i1 := (row.mul mM).add col
  have i2 := row.mul mM
  have body := PolyCan.sub (lookD tT i1) (Dry.mul (lookD tT i2) (Dry.mul (lookD tT col) tip))
  have hTab := arrayG (t := sc) hn2 hn2S (fun i e => (T i).look ((e / (M i - 1) + 1) * M i + (e % (M i - 1) + 1)) 0 -
      (T i).look ((e / (M i - 1) + 1) * M i) 0 * ((T i).look (e % (M i - 1) + 1) 0 *
        ((T i).look 0 0)⁻¹)) body
  -- the right side
  have rR := Dry.transfer hR (Instant.scan b fun i => M i - 1)
  have rT := Dry.transfer hT (Instant.scan b fun i => M i - 1)
  have rip := Dry.transfer hip (Instant.scan b fun i => M i - 1)
  have i' := chopG hM1
  have mM' := grain_lift (n := fun i => M i - 1) hM
  have ii1 := i'.add (Grain.wc 1)
  have body' := PolyCan.sub (lookD rR ii1)
    (Dry.mul (lookD rT (ii1.mul mM')) (Dry.mul (lookD rR (Grain.wc 0)) rip))
  have hVec := arrayG (t := sc) hM1 hM1S (fun i j => (R i).look (j + 1) 0 - (T i).look ((j + 1) * M i) 0 *
      ((R i).look 0 0 * ((T i).look 0 0)⁻¹)) body'
  exact Dry.pair hTab hVec

/-- **The forward elimination loop** for `c ≤ m` steps. -/
theorem fwdG {m c : ι → ℕ} (hm : b.Grain S m) (hmS : Small S m) (hc : b.Grain S c)
    (hcS : Small S c) (hcm : ∀ i, c i ≤ m i) (A : ι → ℕ → ℕ → ℂ) (v : ι → ℕ → ℂ)
    (hA : b.Dry S (a sc) fun i => sq (m i) (A i)) (hv : b.Dry S (a sc) fun i => vec (m i) (v i))
    (hp : ∀ i, ∀ k < m i, pivot (A i) k ≠ 0) :
    b.Dry S (p (a sc) (a sc)) fun i => fwd (m i) (A i) (v i) (c i) := by
  let F : ι → ℕ → T (p (a sc) (a sc)) := fun i k => fwd (m i) (A i) (v i) k
  have tok := Dry.token (t := p (a sc) (a sc)) b c S F
  have mc := Grain.transfer hm (Instant.climbs (t := p (a sc) (a sc)) b c F)
  have jc := strideG hc F
  have hMS : Small (fun e : During c => S e.i) fun e => m e.i - e.j :=
    (hmS.reindex During.i).mono fun _ => Nat.sub_le _ _
  have st := stepG (grain_sub mc jc) hMS (Dry.fst tok) (Dry.snd tok) fun e => by
    have := e.hj; have := hcm e.i
    show (fwd (m e.i) (A e.i) (v e.i) e.j).1.look 0 0 ≠ 0
    rw [fwd_piv _ _ _ (by omega)]
    exact hp e.i e.j (by omega)
  exact cycleG hc hcS F (Dry.congr (Dry.pair hA hv) fun i => (fwd_zero _ _ _).symm)
    (Dry.congr st fun e => by
      have := e.hj; have := hcm e.i
      exact (fwd_succ _ _ _ (by omega)).symm)

/-- **Elimination without pivoting on the machine**: the solution tape, when every pivot is
nonzero. -/
theorem solveG {m : ι → ℕ} (hm : b.Grain S m) (hmS : Small S m) (A : ι → ℕ → ℕ → ℂ)
    (v : ι → ℕ → ℂ) (hA : b.Dry S (a sc) fun i => sq (m i) (A i))
    (hv : b.Dry S (a sc) fun i => vec (m i) (v i)) (hp : ∀ i, ∀ k < m i, pivot (A i) k ≠ 0) :
    b.Dry S (a sc) fun i => vec (m i) (solve (m i) (A i) (v i)) := by
  let F : ι → ℕ → T (a sc) := fun i s => bsub (m i) (A i) (v i) s
  let c := b.climbs m (a sc) F
  have ins : c.Instant b During.i := Instant.climbs b m F
  have tok := Dry.token (t := a sc) b m S F
  have mc := Grain.transfer hm ins
  have sc' := strideG hm F
  have hmS' : Small (fun e : During m => S e.i) fun e => m e.i := hmS.reindex During.i
  -- the stage `k = m − 1 − s`
  have kc := grain_sub (grain_sub mc (Grain.wc 1)) sc'
  have hkS : Small (fun e : During m => S e.i) fun e => m e.i - 1 - e.j :=
    hmS'.mono fun _ => by omega
  have fw := fwdG mc hmS' kc hkS (fun e => by omega) (fun e => A e.i) (fun e => v e.i)
    (Dry.transfer hA ins) (Dry.transfer hv ins) fun e => hp e.i
  -- the sum over `j < m − k − 1`
  have nc := grain_sub (grain_sub mc kc) (Grain.wc 1)
  have hnS : Small (fun e : During m => S e.i) fun e => m e.i - (m e.i - 1 - e.j) - 1 :=
    hmS'.mono fun _ => by omega
  have inS : (c.scan fun e => m e.i - (m e.i - 1 - e.j) - 1).Instant c During.i := Instant.scan c _
  have jj := chopG nc
  have sT := Dry.transfer (Dry.fst fw) inS
  have sY := Dry.transfer tok inS
  have kk := Grain.transfer kc inS
  have summand := Dry.mul (lookD sT (jj.add (Grain.wc 1)))
    (lookD sY ((kk.add (Grain.wc 1)).add jj))
  have hsum := csumG nc hnS (fun e j =>
    (fwd (m e.i) (A e.i) (v e.i) (m e.i - 1 - e.j)).1.look (j + 1) 0 *
      (F e.i e.j).look (m e.i - 1 - e.j + 1 + j) 0) summand
  have hpiv : ∀ e : During m, (fwd (m e.i) (A e.i) (v e.i) (m e.i - 1 - e.j)).1.look 0 0 ≠ 0 :=
    fun e => by
      have := e.hj
      rw [fwd_piv _ _ _ (by omega)]
      exact hp e.i _ (by omega)
  have yv : c.Dry (fun e => S e.i) sc fun e => ystep (m e.i) (A e.i) (v e.i) e.j (F e.i e.j) :=
    Dry.mul (PolyCan.sub (lookD (Dry.snd fw) (Grain.wc 0)) hsum)
      (PolyCan.inv (lookD (Dry.fst fw) (Grain.wc 0)) hpiv)
  -- the new tape
  have inT : (c.scan fun e => m e.i).Instant c During.i := Instant.scan c _
  have ii := chopG mc
  have tst := Multiscale.PlanStageSpectra.eqG ii.dry (Grain.transfer kc inT).dry
  have newT := arrayG mc hmS' (fun e i => if (if i = m e.i - 1 - e.j then 1 else 0) = 0 then
      (F e.i e.j).look i 0 else ystep (m e.i) (A e.i) (v e.i) e.j (F e.i e.j))
    (Dry.branch tst.dry (lookD (Dry.transfer tok inT) ii) (Dry.transfer yv inT))
  have hloop := cycleG hm hmS F
    (Dry.congr (arrayG hm hmS (fun _ _ => (0 : ℂ)) (Dry.congr (PolyCan.zero (cl := .scalar))
      fun _ => rfl)) fun i => by
        show vec (m i) (fun _ => 0) = bsub (m i) (A i) (v i) 0
        unfold bsub
        exact vec_ext _ _ _ fun j hj => (if_neg (by omega)).symm)
    (Dry.congr newT fun e => (bsub_succ _ _ _ e.hj).symm)
  exact Dry.congr hloop fun i => bsub_m _ _ _

/-- **The Gram table** `sq a (gram b M)` from the system tape `rect a b M`. -/
theorem gramG {na nb : ι → ℕ} (ha : b.Grain S na) (haS : Small S na) (hb : b.Grain S nb)
    (hbS : Small S nb) (M : ι → ℕ → ℕ → ℂ) (hM : b.Dry S (a sc) fun i => rect (na i) (nb i) (M i)) :
    b.Dry S (a sc) fun i => sq (na i) (gram (nb i) (M i)) := by
  have hn2 := ha.mul ha
  have hn2S := haS.mul haS
  have ins := Instant.scan b fun i => na i * na i
  have e := chopG hn2
  have aa := grain_lift (n := fun i => na i * na i) ha
  have bb := grain_lift (n := fun i => na i * na i) hb
  have r := e.div aa
  have s := e.residue aa
  have hbS' : Small (fun d : During fun i => na i * na i => S d.i) fun d => nb d.i :=
    hbS.reindex During.i
  have ins2 := Instant.scan (b.scan fun i => na i * na i) fun d => nb d.i
  have c := chopG bb
  have mT := Dry.transfer (Dry.transfer hM ins) ins2
  have rr := Grain.transfer r ins2
  have ss := Grain.transfer s ins2
  have b2 := Grain.transfer bb ins2
  have summand := Dry.mul (lookD mT ((rr.mul b2).add c)) (lookD mT ((ss.mul b2).add c))
  have hsum := csumG bb hbS' (fun d c =>
    (rect (na d.i) (nb d.i) (M d.i)).look (d.j / na d.i * nb d.i + c) 0 *
      (rect (na d.i) (nb d.i) (M d.i)).look (d.j % na d.i * nb d.i + c) 0) summand
  refine Dry.congr (arrayG (t := sc) hn2 hn2S (fun i x => ∑ j ∈ range (nb i),
    (rect (na i) (nb i) (M i)).look (x / na i * nb i + j) 0 *
      (rect (na i) (nb i) (M i)).look (x % na i * nb i + j) 0) hsum) fun i => ?_
  unfold sq gram
  refine Multiscale.PlanCanList.tab_congr fun x hx => ?_
  have hpos : 0 < na i := by
    rcases Nat.eq_zero_or_pos (na i) with h | h
    · rw [h] at hx; simp at hx
    · exact h
  have hr : x / na i < na i := by rw [Nat.div_lt_iff_lt_mul hpos]; exact hx
  have hs : x % na i < na i := Nat.mod_lt _ hpos
  refine sum_congr rfl fun j hj => ?_
  rw [rect_look _ _ _ hr (mem_range.1 hj), rect_look _ _ _ hs (mem_range.1 hj)]

end Gen

end

end Cube.WeightElim
