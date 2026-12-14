import Submission.Cube.PlannerSpec
import Submission.Cube.PlannerGrain
set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Cube planner, stage P0: the parameter tuple

`PlanStageParams.stage_params : b0.Dry id Out params`, the field `params` of
`Cube.PlannerSpec.Stages`.

Port of `Multiscale.PlanCanParams.dry` (credit to its authors; the generic combinators
`logG`, `sqrtG`, `sumG`, `Budget`, `prefix_eq`, `lin_of_eventually` are imported from there
unchanged). Cube changes:
* `z = ⌊u/2⌋ - 16⌊√u⌋` (`sqrtG`, as in `PlanEvents.policy_m_grain`);
* the policy is the exact-mass planner at the configured setup (`Cube.Policy`): the feasibility
  word and the words `L`, `d`, `bits` come from `Cube.PlannerGrain` (bounded searches for `j`
  and `d`); the
  ceiling logarithm `⌈log₂ 2m⌉` of the budget test is `z + 2` (`Policy.clog_two_m`);
* the block tapes `blockSize L d`, `prefixSize L d` are computed from the words `L`, `d`
  (`blockSizeW`, `prefixW`; all blocks have size `n₀`);
* `R = slots = 2^m` and `reserve = m` (no binomial, no ceiling logarithm);
* the linear budget bounds `beta_lin` (from `Policy.beta_le_two_L`), `labelBits_lin` from
  `Cube.WidthPlan.eventually_f_pos`. -/

namespace Cube.PlanStageParams
variable [Cube.Policy.Cfg]
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Filter Bench
open Multiscale.PlanCanList (count_grain findD_grain)
open Multiscale.PlanCanParams (grain_sub grain_min grain_lift logG sqrtG sumG pow_lin Budget
  find?_getD_eq lin_of_eventually Out env)
open Cube.Policy (beta L d)
open Cube.PlannerSpec (params blkN rN)
noncomputable section

/-! ## The block words -/

section Blocks
universe U
variable {ι : Type U} {b : Bench false ι} {S : ι → ℕ} {Lw dw j : ι → ℕ}

/-- `blockSize L d j` from the words `L`, `d`, `j`. -/
theorem blockSizeW (hL : b.Grain S Lw) (hd : b.Grain S dw) (hj : b.Grain S j) :
    b.Grain S fun i => Multiscale.Policy.blockSize (Lw i) (dw i) (j i) :=
  (hL.div hd).add (hj.cmp (hL.residue hd))

/-- `prefixSize L d j` from the words `L`, `d`, `j` (closed form `prefix_eq`). -/
theorem prefixW (hL : b.Grain S Lw) (hd : b.Grain S dw) (hj : b.Grain S j) :
    b.Grain S fun i => Multiscale.Policy.prefixSize (Lw i) (dw i) (j i) := by
  have j1 := hj.add (Grain.wc 1)
  exact ((j1.mul (hL.div hd)).add (grain_min j1 (hL.residue hd))).congr fun i =>
    (Multiscale.PlanCanParams.prefix_eq _ _ _).symm

end Blocks

/-- The feasibility test of the policy with `⌈log₂ 2m⌉ = z + 2`. -/
theorem feasible_iff (k β : ℕ) : Cube.Policy.Feasible k β ↔
    (1 ≤ Selector.Planner.L Cube.Policy.S₀.P β ∧
      (∀ j < Selector.Planner.d Cube.Policy.S₀.P β,
        1 ≤ Selector.Planner.bits Cube.Policy.S₀.P β j) ∧
      Cube.Policy.S₀.δd * (2 * Selector.Planner.L Cube.Policy.S₀.P β + (Cube.Policy.z k + 2)) +
          8 * Cube.Policy.S₀.δn * β * Selector.Planner.L Cube.Policy.S₀.P β ≤
        Cube.Policy.S₀.δd * Selector.Planner.logW Cube.Policy.S₀.P β) := by
  have hc : Nat.clog 2 (2 * Cube.SelectorPolicy.m k) = Cube.Policy.z k + 2 :=
    Cube.Policy.clog_two_m k
  unfold Cube.Policy.Feasible Cube.SelectorPolicy.Feasible Selector.Planner.BudgetOK
  rw [hc]

/-! ## Linear bounds -/

open Cube.WidthPlan in
theorem fold_bounds (k : ℕ) (hf : 0 < f k) :
    reserve k + labelBits k < k ∧ 2 * (m k + a k) ≤ k := by
  have h1 := f_pos_imp k hf
  have h2 : 2 * (m k + a k) ≤ k - (reserve k + labelBits k) := by
    unfold f at hf
    exact (Nat.div_pos_iff.1 hf).2
  exact ⟨h1, by omega⟩

open Cube.WidthPlan in
theorem L_le_a (k : ℕ) : L k ≤ Cube.WidthPlan.a k + 1 := by
  unfold Cube.WidthPlan.a Multiscale.Shape.auxDim; rw [shape_L]; omega

theorem beta_lin : ∃ C, ∀ k, beta k < C * (k + 1) := by
  obtain ⟨C, hC⟩ := lin_of_eventually (fun k => beta k + 1) 7 (by
    filter_upwards [Cube.WidthPlan.eventually_f_pos, Cube.Policy.beta_le_two_L] with k hf h3
    have h1 := (fold_bounds k hf).2
    have h2 := L_le_a k
    omega)
  exact ⟨C, fun k => by have := hC k; omega⟩

theorem labelBits_lin : ∃ C, ∀ k, Cube.WidthPlan.labelBits k ≤ C * (k + 1) :=
  lin_of_eventually Cube.WidthPlan.labelBits 1 (by
    filter_upwards [Cube.WidthPlan.eventually_f_pos] with k hf
    have := (fold_bounds k hf).1
    omega)

/-! ## Read-back of the block search -/

theorem blkN_eq (k : ℕ) (p : Fin (L k)) : blkN k p = Cube.WidthPlan.blk k p :=
  find?_getD_eq (Cube.WidthPlan.exists_block k p) (d k) (Cube.WidthPlan.blk_lt k p)

theorem blkN_lt (k p : ℕ) (hp : p < L k) : blkN k p < d k := by
  rw [blkN_eq k ⟨p, hp⟩]; exact Cube.WidthPlan.blk_lt k _

theorem rN_eq (k : ℕ) (p : Fin (L k)) : rN k p = (Cube.WidthPlan.shape k).r p := by
  unfold rN; rw [blkN_eq]; rfl

theorem labelBits_eq (k : ℕ) : Cube.WidthPlan.labelBits k = ∑ p ∈ range (L k), rN k p := by
  unfold Cube.WidthPlan.labelBits Multiscale.Shape.labelBits
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun p _ => (rN_eq k p).symm

theorem a_eq (k : ℕ) :
    Cube.WidthPlan.a k = ∑ p ∈ range (L k), (2 ^ rN k p - 1) + (L k - 1) := by
  unfold Cube.WidthPlan.a Multiscale.Shape.auxDim Multiscale.Shape.outTotal
  rw [← Fin.sum_univ_eq_sum_range (fun p => 2 ^ rN k p - 1)]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [rN_eq k p]

theorem rN_le (k p : ℕ) : rN k p ≤ 2 * beta k := Cube.Policy.bits_le _ _

/-! ## The stage -/

theorem u_le (k : ℕ) : Cube.Policy.u k ≤ k := PlanEvents.policy_u_le k

/-- **P0.** The cube parameter tuple from the width `k`, work polynomial in `k`. -/
theorem stage_params : env.Dry id Out params := by
  have hw : Small env.size id := (Small.self _).mono fun i => Nat.lt_two_pow_self.le
  have hk : env.Grain id id := ⟨PolyCan.id, hw⟩
  -- the query count
  have hu : env.Grain id Cube.Policy.u := PlanEvents.policy_u_grain
  have huS : Small id Cube.Policy.u := (Small.self id).mono u_le
  have hs := sqrtG hu huS
  have hz : env.Grain id Cube.Policy.z :=
    (grain_sub (hu.div (Grain.wc 2)) ((Grain.wc Cube.Policy.D0).mul hs)).congr fun _ => rfl
  have hzS : Small id Cube.Policy.z := huS.mono PlanEvents.policy_z_le
  have hm : env.Grain id Cube.WidthPlan.m := PlanEvents.policy_m_grain
  have hmle : ∀ k, Cube.WidthPlan.m k ≤ k + 2 := PlanEvents.policy_m_le
  have hmS : Small id Cube.WidthPlan.m := ((Small.self id).add (Small.const _ 2)).mono hmle
  have hmP : Small env.size fun k => 2 ^ Cube.WidthPlan.m k :=
    (pow_lin 3).mono fun k => Nat.pow_le_pow_right (by norm_num) (by have := hmle k; omega)
  have ht : env.Grain id Cube.WidthPlan.t := (hm.add (Grain.wc 1)).div (Grain.wc 2)
  have hR : env.Grain id Cube.WidthPlan.R := Grain.twoPow hm hmS hmP
  have hres : env.Grain id Cube.WidthPlan.reserve := hm
  have hslots : env.Grain id Cube.WidthPlan.slots := hR
  -- the budget search
  obtain ⟨C0, hC0⟩ := beta_lin
  have hk1 := hk.add (Grain.wc 1)
  have hnb : env.Grain id fun k => C0 * (k + 1) := (Grain.wc C0).mul hk1
  have hnbS : Small id fun k => C0 * (k + 1) := (Small.const id C0).mul ((Small.self id).add (Small.const _ 1))
  have hnbP := pow_lin C0
  have hBs : Budget (env.scan fun k => C0 * (k + 1)) (fun e => id e.i) During.j :=
    ⟨chopG hnb, (hnbS.reindex During.i).mono fun e => e.hj.le,
      (hnbP.reindex During.i).mono fun e => Nat.pow_le_pow_right (by norm_num) e.hj.le⟩
  obtain ⟨pv, hpv, hiff⟩ := Cube.PlannerGrain.feasG Cube.Policy.S₀ hBs
    (grain_lift (n := fun k => C0 * (k + 1)) (hz.add (Grain.wc 2)))
  have hbeta : env.Grain id beta :=
    (findD_grain hnb hnbS (fun k j => decide (Cube.Policy.Feasible k j)) pv hpv.dry
      (fun e => by rw [decide_eq_true_iff, feasible_iff]; exact hiff e)).congr fun k =>
      (find?_getD_eq (Cube.Policy.feasible_exists k) _ (hC0 k)).trans (Cube.Policy.beta_eq_find k).symm
  have hB : Budget env id beta :=
    ⟨hbeta, hnbS.mono fun k => (hC0 k).le,
      hnbP.mono fun k => Nat.pow_le_pow_right (by norm_num) (hC0 k).le⟩
  have hL : env.Grain id L := (Cube.PlannerGrain.LG Cube.Policy.S₀ hB).congr fun _ => rfl
  have hLS : Small id L := Cube.PlannerGrain.L_small Cube.Policy.S₀ hB
  have hd : env.Grain id d := (Cube.PlannerGrain.dG Cube.Policy.S₀ hB).congr fun _ => rfl
  have hdS : Small id d := Cube.PlannerGrain.d_small Cube.Policy.S₀
  -- tapes over blocks
  have hBd := hB.lift d
  have jd := chopG hd
  have hLd : (env.scan d).Grain (fun e => id e.i) fun e => L e.i := grain_lift hL
  have hdd : (env.scan d).Grain (fun e => id e.i) fun e => d e.i := grain_lift hd
  have T1 := arrayG (t := w) hd hdS (fun k i => Multiscale.Policy.blockSize (L k) (d k) i)
    (blockSizeW hLd hdd jd).dry
  have T2 := arrayG (t := w) hd hdS (fun k i => Multiscale.Policy.prefixSize (L k) (d k) i)
    (prefixW hLd hdd jd).dry
  have T3 := arrayG (t := w) hd hdS (fun k i => Cube.Policy.bits k i)
    ((Cube.PlannerGrain.bitsG Cube.Policy.S₀ hBd jd fun e => e.hj).congr fun _ => rfl).dry
  -- tapes over positions
  have hBL := hB.lift L
  have jL := chopG hL
  have hdL : (env.scan L).Grain (fun e => id e.i) fun e => d e.i := grain_lift hd
  have hLL : (env.scan L).Grain (fun e => id e.i) fun e => L e.i := grain_lift hL
  have hdLS : Small (fun e : During L => id e.i) fun e => d e.i := hdS.reindex During.i
  have pv' := (grain_lift (n := fun e : During L => d e.i) jL).cmp
    (prefixW (grain_lift (n := fun e : During L => d e.i) hLL)
      (grain_lift (n := fun e : During L => d e.i) hdL) (chopG hdL))
  have hblk : (env.scan L).Grain (fun e => id e.i) fun e => blkN e.i e.j :=
    findD_grain hdL hdLS (fun e i => decide (e.j < Multiscale.Policy.prefixSize (L e.i) (d e.i) i)) _
      pv'.dry (fun f => by simp only [Cube.Policy.L, Cube.Policy.d]; split_ifs with h <;> simp [h])
  have T4 := arrayG (t := w) hL hLS blkN hblk.dry
  have hr : (env.scan L).Grain (fun e => id e.i) fun e => rN e.i e.j :=
    (Cube.PlannerGrain.bitsG Cube.Policy.S₀ hBL hblk fun e => blkN_lt e.i e.j e.hj).congr
      fun _ => rfl
  have T5 := arrayG (t := w) hL hLS rN hr.dry
  -- label width and auxiliary dimension
  have hlb : env.Grain id Cube.WidthPlan.labelBits :=
    (sumG hL hLS rN hr.dry ((hB.grain.small.mul ((Small.const _ 2).mul hB.grain.small)).mono
      fun k => by
        refine (sum_le_sum fun p _ => rN_le k p).trans ?_
        rw [sum_const, card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Cube.Policy.L_le_beta k))).congr fun k => (labelBits_eq k).symm
  have hrS : Small (fun e : During L => id e.i) fun e => rN e.i e.j :=
    ((Small.const _ 2).mul (hB.small.reindex During.i)).mono fun e => rN_le _ _
  have h2r := Grain.twoPow hr hrS ((hBL.powc 2).mono fun e =>
    Nat.pow_le_pow_right (by norm_num) (rN_le _ _))
  have ha : env.Grain id Cube.WidthPlan.a :=
    ((sumG hL hLS (fun k p => 2 ^ rN k p - 1) (grain_sub h2r (Grain.wc 1)).dry
      ((hB.grain.small.mul (hB.powc 2)).mono fun k => by
        refine (sum_le_sum fun p _ => (Nat.sub_le _ _).trans
          (Nat.pow_le_pow_right (by norm_num) (rN_le k p))).trans ?_
        rw [sum_const, card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Cube.Policy.L_le_beta k))).add (grain_sub hL (Grain.wc 1))).congr
      fun k => (a_eq k).symm
  obtain ⟨C1, hC1⟩ := labelBits_lin
  have hW : env.Grain id Cube.WidthPlan.W := Grain.twoPow hlb
    (((Small.const id C1).mul ((Small.self id).add (Small.const _ 1))).mono hC1)
    ((pow_lin C1).mono fun k => Nat.pow_le_pow_right (by norm_num) (hC1 k))
  -- the fold
  have hma := hm.add ha
  have hf : env.Grain id Cube.WidthPlan.f := (grain_sub hk (hres.add hlb)).div ((Grain.wc 2).mul hma)
  have hlow : env.Grain id Cube.WidthPlan.low := ((Grain.wc 2).mul hma).mul hf
  have htail : env.Grain id Cube.WidthPlan.tail := grain_sub hk hlow
  have hgS : Small id fun k => Cube.WidthPlan.tail k -
      (Cube.WidthPlan.reserve k + Cube.WidthPlan.labelBits k) :=
    (Small.self id).mono fun k => (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hgroups : env.Grain id Cube.WidthPlan.groups :=
    Grain.twoPow (grain_sub htail (hres.add hlb)) hgS
      ((Small.self _).mono fun k => Nat.pow_le_pow_right (by norm_num)
        ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
  have he : env.Grain id Cube.WidthPlan.e := hma.mul hf
  exact (hbeta.dry.pair (hL.dry.pair hd.dry)).pair ((T1.pair (T2.pair (T3.pair (T4.pair T5)))).pair
    (hu.dry.pair (hz.dry.pair (hm.dry.pair (ht.dry.pair (hlb.dry.pair (ha.dry.pair (hW.dry.pair
      (hR.dry.pair (hres.dry.pair (hslots.dry.pair (hf.dry.pair (hlow.dry.pair (htail.dry.pair
        (hgroups.dry.pair he.dry)))))))))))))))

end
end Cube.PlanStageParams
