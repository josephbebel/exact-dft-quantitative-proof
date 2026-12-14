import Submission.Cube.WeightStageRAM
import Submission.Cube.PlanStageChargedMath
set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # The cube's weight stage: the table of `xsel` on the machine

Phase B, step B6b-3 (`notes/dft-phaseB-design.md`, "Status B6b", plan items 1–4), the cube
instance of `Cube.WeightStage.solvedG`. On every bench `q` above `b1` (`q.Instant b1 f`, measure
`small ∘ f`):

* the parameters `n₀ = L/d`, `d`, `β` are words of the parameter tuple; the selector weights
  `rw k i = bits k (d−1−i)` are read from the position tape at `(d−1−i)·n₀` (`rw_eq_rL`);
* `bandT`: the integer band word `bandN (rw k) n₀ δn δd (Lβ)` over the box positions;
  `xT`: the word `2·[2ω < Ω] + [2ω = Ω]` of the base weight `x0k` (`x0k_dig`);
* **`xselG`**: the table `c ↦ xsel k₀ k (dig c)` over the box positions. The machine branches on
  the word `k < k₀`: from `k₀` on it runs the solve (`solvedG`; every pivot is nonzero by
  `PivotAt k₀`), below `k₀` it writes the base weight. The `inv`s of the solve are evaluated
  only on the branch `k₀ ≤ k` (the restricted bench of `PolyCan.testz`).
* `PivotAt`, `pivot_eventually`, `exists_good` moved to `Cube/SelectorCore.lean` (B7); the
  machine runs at the shape's threshold `SelectorCore.k₀` (`k₀_pivot`).
* the read-back index `selIdx k u = Σ_{p<L} bit_p(u)·(n₀+1)^(p/n₀)` is the box position of
  `typeOf (eqv k) (setL u)` (`selIdx_eq`); `wlSel` reads the table there (`wlSel_eq`,
  `wlSelG`). B7: these tables are the charged (`PlanStageCharged.wlG`) and spectra
(`PlanStageSpectra.CT_dry`) weight tables of the concrete shape. -/

namespace Cube.WeightSel
variable [Cube.Policy.Cfg]
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench Filter
open Selector Selector.Solve Selector.BoxIndex Cube.WeightTables Cube.WeightStage
open Multiscale Multiscale.SelectorSplit Multiscale.SelectorBand
open Cube.SelectorCore
open Cube.WidthPlan (shape)
open Cube.PlannerSpec (b1 small)
open Cube.PlanStageCodes (U Uq UqS scanI prmM LN dN rG rL)
open Multiscale.PlanCanParams (grain_sub grain_lift)
open Cube.PlanStageCharged (setL)

noncomputable section

/-! ## Pure facts on the cube parameters -/

theorem n0_eq_div (k : ℕ) : Policy.n0 k = Policy.L k / Policy.d k := by
  rw [Policy.L_eq, Nat.mul_div_cancel_left _ (Policy.d_pos k)]

theorem pos_lt_L (k : ℕ) (i : ℕ) (hi : i < Policy.d k) :
    (Policy.d k - 1 - i) * Policy.n0 k < Policy.L k := by
  rw [Policy.L_eq]
  have h1 := Policy.n0_pos k
  have : (Policy.d k - 1 - i + 1) * Policy.n0 k ≤ Policy.d k * Policy.n0 k := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul, one_mul] at this
  omega

/-- **The selector weights are position weights** read at the first position of each block. -/
theorem rw_eq_rL (k : ℕ) (i : Fin (Policy.d k)) :
    rw k i = rL k ((Policy.d k - 1 - i.val) * Policy.n0 k) := by
  have hi : i.val < Policy.d k := i.2
  have hp := pos_lt_L k i.val hi
  have e1 : rL k ((Policy.d k - 1 - i.val) * Policy.n0 k) =
      (shape k).r ⟨(Policy.d k - 1 - i.val) * Policy.n0 k, hp⟩ := by
    unfold rL; rw [if_pos hp]; exact Cube.PlanStageParams.rN_eq k ⟨_, hp⟩
  rw [e1]
  change rw k i = Policy.bits k (WidthPlan.blk k ⟨_, hp⟩)
  rw [WidthPlan.r_eq_rw]
  congr 1
  apply Fin.ext
  rw [SelectorCore.eqv_apply]
  simp only [Fin.val_rev, Fin.coe_divNat]
  have h1 := Policy.n0_pos k
  change i.val = Policy.d k - ((Policy.d k - 1 - i.val) * Policy.n0 k / Policy.n0 k + 1)
  rw [Nat.mul_div_cancel _ (by omega)]
  omega

/-- The weight `ω` of the type at box position `c`, as a word. -/
def omW (k c : ℕ) : ℕ :=
  ∑ i ∈ range (Policy.d k), rL k ((Policy.d k - 1 - i) * Policy.n0 k) * digit (Policy.n0 k) (Policy.d k) c i

/-- The total weight `Ω = ω(n₀, …, n₀)`, as a word. -/
def omT (k : ℕ) : ℕ := ∑ i ∈ range (Policy.d k), rL k ((Policy.d k - 1 - i) * Policy.n0 k) * Policy.n0 k

theorem typeWeight_dig (k c : ℕ) : typeWeight (rw k) (dig (Policy.n0 k) (Policy.d k) c) = omW k c := by
  unfold typeWeight omW dig
  rw [← Fin.sum_univ_eq_sum_range (fun i => rL k ((Policy.d k - 1 - i) * Policy.n0 k) *
    digit (Policy.n0 k) (Policy.d k) c i) (Policy.d k)]
  exact sum_congr rfl fun i _ => by rw [rw_eq_rL]; try rfl

theorem typeWeight_n (k : ℕ) : typeWeight (rw k) (fun _ : Fin (Policy.d k) => Policy.n0 k) = omT k := by
  unfold typeWeight omT
  rw [← Fin.sum_univ_eq_sum_range (fun i => rL k ((Policy.d k - 1 - i) * Policy.n0 k) * Policy.n0 k)
    (Policy.d k)]
  exact sum_congr rfl fun i _ => by rw [rw_eq_rL]; try rfl

/-- The band test of the cube on selector types. -/
def bandB (k : ℕ) (u : Fin (Policy.d k) → ℕ) : Bool :=
  decide (bandN (rw k) (Policy.n0 k) Policy.S₀.δn Policy.S₀.δd (Policy.L k * Policy.beta k) u)

/-- The band word at box position `c`. -/
def bandW (k c : ℕ) : ℕ :=
  (if Policy.S₀.δd * (2 * omW k c) < Policy.S₀.δd * omT k +
      8 * Policy.S₀.δn * (Policy.L k * Policy.beta k) + 1 then 1 else 0) *
    (if Policy.S₀.δd * omT k < Policy.S₀.δd * (2 * omW k c) +
      8 * Policy.S₀.δn * (Policy.L k * Policy.beta k) + 1 then 1 else 0)

theorem bandW_eq (k c : ℕ) : bandW k c = if bandB k (dig (Policy.n0 k) (Policy.d k) c) then 1 else 0 := by
  unfold bandW bandB bandN
  simp only [typeWeight_dig, typeWeight_n]
  by_cases h1 : Policy.S₀.δd * (2 * omW k c) < Policy.S₀.δd * omT k +
      8 * Policy.S₀.δn * (Policy.L k * Policy.beta k) + 1 <;>
    by_cases h2 : Policy.S₀.δd * omT k < Policy.S₀.δd * (2 * omW k c) +
      8 * Policy.S₀.δn * (Policy.L k * Policy.beta k) + 1 <;>
    simp only [h1, h2, if_true, if_false] <;> simp <;> omega

/-- The base-weight word `2·[2ω < Ω] + [2ω = Ω]` at box position `c`. -/
def xW (k c : ℕ) : ℕ :=
  (if 2 * omW k c < omT k then 2 else 0) + (if 2 * omW k c = omT k then 1 else 0)

theorem x0k_dig (k c : ℕ) : x0k k (dig (Policy.n0 k) (Policy.d k) c) = (xW k c : ℚ) / 2 := by
  unfold x0k x0 xW
  rw [typeWeight_dig, typeWeight_n]

theorem xW_le (k c : ℕ) : xW k c ≤ 2 := by
  unfold xW; split_ifs <;> omega

/-- The band is symmetric under complements (on the box). -/
theorem bandB_compl (k : ℕ) (u : Fin (Policy.d k) → ℕ) (hu : ∀ i, u i ≤ Policy.n0 k) :
    bandB k (compl (Policy.n0 k) u) = bandB k u := by
  unfold bandB
  have hc : ∀ i, compl (Policy.n0 k) u i ≤ Policy.n0 k := fun i => Nat.sub_le _ _
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← mem_band_iff k _ hc,
    ← mem_band_iff k u hu]
  constructor
  · intro h
    have := weightedBand_symm _ h
    rwa [SelectorCore.compl_compl k u (mem_box.2 hu)] at this
  · exact weightedBand_symm u

/-- The computed weight is the solved weight on the box filtered by the band test. -/
theorem xcut_eq_solved (k : ℕ) :
    xcut k = solvedWeight (Policy.n0 k) (massOrd (Policy.n0 k)) (cutRows Policy.S₀.P.θn Policy.S₀.P.θd (Policy.n0 k))
      ((boxList (Policy.d k) (Policy.n0 k)).filter (bandB k)) (x0k k) := by
  unfold xcut cutWeight
  rw [← n0_eq, bandCols_cube]
  rfl

theorem cutGram_eq (k : ℕ) :
    cutGram Policy.S₀.P.θn Policy.S₀.P.θd (jk k) (wv k) (bandR k) =
      gram ((boxList (Policy.d k) (Policy.n0 k)).filter (bandB k)).length
        (sysM (Policy.n0 k) (massOrd (Policy.n0 k)) (cutRows Policy.S₀.P.θn Policy.S₀.P.θd (Policy.n0 k))
          ((boxList (Policy.d k) (Policy.n0 k)).filter (bandB k))) := by
  unfold cutGram
  rw [← n0_eq, bandCols_cube]
  rfl


/-! ## Sizes -/

theorem N_le_U (k : ℕ) : (Policy.n0 k + 1) ^ Policy.d k ≤ U k := by
  have h1 : Policy.n0 k + 1 ≤ 2 ^ Policy.n0 k := Nat.lt_two_pow_self
  calc (Policy.n0 k + 1) ^ Policy.d k ≤ (2 ^ Policy.n0 k) ^ Policy.d k := Nat.pow_le_pow_left h1 _
    _ = 2 ^ Policy.L k := by rw [← pow_mul, Policy.L_eq, mul_comm]
    _ ≤ U k := Cube.PlanStageCodes.two_pow_le_U_of_le_L k _ le_rfl

theorem four_L_le_U (k : ℕ) : 4 ^ Policy.L k ≤ U k := by
  have h := Cube.PlanStageCodes.two_pow_L_le_W k
  calc 4 ^ Policy.L k = 2 ^ Policy.L k * 2 ^ Policy.L k := by rw [← mul_pow]; norm_num
    _ ≤ WidthPlan.W k * WidthPlan.W k := Nat.mul_le_mul h h
    _ = WidthPlan.W k ^ 2 := (sq _).symm
    _ ≤ U k := Cube.PlanStageCodes.W2_le_U k

theorem n0_le_L (k : ℕ) : Policy.n0 k ≤ Policy.L k := by
  rw [Policy.L_eq]; exact Nat.le_mul_of_pos_left _ (Policy.d_pos k)

theorem four_le_U (k : ℕ) : 4 ^ Policy.n0 k ≤ U k :=
  (Nat.pow_le_pow_right (by norm_num) (n0_le_L k)).trans (four_L_le_U k)

theorem three_le_U (k : ℕ) : 3 ^ (Policy.d k * Policy.n0 k) ≤ U k := by
  rw [show Policy.d k = Policy.d k from rfl, ← Policy.L_eq]
  exact (Nat.pow_le_pow_left (by norm_num) _).trans (four_L_le_U k)

theorem omW_le (k c : ℕ) : omW k c ≤ U k ^ 3 := by
  unfold omW
  have hn := n0_le_L k
  calc ∑ i ∈ range (Policy.d k), rL k ((Policy.d k - 1 - i) * Policy.n0 k) *
        digit (Policy.n0 k) (Policy.d k) c i
      ≤ ∑ _i ∈ range (Policy.d k), WidthPlan.labelBits k * Policy.n0 k :=
        sum_le_sum fun i _ => Nat.mul_le_mul (Cube.PlanStageCodes.rL_le _ _) (digit_le _ _ _ _)
    _ = Policy.d k * (WidthPlan.labelBits k * Policy.n0 k) := by simp
    _ ≤ U k * (U k * U k) := Nat.mul_le_mul (Cube.PlanStageCodes.d_le_U k)
        (Nat.mul_le_mul (Cube.PlanStageCodes.lb_le_U k) (hn.trans (Cube.PlanStageCodes.L_le_U k)))
    _ = U k ^ 3 := by ring

theorem omT_le (k : ℕ) : omT k ≤ U k ^ 3 := by
  unfold omT
  have hn := n0_le_L k
  calc ∑ i ∈ range (Policy.d k), rL k ((Policy.d k - 1 - i) * Policy.n0 k) * Policy.n0 k
      ≤ ∑ _i ∈ range (Policy.d k), WidthPlan.labelBits k * Policy.n0 k :=
        sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Cube.PlanStageCodes.rL_le _ _)
    _ = Policy.d k * (WidthPlan.labelBits k * Policy.n0 k) := by simp
    _ ≤ U k * (U k * U k) := Nat.mul_le_mul (Cube.PlanStageCodes.d_le_U k)
        (Nat.mul_le_mul (Cube.PlanStageCodes.lb_le_U k) (hn.trans (Cube.PlanStageCodes.L_le_U k)))
    _ = U k ^ 3 := by ring

/-- A branch on a word whose two sides are derived on the restricted benches
(`PolyCan.testz`): a side may use facts (such as nonzero pivots) that hold only there. -/
theorem branchR {κ : Type} {q : Bench false κ} {Q : κ → ℕ} {t : Ty} {c : κ → ℕ}
    {x y : κ → Ty.T t} (h : q.Dry Q w c)
    (g : (q.along (Subtype.val : {e // c e = 0} → κ)).Dry (fun e => Q e.val) t fun e => x e.val)
    (j : (q.along (Subtype.val : {e // c e ≠ 0} → κ)).Dry (fun e => Q e.val) t fun e => y e.val) :
    q.Dry Q t fun e => if c e = 0 then x e else y e :=
  PolyCan.testz h (Dry.congr g fun e => (if_pos e.2).symm) (Dry.congr j fun e => (if_neg e.2).symm)

theorem beta_small : Small (fun k : ℕ => 2 ^ k) Policy.beta ∧ Small small Policy.beta := by
  obtain ⟨C, hC⟩ := Cube.PlanStageParams.beta_lin
  refine ⟨(Multiscale.PlanCanParams.pow_lin C).mono fun k => (hC k).le.trans
    (Nat.lt_two_pow_self).le, ((Small.const small C).mul ((Small.self small).add
      (Small.const small 1))).mono fun k => (hC k).le.trans (Nat.mul_le_mul_left _
        (by have := Cube.PlannerSpec.le_small k; omega))⟩

/-! ## Read-back on masks -/

theorem typeIdx_eq (n : ℕ) : ∀ {d : ℕ} (u : Fin d → ℕ),
    typeIdx n u = ∑ i : Fin d, u i * (n + 1) ^ (d - 1 - i.val)
  | 0, u => by simp [typeIdx]
  | d + 1, u => by
    rw [typeIdx, typeIdx_eq n (Fin.tail u), Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp) (sum_congr rfl fun i _ => ?_)
    simp only [Fin.tail, Fin.val_succ]
    congr 2
    omega

theorem dig_typeIdx (n d : ℕ) (u : Fin d → ℕ) (hu : ∀ i, u i ≤ n) : dig n d (typeIdx n u) = u := by
  have h1 := getD_typeIdx n u hu
  rw [getD_boxList n d _ (typeIdx_lt n u hu)] at h1
  exact h1

/-- The box position of the type of the mask `u` (bit `p` = position `p`): position `p` lies
in block `p / n₀`, whose digit has weight `(n₀+1)^(p/n₀)` (the blocks are reversed by `eqv`). -/
def selIdx (k u : ℕ) : ℕ :=
  ∑ p ∈ range (Policy.L k), Cube.PlanStageCodes.bitN u p * (Policy.n0 k + 1) ^ (p / Policy.n0 k)

theorem eqv_fst (k : ℕ) (p : Fin (Policy.L k)) :
    ((eqv k p).1 : ℕ) = Policy.d k - 1 - p.val / Policy.n0 k := by
  rw [SelectorCore.eqv_apply]
  simp only [Fin.val_rev, Fin.coe_divNat]
  have hp : p.val < Policy.d k * Policy.n0 k := by have := p.2; exact (Policy.L_eq k) ▸ this
  have h1 := Policy.n0_pos k
  have : p.val / Policy.n0 k < Policy.d k := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hp)
  change Policy.d k - (p.val / Policy.n0 k + 1) = _
  omega

/-- The box position of the type of a position set: position `p` adds `(n₀+1)^(p/n₀)`. -/
theorem typeIdx_typeOf (k : ℕ) (D : Finset (Fin (Policy.L k))) :
    typeIdx (Policy.n0 k) (typeOf (eqv k) D) =
      ∑ p : Fin (Policy.L k), (if p ∈ D then 1 else 0) * (Policy.n0 k + 1) ^ (p.val / Policy.n0 k) := by
  rw [typeIdx_eq]
  unfold typeOf Selector.countType split
  simp only [card_filter, sum_mul]
  rw [← Fintype.sum_prod_type', ← (eqv k).sum_comp]
  refine sum_congr rfl fun (p : Fin (Policy.L k)) _ => ?_
  simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  rw [eqv_fst k p]
  have hp : p.val < Policy.d k * Policy.n0 k := by have := p.2; exact (Policy.L_eq k) ▸ this
  have h1 := Policy.n0_pos k
  have : p.val / Policy.n0 k < Policy.d k := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hp)
  have he : Policy.d k - 1 - (Policy.d k - 1 - p.val / Policy.n0 k) = p.val / Policy.n0 k := by
    change Policy.d k - 1 - _ = _; exact Nat.sub_sub_self (by omega)
  rw [he]

theorem selIdx_eq (k u : ℕ) :
    selIdx k u = typeIdx (Policy.n0 k) (typeOf (eqv k) (setL (Policy.L k) u)) := by
  rw [typeIdx_typeOf]
  unfold selIdx
  rw [← Fin.sum_univ_eq_sum_range (fun p => Cube.PlanStageCodes.bitN u p *
    (Policy.n0 k + 1) ^ (p / Policy.n0 k)) (Policy.L k)]
  refine sum_congr rfl fun (p : Fin (Policy.L k)) _ => ?_
  congr 1
  unfold setL Cube.PlanStageCodes.bitN
  simp only [mem_filter, mem_univ, true_and, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ p.val) with h | h <;> simp [h]

/-- The box position of the type on high-bit-first words (as `wtK`: position `p` is bit
`L−1−p`). -/
def selIdxT (k x : ℕ) : ℕ :=
  ∑ p ∈ range (Policy.L k),
    Cube.PlanStageCodes.bitN x (Policy.L k - 1 - p) * (Policy.n0 k + 1) ^ (p / Policy.n0 k)

/-- The position set of a high-bit-first word. -/
def setT (k x : ℕ) : Finset (Fin (shape k).L) :=
  univ.filter fun p => Cube.PlanStageCodes.bitN x ((shape k).L - 1 - p.val) = 1

theorem selIdxT_eq (k x : ℕ) :
    selIdxT k x = typeIdx (Policy.n0 k) (typeOf (eqv k) (setT k x)) := by
  refine Eq.trans ?_ (typeIdx_typeOf k (setT k x)).symm
  unfold selIdxT
  rw [← Fin.sum_univ_eq_sum_range (fun p => Cube.PlanStageCodes.bitN x (Policy.L k - 1 - p) *
    (Policy.n0 k + 1) ^ (p / Policy.n0 k)) (Policy.L k)]
  refine sum_congr rfl fun (p : Fin (Policy.L k)) _ => ?_
  congr 1
  have hm : p ∈ setT k x ↔ Cube.PlanStageCodes.bitN x (Policy.L k - 1 - p.val) = 1 := by
    show p ∈ (univ.filter fun p : Fin (Policy.L k) =>
      Cube.PlanStageCodes.bitN x (Policy.L k - 1 - p.val) = 1) ↔ _
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have := Cube.PlanStageCodes.bitN_le x (Policy.L k - 1 - p.val)
  split_ifs with h1
  · have := hm.1 h1; omega
  · have : ¬ Cube.PlanStageCodes.bitN x (Policy.L k - 1 - p.val) = 1 := fun h => h1 (hm.2 h)
    omega

theorem setT_pack (k : ℕ) (u : AdaptiveDFT.AdaptiveLinearCover.Bits (Fin (shape k).L)) :
    setT k (AdaptiveDFT.FlatLabelConvolutionRAM.pack (shape k).L u) = PlanStageSpectra.supp u := by
  ext p
  have h := PlanStageSpectra.pack_wbit (shape k).L u p
  unfold Multiscale.ChartDigits.wbit at h
  unfold setT Cube.PlanStageCodes.bitN PlanStageSpectra.supp
  simp only [mem_filter, mem_univ, true_and]
  rw [h]
  rcases PlanStageSpectra.bit_cases (u p) with h' | h'
  · simp [h']
  · simp [h']; rfl

theorem selIdxT_pack (k : ℕ) (u : AdaptiveDFT.AdaptiveLinearCover.Bits (Fin (shape k).L)) :
    selIdxT k (AdaptiveDFT.FlatLabelConvolutionRAM.pack (shape k).L u) =
      typeIdx (Policy.n0 k) (typeOf (eqv k) (PlanStageSpectra.supp u)) := by
  rw [selIdxT_eq]
  exact congrArg (fun D : Finset (Fin (shape k).L) => typeIdx (Policy.n0 k) (typeOf (eqv k) D))
    (setT_pack k u)

theorem selIdx_lt (k u : ℕ) : selIdx k u < (Policy.n0 k + 1) ^ Policy.d k := by
  rw [selIdx_eq]; exact typeIdx_lt _ _ (typeOf_le _ _)

/-- The selector weight on low-bit-first masks (as `wlK`). -/
def wlSel (k₀ k u : ℕ) : ℂ := ((xsel k₀ k (typeOf (eqv k) (setL (Policy.L k) u)) : ℚ) : ℂ)

/-- The table entry at `selIdx` is the selector weight of the mask. -/
theorem look_selIdx (k₀ k u : ℕ) :
    (Tape.tab ((Policy.n0 k + 1) ^ Policy.d k)
      fun c => ((xsel k₀ k (dig (Policy.n0 k) (Policy.d k) c) : ℚ) : ℂ)).look (selIdx k u) 0 =
      wlSel k₀ k u := by
  rw [Tape.look_tab, if_pos (selIdx_lt k u), selIdx_eq, dig_typeIdx _ _ _ (typeOf_le _ _)]
  rfl

/-- **The read-back holds the shape's weight** (at the shape's threshold `k₀`). -/
theorem wlSel_eq (k u : ℕ) :
    wlSel SelectorCore.k₀ k u = (((shape k).x (setL (shape k).L u) : ℚ) : ℂ) := rfl

theorem selIdxT_lt (k x : ℕ) : selIdxT k x < (Policy.n0 k + 1) ^ Policy.d k := by
  rw [selIdxT_eq]; exact typeIdx_lt _ _ (typeOf_le _ _)

/-- The selector weight on high-bit-first words (as `wtK`). -/
def wtSel (k₀ k x : ℕ) : ℂ :=
  (Tape.tab ((Policy.n0 k + 1) ^ Policy.d k)
    fun c => ((xsel k₀ k (dig (Policy.n0 k) (Policy.d k) c) : ℚ) : ℂ)).look (selIdxT k x) 0

/-- **The read-back holds the selector shape's weight** (as `wtK_pack`). -/
theorem wtSel_pack (k : ℕ)
    (u : AdaptiveDFT.AdaptiveLinearCover.Bits (Fin (shape k).L)) :
    wtSel SelectorCore.k₀ k (AdaptiveDFT.FlatLabelConvolutionRAM.pack (shape k).L u) =
      (((shape k).x (PlanStageSpectra.supp u) : ℚ) : ℂ) := by
  unfold wtSel
  rw [Tape.look_tab, selIdxT_pack, if_pos (typeIdx_lt _ _ (typeOf_le _ _)),
    dig_typeIdx _ _ _ (typeOf_le _ _)]
  rfl

theorem selIdx_le (k u : ℕ) : selIdx k u ≤ U k :=
  (selIdx_lt k u).le.trans (N_le_U k)

section Kit
variable {κ : Type} {q : Bench false κ} {f : κ → ℕ}

theorem kG (g : q.Instant b1 f) : q.Grain (fun e => small (f e)) f :=
  (⟨Moves.transfer (P := fun _ => 0) (Moves.fst (envNow b1)) g,
    (Small.self (fun k : ℕ => 2 ^ k)).reindex f |>.trans g.covers |>.mono fun e =>
      (Nat.lt_two_pow_self).le⟩ : q.Nick f).grain _

theorem dG (g : q.Instant b1 f) : q.Grain (fun e => small (f e)) fun e => Policy.d (f e) :=
  (dN g).grain _

theorem n0G (g : q.Instant b1 f) : q.Grain (fun e => small (f e)) fun e => Policy.n0 (f e) :=
  (((LN g).grain _).div ((dN g).grain _)).congr fun e => (n0_eq_div _).symm

theorem betaG (g : q.Instant b1 f) : q.Grain (fun e => small (f e)) fun e => Policy.beta (f e) :=
  ⟨(Moves.dunes (prmM g).fst.fst _ : q.Dry _ w _),
    (beta_small.1.reindex f).trans g.covers⟩

/-- The band width `Policy.band k = ⌊8 δn β L / δd⌋` as a word. -/
theorem bandG (g : q.Instant b1 f) : q.Grain (fun e => small (f e)) fun e => Policy.band (f e) :=
  (((((Grain.wc 8).mul (Grain.wc Policy.S₀.δn)).mul (betaG g)).mul ((LN g).grain _)).div
    (Grain.wc Policy.S₀.δd)).congr fun e => rfl

theorem sz (g : q.Instant b1 f) :
    Sz q (fun e => small (f e)) (fun e => Policy.n0 (f e)) (fun e => Policy.d (f e)) fun e => U (f e) :=
  ⟨n0G g, dG g, UqS, Uq g, fun e => Policy.n0_pos _, fun e => N_le_U _, fun e => four_le_U _,
    fun e => three_le_U _⟩

theorem omWG (g : q.Instant b1 f) {c : κ → ℕ} (hc : q.Grain (fun e => small (f e)) c) :
    q.Grain (fun e => small (f e)) fun e => omW (f e) (c e) := by
  have z := sz g
  have sc := scanI g fun e => Policy.d (f e)
  have i := chopG (dG g)
  have zs := z.scan fun e => Policy.d (f e)
  have pos := (grain_sub (grain_sub (grain_lift (dG g)) (Grain.wc 1)) i).mul (grain_lift (n0G g))
  have r := rG sc pos
  have dg := digitG zs (grain_lift hc) i
  exact (Multiscale.PlanCanParams.sumG (dG g) z.dS _ (r.mul dg).dry
    (((Uq g).pow 3).mono fun e => omW_le _ _)).congr fun e => rfl

theorem omTG (g : q.Instant b1 f) : q.Grain (fun e => small (f e)) fun e => omT (f e) := by
  have z := sz g
  have sc := scanI g fun e => Policy.d (f e)
  have i := chopG (dG g)
  have pos := (grain_sub (grain_sub (grain_lift (dG g)) (Grain.wc 1)) i).mul (grain_lift (n0G g))
  have r := rG sc pos
  exact (Multiscale.PlanCanParams.sumG (dG g) z.dS _ (r.mul (grain_lift (n0G g))).dry
    (((Uq g).pow 3).mono fun e => omT_le _)).congr fun e => rfl

theorem bandWG (g : q.Instant b1 f) {c : κ → ℕ} (hc : q.Grain (fun e => small (f e)) c) :
    q.Grain (fun e => small (f e)) fun e => bandW (f e) (c e) := by
  have om := omWG g hc
  have ot := omTG g
  have M := (((LN g).grain _).mul (betaG g))
  have dn := Grain.wc (b := q) (S := fun e => small (f e)) Policy.S₀.δn
  have ddd := Grain.wc (b := q) (S := fun e => small (f e)) Policy.S₀.δd
  have w1 := ((ddd.mul ((Grain.wc 2).mul om)).cmp (((ddd.mul ot).add (((Grain.wc 8).mul dn).mul M)).add
    (Grain.wc 1)))
  have w2 := ((ddd.mul ot).cmp (((ddd.mul ((Grain.wc 2).mul om)).add (((Grain.wc 8).mul dn).mul M)).add
    (Grain.wc 1)))
  exact (w1.mul w2).congr fun e => rfl

theorem xWG (g : q.Instant b1 f) {c : κ → ℕ} (hc : q.Grain (fun e => small (f e)) c) :
    q.Grain (fun e => small (f e)) fun e => xW (f e) (c e) := by
  have om := (Grain.wc 2).mul (omWG g hc)
  have ot := omTG g
  exact (((Grain.wc 2).mul (om.cmp ot)).add (Multiscale.PlanStageSpectra.eqG om.dry ot.dry)).congr
    fun e => by unfold xW; split_ifs <;> simp_all

/-- The band word over the box positions, as a tape. -/
theorem bandT (g : q.Instant b1 f) :
    q.Dry (fun e => small (f e)) (a w) fun e => Tape.tab ((Policy.n0 (f e) + 1) ^ Policy.d (f e))
      fun c => if bandB (f e) (dig (Policy.n0 (f e)) (Policy.d (f e)) c) then 1 else 0 := by
  have z := sz g
  have c := chopG z.NG
  exact arrayG (t := w) z.NG z.NS _ (Dry.congr (bandWG (scanI g _) c).dry fun e => bandW_eq _ _)

/-- The base-weight word over the box positions, as a tape. -/
theorem xT (g : q.Instant b1 f) :
    q.Dry (fun e => small (f e)) (a w) fun e => Tape.tab ((Policy.n0 (f e) + 1) ^ Policy.d (f e))
      (xW (f e)) := by
  have z := sz g
  exact arrayG (t := w) z.NG z.NS _ (xWG (scanI g _) (chopG z.NG)).dry

/-- The base weight over the box positions, as a scalar tape. -/
theorem x0T (g : q.Instant b1 f) :
    q.Dry (fun e => small (f e)) (a sc) fun e => Tape.tab ((Policy.n0 (f e) + 1) ^ Policy.d (f e))
      fun c => ((x0k (f e) (dig (Policy.n0 (f e)) (Policy.d (f e)) c) : ℚ) : ℂ) := by
  have z := sz g
  have hw := xWG (scanI g _) (chopG z.NG)
  refine arrayG (t := sc) z.NG z.NS _ (Dry.congr (Dry.mul (Multiscale.PlanStageSpectra.numeralG hw
    ((Small.const _ 2).mono fun e => xW_le _ _)) two_inv) fun e => ?_)
  rw [x0k_dig]; push_cast; ring

/-- **The cube's weight stage**: the table of `xsel k₀ k` over the box positions. The solve
runs (and divides) only on the branch `k₀ ≤ k`, where `PivotAt k₀` makes every pivot nonzero. -/
theorem xselG (k₀ : ℕ) (hp : PivotAt k₀) (g : q.Instant b1 f) :
    q.Dry (fun e => small (f e)) (a sc) fun e => Tape.tab ((Policy.n0 (f e) + 1) ^ Policy.d (f e))
      fun c => ((xsel k₀ (f e) (dig (Policy.n0 (f e)) (Policy.d (f e)) c) : ℚ) : ℂ) := by
  have wk := (kG g).cmp (Grain.wc k₀)
  have g0 : (q.along (Subtype.val : {e // (if f e < k₀ then 1 else 0) = 0} → κ)).Instant b1
      fun e => f e.val := Instant.next (Instant.along q _) g
  have g1 : (q.along (Subtype.val : {e // (if f e < k₀ then 1 else 0) ≠ 0} → κ)).Instant b1
      fun e => f e.val := Instant.next (Instant.along q _) g
  have hk : ∀ e : {e // (if f e < k₀ then 1 else 0) = 0}, k₀ ≤ f e.val := fun e => by
    have := e.2; split_ifs at this with h; omega
  have hs := solvedG (sz g0) Policy.S₀.P.θn Policy.S₀.P.θd Policy.S₀.P.hθd
    (fun e => bandB (f e.val)) (fun e => x0k (f e.val)) (fun e u hu => bandB_compl _ u hu)
    (bandT g0) (fun e => xW (f e.val)) (xT g0) (fun e c _ => x0k_dig _ _) (fun e c => xW_le _ _)
    (fun e j hj => by rw [← cutGram_eq]; exact hp _ (hk e) j hj)
  refine Dry.congr (branchR (x := fun e => Tape.tab ((Policy.n0 (f e) + 1) ^ Policy.d (f e))
      fun c => ((solvedWeight (Policy.n0 (f e)) (massOrd (Policy.n0 (f e)))
        (cutRows Policy.S₀.P.θn Policy.S₀.P.θd (Policy.n0 (f e)))
        ((boxList (Policy.d (f e)) (Policy.n0 (f e))).filter (bandB (f e))) (x0k (f e))
        (dig (Policy.n0 (f e)) (Policy.d (f e)) c) : ℚ) : ℂ))
    (y := fun e => Tape.tab ((Policy.n0 (f e) + 1) ^ Policy.d (f e))
      fun c => ((x0k (f e) (dig (Policy.n0 (f e)) (Policy.d (f e)) c) : ℚ) : ℂ))
    wk.dry hs (x0T g1)) fun e => ?_
  by_cases h : f e < k₀
  · rw [if_neg (by simp [h])]
    refine Multiscale.PlanCanList.tab_congr fun c _ => ?_
    unfold xsel; rw [if_neg (by omega)]
  · rw [if_pos (by simp [h])]
    refine Multiscale.PlanCanList.tab_congr fun c _ => ?_
    unfold xsel; rw [if_pos (by omega), xcut_eq_solved]

theorem selIdxG (g : q.Instant b1 f) {u : κ → ℕ} (hu : q.Grain (fun e => small (f e)) u) :
    q.Grain (fun e => small (f e)) fun e => selIdx (f e) (u e) := by
  have z := sz g
  have Lg := (LN g).grain (fun e => small (f e))
  have sc := scanI g fun e => Policy.L (f e)
  have p := chopG Lg
  have hpL : ∀ e : During (fun e => Policy.L (f e)), e.j ≤ Policy.L (f e.i) := fun e => e.hj.le
  have bit := Cube.PlanStageCodes.bitG sc (grain_lift hu) p
    fun e => Cube.PlanStageCodes.two_pow_le_U_of_le_L _ _ (hpL e)
  have hn := grain_lift (n := fun e => Policy.L (f e)) z.hn
  have q' := p.div hn
  have pw := npowG (hn.add (Grain.wc 1)) q'
    (UqS.mono fun e => (Nat.div_le_self _ _).trans ((hpL e).trans (Cube.PlanStageCodes.L_le_U _)))
    (fun e => by omega)
    ((Uq sc).mono fun e => (Nat.pow_le_pow_right (by omega) (by
      have h1 := Policy.n0_pos (f e.i)
      have : e.j < Policy.d (f e.i) * Policy.n0 (f e.i) := by have := e.hj; rwa [Policy.L_eq] at this
      exact (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at this)).le)).trans (N_le_U _))
  exact Multiscale.PlanCanParams.sumG Lg (UqS.mono fun e => Cube.PlanStageCodes.L_le_U _) _
    (bit.mul pw).dry ((Uq g).mono fun e => selIdx_le _ _)

/-- **The read-back word table** `u ↦ wlSel k₀ k u` over the masks `u < 2^L`, from the table of
`xselG` and the word `selIdx`. -/
theorem wlSelG (k₀ : ℕ) (hp : PivotAt k₀) (g : q.Instant b1 f) :
    q.Dry (fun e => small (f e)) (a sc) fun e => Tape.tab (2 ^ Policy.L (f e)) (wlSel k₀ (f e)) := by
  have T := xselG k₀ hp g
  have N := Cube.PlanStageCodes.twoPowG g ((LN g).grain _)
    fun e => Cube.PlanStageCodes.two_pow_le_U_of_le_L _ _ le_rfl
  have NS : Small (fun e => small (f e)) fun e => 2 ^ Policy.L (f e) :=
    UqS.mono fun e => Cube.PlanStageCodes.two_pow_le_U_of_le_L _ _ le_rfl
  have idx := selIdxG (scanI g fun e => 2 ^ Policy.L (f e)) (chopG N)
  exact arrayG (t := sc) N NS _ (Dry.congr
    (WeightElim.lookD (T := fun e : During (fun e => 2 ^ Policy.L (f e)) =>
      Tape.tab ((Policy.n0 (f e.i) + 1) ^ Policy.d (f e.i))
        fun c => ((xsel k₀ (f e.i) (dig (Policy.n0 (f e.i)) (Policy.d (f e.i)) c) : ℚ) : ℂ))
      (Dry.transfer T (Instant.scan q fun e => 2 ^ Policy.L (f e))) idx)
    fun e => look_selIdx k₀ (f e.i) e.j)

theorem selIdxTG (g : q.Instant b1 f) {x : κ → ℕ} (hx : q.Grain (fun e => small (f e)) x) :
    q.Grain (fun e => small (f e)) fun e => selIdxT (f e) (x e) := by
  have z := sz g
  have Lg := (LN g).grain (fun e => small (f e))
  have sc := scanI g fun e => Policy.L (f e)
  have p := chopG Lg
  have hpL : ∀ e : During (fun e => Policy.L (f e)), e.j ≤ Policy.L (f e.i) := fun e => e.hj.le
  have pos := grain_sub (grain_sub (grain_lift Lg) (Grain.wc 1)) p
  have bit := Cube.PlanStageCodes.bitG sc (grain_lift hx) pos
    fun e => Cube.PlanStageCodes.two_pow_le_U_of_le_L _ _ (by omega)
  have hn := grain_lift (n := fun e => Policy.L (f e)) z.hn
  have q' := p.div hn
  have pw := npowG (hn.add (Grain.wc 1)) q'
    (UqS.mono fun e => (Nat.div_le_self _ _).trans ((hpL e).trans (Cube.PlanStageCodes.L_le_U _)))
    (fun e => by omega)
    ((Uq sc).mono fun e => (Nat.pow_le_pow_right (by omega) (by
      have h1 := Policy.n0_pos (f e.i)
      have : e.j < Policy.d (f e.i) * Policy.n0 (f e.i) := by have := e.hj; rwa [Policy.L_eq] at this
      exact (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at this)).le)).trans (N_le_U _))
  exact Multiscale.PlanCanParams.sumG Lg (UqS.mono fun e => Cube.PlanStageCodes.L_le_U _) _
    (bit.mul pw).dry ((Uq g).mono fun e => (selIdxT_lt _ _).le.trans (N_le_U _))

/-- **The read-back on high-bit-first words** `x ↦ wtSel k₀ k x` over `x < 2^L` (as the tape
`wtTape L (wtK k)` of the spectra stage). -/
theorem wtSelG (k₀ : ℕ) (hp : PivotAt k₀) (g : q.Instant b1 f) :
    q.Dry (fun e => small (f e)) (a sc) fun e => Tape.tab (2 ^ Policy.L (f e)) (wtSel k₀ (f e)) := by
  have T := xselG k₀ hp g
  have N := Cube.PlanStageCodes.twoPowG g ((LN g).grain _)
    fun e => Cube.PlanStageCodes.two_pow_le_U_of_le_L _ _ le_rfl
  have NS : Small (fun e => small (f e)) fun e => 2 ^ Policy.L (f e) :=
    UqS.mono fun e => Cube.PlanStageCodes.two_pow_le_U_of_le_L _ _ le_rfl
  have idx := selIdxTG (scanI g fun e => 2 ^ Policy.L (f e)) (chopG N)
  exact arrayG (t := sc) N NS _ (Dry.congr
    (WeightElim.lookD (T := fun e : During (fun e => 2 ^ Policy.L (f e)) =>
      Tape.tab ((Policy.n0 (f e.i) + 1) ^ Policy.d (f e.i))
        fun c => ((xsel k₀ (f e.i) (dig (Policy.n0 (f e.i)) (Policy.d (f e.i)) c) : ℚ) : ℂ))
      (Dry.transfer T (Instant.scan q fun e => 2 ^ Policy.L (f e))) idx)
    fun e => rfl)

end Kit

end

end Cube.WeightSel
