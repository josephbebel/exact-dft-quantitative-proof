import Submission.Cube.SelectorCore
import Submission.Multiscale.WidthPlan
import Submission.AdaptiveNative.AdaptiveRootFreeDriver
set_option linter.unusedSectionVars false

set_option autoImplicit false

/-! # The concrete width plan of the full-cube step

Cube analogue of `Multiscale/WidthPlan.lean` (`R := 2^m`). From the Walsh width
`k` this file fixes every parameter of the cube step, following `Cube.Policy`:

* the label shape `shape k`: `L k` positions split into `d k` consecutive blocks
  of sizes `blockSize` (all equal to `n₀`, `Policy.blockSize_eq`), position `p` of block
  `blk p` carrying `Policy.bits k (blk p)` alphabet bits;
* `m k` real queries (odd eventually), `t k = (m k+1)/2`, `a k = auxDim`,
  `R k = slots k = 2^m` grade rows (all used: one chunk per bank),
  `reserve k = m`, `W k = 2^labelBits`;
* `f k = (k - (m + labelBits))/(2(m+a))` complete columns, `low k = 2(m+a)f`,
  `tail k = k - low k`, `groups k = 2^(tail - (m + labelBits))`, `e k = (m+a)f`.

The arithmetic facts consumed by `Cube.GenericStepRAM.step_ok_full` are proved
here: `low + tail = k` always, and eventually `f > 0`, `Odd m`, `2t = m+1` and
`2^k = groups · capacity W (2^low) slots`. Also: `labelBits = log₂ W` (`Policy.logW`), the
capacity test `2·4^L·m ≤ W`, `a + 1 ≤ Q`, the caps, and the margins in the form
the ledger uses (`width_margin_f`, `ordinary_scale`). -/

namespace Cube.WidthPlan
variable [Cube.Policy.Cfg]
open Finset Filter
open Multiscale (Shape)
open Cube.Policy (beta L d)
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
noncomputable section

/-! ## Blocks -/

theorem L_pos (k : ℕ) : 1 ≤ L k := Policy.L_pos k

theorem L_odd (k : ℕ) : Odd (L k) := Policy.L_odd k

theorem d_pos (k : ℕ) : 0 < d k := Policy.d_pos k

theorem prefix_last (k : ℕ) : Multiscale.Policy.prefixSize (L k) (d k) (d k - 1) = L k := by
  unfold Multiscale.Policy.prefixSize
  rw [Nat.sub_add_cancel (d_pos k)]
  exact Multiscale.WidthPlan.sum_blockSize _ _ (d_pos k)

theorem exists_block (k : ℕ) (p : Fin (L k)) :
    ∃ i, p.val < Multiscale.Policy.prefixSize (L k) (d k) i :=
  ⟨d k - 1, by rw [prefix_last]; exact p.2⟩

/-- The block of a position: the first block whose prefix contains it. -/
def blk (k : ℕ) (p : Fin (L k)) : ℕ := Nat.find (exists_block k p)

theorem blk_lt (k : ℕ) (p : Fin (L k)) : blk k p < d k := by
  have h : blk k p ≤ d k - 1 := Nat.find_min' _ (by rw [prefix_last]; exact p.2)
  have := d_pos k
  omega

/-- The block of a position is `p / n₀`. -/
theorem blk_eq (k : ℕ) (p : Fin (L k)) : blk k p = p.val / Policy.n0 k := by
  have hn := Policy.n0_pos k
  unfold blk
  rw [Nat.find_eq_iff]
  simp only [Policy.prefixSize_eq]
  refine ⟨Nat.lt_mul_div_succ _ (by omega), fun j hj => ?_⟩
  rw [not_lt]
  calc Policy.n0 k * (j + 1) ≤ Policy.n0 k * (p.val / Policy.n0 k) := Nat.mul_le_mul_left _ hj
    _ ≤ p.val := Nat.mul_div_le _ _

/-- Position weights are the selector's block weights of the reversed block. -/
theorem r_eq_rw (k : ℕ) (p : Fin (L k)) :
    Policy.bits k (blk k p) = SelectorCore.rw k (SelectorCore.eqv k p).1 := by
  unfold SelectorCore.rw
  congr 1
  rw [Fin.val_rev, SelectorCore.eqv_fst, blk_eq]
  have hn := Policy.n0_pos k
  have hp : p.val < d k * Policy.n0 k := lt_of_lt_of_eq p.2 (Policy.L_eq k)
  have : p.val / Policy.n0 k < d k := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hp)
  change p.val / Policy.n0 k = d k - (d k - 1 - p.val / Policy.n0 k + 1)
  generalize p.val / Policy.n0 k = t at this ⊢
  omega

open SelectorCore (k₀ xsel survSel eqv) in
/-- The label shape at width `k`. The charged weight is the selector weight
`SelectorCore.xsel k₀ k` of the block type (`typeOf (eqv k)`): the solved exact-mass weight from
the threshold `k₀` on, the split-tie lighter half `x₀` below. The charged sets are decided by the
integer band word `2ω(J) ≤ ω(univ) + ⌊8 δn β L / δd⌋` (`Policy.band`) (the upper side of
`Multiscale.SelectorBand.bandN`), not by a test on the coefficient. The free plan keeps the odd
sets whose block type survives (`survSel`: not heavy at the policy's cutoff `θn/θd` from `k₀`
on). -/
def shape (k : ℕ) : Shape where
  L := L k
  r p := Policy.bits k (blk k p)
  blk := blk k
  d := d k
  blk_lt := blk_lt k
  p₀ := ⟨0, L_pos k⟩
  x U := xsel k₀ k (Multiscale.SelectorSplit.typeOf (eqv k) U)
  x_compl := Multiscale.SelectorSplit.complementary_typeOf (eqv k) _ (SelectorCore.xsel_compl k₀ k)
  chargedOK J := decide (2 * Multiscale.ChargedMask.omega (fun p => Policy.bits k (blk k p)) J ≤
    Multiscale.ChargedMask.omega (fun p => Policy.bits k (blk k p)) univ + Policy.band k)
  chargedOK_spec J h := decide_eq_true (Multiscale.SelectorBand.coeffw_type_band (eqv k) _
    (SelectorCore.rw k) (r_eq_rw k) (Policy.band k) (xsel k₀ k) (SelectorCore.xsel_support k₀ k) J h)
  surv D := survSel k₀ k (Multiscale.SelectorSplit.typeOf (eqv k) D)
  surv_cancel := Multiscale.SelectorSplit.surv_cancel_of_charMask (eqv k) (L_pos k) (xsel k₀ k)
    (survSel k₀ k) (SelectorCore.k₀_cancel k)

theorem shape_L (k : ℕ) : (shape k).L = L k := rfl

theorem hL (k : ℕ) : Odd (shape k).L := L_odd k

theorem r_pos (k : ℕ) (p : Fin (shape k).L) : 0 < (shape k).r p :=
  Policy.bits_pos k _ (blk_lt k p)

/-- The concrete banks: greedy covers for the shape of width `k`. -/
def banks (k : ℕ) : (shape k).Banks := (shape k).greedyBanks

theorem banks_cover (k : ℕ) :
    ∀ v w : (shape k).Label, Odd ((shape k).diff v w).card → (banks k).Covered v w :=
  (shape k).greedyBanks_covered (r_pos k)

/-! ## The shape and the selector types -/

/-- Shape block `b` is selector block `d − 1 − b`. -/
theorem blockRev (k : ℕ) : (shape k).BlockRev (SelectorCore.eqv k) := fun p => by
  apply Fin.ext
  have h1 := SelectorCore.eqv_fst k p
  have h2 := blk_eq k p
  rw [Fin.val_rev]
  change ((SelectorCore.eqv k p).1 : ℕ) = d k - (blk k p + 1)
  rw [h1, h2]
  omega

/-- The integer survivor test on block types is the test on selector types. -/
theorem heavy_dtype_iff (k θn θd : ℕ) (D : Finset (Fin (shape k).L)) :
    Selector.SurvivorTest.Heavy θn θd (Policy.n0 k) ((shape k).dtype D) ↔
      Selector.SurvivorTest.Heavy θn θd (Policy.n0 k)
        (Multiscale.SelectorSplit.typeOf (SelectorCore.eqv k) D) :=
  Multiscale.Shape.heavy_dtype_iff (blockRev k) θn θd D

/-- The survivor flag of the shape: from `k₀` on, the type of `D` is not heavy. -/
theorem surv_eq (k : ℕ) (D : Finset (Fin (shape k).L)) :
    (shape k).surv D = if SelectorCore.k₀ ≤ k then
      !decide (Selector.SurvivorTest.Heavy Policy.S₀.P.θn Policy.S₀.P.θd (Policy.n0 k)
        ((shape k).dtype D)) else true := by
  change SelectorCore.survSel _ k _ = _
  unfold SelectorCore.survSel
  split_ifs
  · rw [decide_eq_decide.2 (heavy_dtype_iff k _ _ D)]
  · rfl

/-- The survivor flag on block counts (the form read by the key stage). -/
theorem surv_eq_filter (k : ℕ) (D : Finset (Fin (shape k).L)) :
    (shape k).surv D = if SelectorCore.k₀ ≤ k then
      !decide (Selector.SurvivorTest.Heavy Policy.S₀.P.θn Policy.S₀.P.θd (Policy.n0 k)
        fun i : Fin (d k) => (D.filter fun p => blk k p = i.val).card) else true := by
  have h : (fun i : Fin (shape k).d => (D.filter fun p => blk k p = i.val).card) =
      (shape k).dtype D := by
    funext i
    simp only [Shape.dtype, Shape.block, filter_mem_eq_inter.symm]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    rfl
  rw [surv_eq]
  split_ifs
  · change _ = (!decide (Selector.SurvivorTest.Heavy Policy.S₀.P.θn Policy.S₀.P.θd (Policy.n0 k)
      fun i : Fin (shape k).d => (D.filter fun p => blk k p = i.val).card))
    rw [h]
  · rfl

/-! ## Parameters -/

def m (k : ℕ) : ℕ := Policy.m k
def t (k : ℕ) : ℕ := (m k + 1) / 2
def a (k : ℕ) : ℕ := (shape k).auxDim
def labelBits (k : ℕ) : ℕ := (shape k).labelBits
def W (k : ℕ) : ℕ := 2 ^ labelBits k
/-- All `2^m` grade rows are used. -/
def R (k : ℕ) : ℕ := 2 ^ m k
def reserve (k : ℕ) : ℕ := m k
def slots (k : ℕ) : ℕ := 2 ^ reserve k
def f (k : ℕ) : ℕ := (k - (reserve k + labelBits k)) / (2 * (m k + a k))
def low (k : ℕ) : ℕ := 2 * (m k + a k) * f k
def tail (k : ℕ) : ℕ := k - low k
def groups (k : ℕ) : ℕ := 2 ^ (tail k - (reserve k + labelBits k))
/-- The gauge exponent `(m+a)f`, half of `low`. -/
def e (k : ℕ) : ℕ := (m k + a k) * f k

theorem m_pos (k : ℕ) : 0 < m k := by unfold m Policy.m; exact Nat.succ_pos _

theorem R_pos (k : ℕ) : 0 < R k := Nat.two_pow_pos _

theorem slots_pos (k : ℕ) : 0 < slots k := Nat.two_pow_pos _

theorem W_pos (k : ℕ) : 0 < W k := Nat.two_pow_pos _

theorem R_eq_slots (k : ℕ) : R k = slots k := rfl

/-- One chunk per bank. -/
theorem chunks_one (k : ℕ) : AdaptiveDFT.FlatMiddleSchedulerRAM.chunks (R k) (slots k) = 1 := by
  unfold AdaptiveDFT.FlatMiddleSchedulerRAM.chunks
  rw [R_eq_slots, Nat.div_eq_of_lt (by have := slots_pos k; omega)]

theorem low_le (k : ℕ) : low k ≤ k - (reserve k + labelBits k) := by
  unfold low f; exact Nat.mul_div_le _ _

theorem split (k : ℕ) : low k + tail k = k := by
  have := low_le k; unfold tail; omega

theorem f_le (k : ℕ) : f k ≤ k / m k := by
  unfold f
  exact Nat.div_le_div (Nat.sub_le _ _) (by omega) (m_pos k).ne'

theorem e_le (k : ℕ) : e k ≤ low k := by unfold e low; nlinarith [Nat.zero_le ((m k + a k) * f k)]

theorem low_eq (k : ℕ) : low k = 2 * e k := by unfold low e; ring

theorem m_odd (k : ℕ) (hz : 1 ≤ Policy.z k) : Odd (m k) := Policy.m_odd k hz

theorem twice_t (k : ℕ) (hz : 1 ≤ Policy.z k) : 2 * t k = m k + 1 := by
  obtain ⟨j, hj⟩ := m_odd k hz
  unfold t; omega

theorem f_pos_imp (k : ℕ) (hf : 0 < f k) : reserve k + labelBits k < k := by
  by_contra h
  have : k - (reserve k + labelBits k) = 0 := by omega
  unfold f at hf; rw [this, Nat.zero_div] at hf; omega

theorem twice_t_le (k : ℕ) : 2 * t k ≤ m k + 1 := by unfold t; omega

theorem t_le_low (k : ℕ) (hf : 0 < f k) : 2 * t k ≤ low k := by
  have := twice_t_le k
  have h1 : 2 * (m k + a k) ≤ 2 * (m k + a k) * f k := Nat.le_mul_of_pos_right _ hf
  have := m_pos k
  unfold low
  omega

theorem low_le_k (k : ℕ) : low k ≤ k := (low_le k).trans (Nat.sub_le _ _)

/-- The tail covers the grade, label and leftover bits. -/
theorem tail_ge (k : ℕ) (hf : 0 < f k) : m k + labelBits k ≤ tail k := by
  have h1 := f_pos_imp k hf
  have h2 := low_le k
  unfold tail reserve at *
  omega

/-- `2^k` is filled exactly by `groups` packed banks. -/
theorem fill (k : ℕ) (hf : 0 < f k) :
    2 ^ k = groups k * AdaptiveDFT.FlatMiddleSchedulerRAM.capacity (W k) (2 ^ low k) (slots k) := by
  have h1 := f_pos_imp k hf
  have h2 := low_le k
  unfold AdaptiveDFT.FlatMiddleSchedulerRAM.capacity groups W slots
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  unfold tail
  omega

/-! ## Label bits, the capacity test and the ambient dimension -/

private theorem sum_size (S : Shape) : ∑ i ∈ range S.d, S.size i = S.L := by
  unfold Shape.size Shape.block
  rw [← Finset.card_eq_sum_card_fiberwise (fun p _ => mem_range.mpr (S.blk_lt p))]
  simp

private theorem sum_block_bits (S : Shape) :
    ∑ i ∈ range S.d, ∑ p ∈ S.block i, S.r p = S.labelBits := by
  unfold Shape.block Shape.labelBits
  exact Finset.sum_fiberwise_of_maps_to (fun p _ => mem_range.mpr (S.blk_lt p)) _

theorem block_card_le (k i : ℕ) :
    ((shape k).block i).card ≤ Multiscale.Policy.blockSize (L k) (d k) i := by
  set lo := ∑ j ∈ range i, Multiscale.Policy.blockSize (L k) (d k) j with hlo
  have hP : Multiscale.Policy.prefixSize (L k) (d k) i = lo + Multiscale.Policy.blockSize (L k) (d k) i := by
    unfold Multiscale.Policy.prefixSize; rw [sum_range_succ]
  have hsub : ((shape k).block i).map Fin.valEmbedding ⊆
      Finset.Ico lo (lo + Multiscale.Policy.blockSize (L k) (d k) i) := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    unfold Shape.block at hp
    rw [mem_filter] at hp
    have hb : Nat.find (exists_block k p) = i := hp.2
    have h1 := Nat.find_spec (exists_block k p)
    rw [hb] at h1
    have h2 : lo ≤ p.val := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · simp [lo, h0]
      · have h3 := Nat.find_min (exists_block k p) (show i - 1 < Nat.find (exists_block k p) by omega)
        have h4 : Multiscale.Policy.prefixSize (L k) (d k) (i - 1) = lo := by
          unfold Multiscale.Policy.prefixSize; rw [Nat.sub_add_cancel h0]
        omega
    simp only [Fin.valEmbedding_apply, Finset.mem_Ico]
    omega
  have := Finset.card_le_card hsub
  rwa [Finset.card_map, Nat.card_Ico, Nat.add_sub_cancel_left] at this

theorem size_eq (k i : ℕ) (hi : i < d k) :
    (shape k).size i = Multiscale.Policy.blockSize (L k) (d k) i := by
  have hle : ∀ j ∈ range (d k), (shape k).size j ≤ Multiscale.Policy.blockSize (L k) (d k) j :=
    fun j _ => block_card_le k j
  have hsum : ∑ j ∈ range (d k), (shape k).size j =
      ∑ j ∈ range (d k), Multiscale.Policy.blockSize (L k) (d k) j := by
    rw [Multiscale.WidthPlan.sum_blockSize _ _ (d_pos k)]
    exact sum_size (shape k)
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (mem_range.mpr hi)

theorem r_of_block (k i : ℕ) (p : Fin (shape k).L) (hp : p ∈ (shape k).block i) :
    (shape k).r p = Policy.bits k i := by
  unfold Shape.block at hp
  rw [mem_filter] at hp
  change Policy.bits k (blk k p) = _
  rw [show blk k p = i from hp.2]

theorem labelBits_eq (k : ℕ) : labelBits k = Policy.logW k := by
  unfold labelBits
  rw [← sum_block_bits (shape k), Policy.logW_eq]
  apply sum_congr rfl
  intro i hi
  rw [sum_congr rfl (fun p hp => r_of_block k i p hp), sum_const, smul_eq_mul]
  change (shape k).size i * _ = _
  rw [size_eq k i (mem_range.mp hi)]

theorem labelBits_ge (k : ℕ) : 2 * L k + Policy.z k + 2 ≤ labelBits k := by
  rw [labelBits_eq]; exact Policy.capacity_ge k

/-- The capacity test with the selector band: `2L + z + 2 + band ≤ labelBits`. -/
theorem labelBits_band_ge (k : ℕ) : 2 * L k + Policy.z k + 2 + Policy.band k ≤ labelBits k := by
  rw [labelBits_eq]; exact Policy.capacity_band_ge k

/-- The capacity test of the cube: `W ≥ 2·4^L·m`. -/
theorem capacity_test (k : ℕ) : 2 * (4 ^ L k * m k) ≤ W k := by
  unfold W; rw [labelBits_eq]; exact Policy.capacity_test k

theorem sum_two_pow_r_le (k : ℕ) : ∑ p : Fin (shape k).L, 2 ^ (shape k).r p ≤ Policy.Q k := by
  have hfib : ∑ p : Fin (shape k).L, 2 ^ (shape k).r p =
      ∑ i ∈ range (d k), ∑ p ∈ univ.filter (fun p => (shape k).blk p = i), 2 ^ (shape k).r p :=
    (Finset.sum_fiberwise_of_maps_to (fun p _ => mem_range.mpr (blk_lt k p)) _).symm
  rw [hfib]
  rw [Policy.Q_eq]
  apply Finset.sum_le_sum
  intro i _
  have : ∀ p ∈ univ.filter (fun p => (shape k).blk p = i),
      2 ^ (shape k).r p = 2 ^ Policy.bits k i := by
    intro p hp
    rw [mem_filter] at hp
    show 2 ^ Policy.bits k (blk k p) = _
    rw [show blk k p = i from hp.2]
  rw [Finset.sum_congr rfl this, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (block_card_le k i)

theorem aux_succ_le (k : ℕ) : a k + 1 ≤ Policy.Q k := by
  have hsum : ∑ p : Fin (shape k).L, (2 ^ (shape k).r p - 1) + ∑ _p : Fin (shape k).L, 1 =
      ∑ p : Fin (shape k).L, 2 ^ (shape k).r p := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun p _ => Nat.sub_add_cancel Nat.one_le_two_pow)
  have e1 : ∑ _p : Fin (shape k).L, (1 : ℕ) = (shape k).L := by simp
  have hL := L_pos k
  have hle := sum_two_pow_r_le k
  have : (shape k).L = L k := rfl
  unfold a Shape.auxDim Shape.outTotal
  omega

/-! ## Eventual positivity of the fold count -/

theorem r_le (k : ℕ) (p : Fin (shape k).L) : (shape k).r p ≤ 2 * beta k := Policy.bits_le _ _

theorem L_le_beta (k : ℕ) : L k ≤ beta k := Policy.L_le_beta k

theorem labelBits_le (k : ℕ) : labelBits k ≤ L k * (2 * beta k) := by
  unfold labelBits Shape.labelBits
  calc ∑ p : Fin (shape k).L, (shape k).r p ≤ ∑ _p : Fin (shape k).L, 2 * beta k :=
        Finset.sum_le_sum fun p _ => r_le k p
    _ = L k * (2 * beta k) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl

theorem a_le (k : ℕ) : a k ≤ L k * 4 ^ beta k + L k := by
  unfold a Shape.auxDim Shape.outTotal
  have : ∑ q : Fin (shape k).L, (2 ^ (shape k).r q - 1) ≤ ∑ _q : Fin (shape k).L, 4 ^ beta k := by
    apply Finset.sum_le_sum; intro q _
    have h : 2 ^ (shape k).r q ≤ 4 ^ beta k := by
      calc 2 ^ (shape k).r q ≤ 2 ^ (2 * beta k) := Nat.pow_le_pow_right (by norm_num) (r_le k q)
        _ = 4 ^ beta k := by rw [pow_mul]; norm_num
    exact (Nat.sub_le _ _).trans h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  calc _ ≤ (shape k).L * 4 ^ beta k + (shape k).L := by omega
    _ = _ := rfl

/-- The combined demand of the fold count. -/
theorem demand_le (k : ℕ) :
    reserve k + labelBits k + 2 * (m k + a k) ≤ 3 * m k + 6 * 8 ^ beta k := by
  have h2 := labelBits_le k
  have h3 := a_le k
  have hLb := L_le_beta k
  have hb : beta k ≤ 2 ^ beta k := (Nat.lt_two_pow_self).le
  have h4 : L k * 4 ^ beta k ≤ 8 ^ beta k := by
    calc L k * 4 ^ beta k ≤ 2 ^ beta k * 4 ^ beta k := Nat.mul_le_mul_right _ (hLb.trans hb)
      _ = 8 ^ beta k := by rw [← mul_pow]; norm_num
  have h5 : L k * (2 * beta k) ≤ 2 * 8 ^ beta k := by
    have : beta k ≤ 4 ^ beta k :=
      hb.trans (Nat.pow_le_pow_left (by norm_num) _)
    calc L k * (2 * beta k) ≤ 2 * (L k * 4 ^ beta k) := by nlinarith
      _ ≤ 2 * 8 ^ beta k := by omega
  have h6 : L k ≤ 8 ^ beta k :=
    hLb.trans (hb.trans (Nat.pow_le_pow_left (by norm_num) _))
  unfold reserve
  omega

theorem eventually_z : ∀ᶠ k : ℕ in atTop, 4 ≤ Policy.z k := Policy.eventually_z 4

private theorem m_small (k : ℕ) (hz : 4 ≤ Policy.z k) : 6 * m k + 4 ≤ k := by
  have hsq := Policy.two_pow_z_sq_le k
  have h16 : 16 ≤ 2 ^ Policy.z k :=
    (show 16 = 2 ^ 4 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hz
  have h16' : 16 * 2 ^ Policy.z k ≤ 2 ^ Policy.z k * 2 ^ Policy.z k := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h16
  unfold m Policy.m
  omega

private theorem sqrt_log_large (T : ℝ) : ∀ᶠ k : ℕ in atTop, T ≤ Real.sqrt (logWidth k) := by
  filter_upwards [eventually_ge_atTop ⌈Real.exp (T ^ 2)⌉₊] with k hk
  have hk' : Real.exp (T ^ 2) ≤ (k : ℝ) + 1 := by
    have := Nat.ceil_le.mp hk; linarith
  have hl : T ^ 2 ≤ logWidth k := by
    unfold logWidth
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hk'
  calc T ≤ |T| := le_abs_self T
    _ = Real.sqrt (T ^ 2) := (Real.sqrt_sq_eq_abs T).symm
    _ ≤ Real.sqrt (logWidth k) := Real.sqrt_le_sqrt hl

private theorem beta_small : ∀ᶠ k : ℕ in atTop, 12 * 8 ^ beta k ≤ k := by
  set a' : ℝ := Policy.axisLimit + 1
  have hwm := Policy.weight_margin 0 (show Policy.axisLimit < a' by linarith)
  have ha' : 0 < a' := by
    have : 0 ≤ Policy.axisLimit := by unfold Policy.axisLimit; exact Real.sqrt_nonneg _
    linarith
  filter_upwards [hwm, sqrt_log_large (Real.log 24 + 3 * a' + 1)] with k h1 h2
  simp only [zero_mul, pow_zero, one_mul] at h1
  set s := Real.sqrt (logWidth k)
  have hl24 : 0 < Real.log 24 := Real.log_pos (by norm_num)
  have hs1 : 1 ≤ s := by linarith
  have hss : s ^ 2 = logWidth k := Real.sq_sqrt (by unfold logWidth; exact Real.log_nonneg (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith))
  have h8 : ((8 ^ beta k : ℕ) : ℝ) ≤ Real.exp (3 * a' * s) := by
    have : ((8 ^ beta k : ℕ) : ℝ) = ((2 : ℝ) ^ beta k) ^ 3 := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    have h0 : (0 : ℝ) ≤ 2 ^ beta k := by positivity
    calc ((2 : ℝ) ^ beta k) ^ 3 ≤ (squareRootEnvelope a' k) ^ 3 := pow_le_pow_left₀ h0 h1 3
      _ = Real.exp (3 * a' * s) := by
        unfold squareRootEnvelope; rw [← Real.exp_nat_mul]; congr 1; simp only [s]; push_cast; ring
  have hexp : Real.log 24 + 3 * a' * s ≤ logWidth k := by
    rw [← hss]; nlinarith
  have hk1 : (24 : ℝ) * Real.exp (3 * a' * s) ≤ (k : ℝ) + 1 := by
    have := Real.exp_le_exp.mpr hexp
    rw [Real.exp_add, Real.exp_log (by norm_num)] at this
    unfold logWidth at this
    rwa [Real.exp_log (by positivity)] at this
  have hk0 : (1 : ℝ) ≤ k := by
    have : (24 : ℝ) ≤ 24 * Real.exp (3 * a' * s) := by
      have := Real.one_le_exp (show 0 ≤ 3 * a' * s by positivity); linarith
    linarith
  have : ((12 * 8 ^ beta k : ℕ) : ℝ) ≤ k := by
    push_cast at h8 ⊢; nlinarith
  exact_mod_cast this

/-- Eventually the fold count is positive. -/
theorem eventually_f_pos : ∀ᶠ k : ℕ in atTop, 0 < f k := by
  filter_upwards [eventually_z, beta_small] with k hz hb
  have h1 := demand_le k
  have h2 := m_small k hz
  have hpos : 0 < 2 * (m k + a k) := by have := m_pos k; omega
  unfold f
  apply Nat.div_pos _ hpos
  omega

/-- Eventually all the arithmetic side conditions of the step hold. -/
theorem eventually_arith : ∀ᶠ k : ℕ in atTop,
    0 < f k ∧ Odd (m k) ∧ 2 * t k = m k + 1 ∧
      2 ^ k = groups k * AdaptiveDFT.FlatMiddleSchedulerRAM.capacity (W k) (2 ^ low k) (slots k) := by
  filter_upwards [eventually_f_pos, eventually_z] with k hf hz
  exact ⟨hf, m_odd k (by omega), twice_t k (by omega), fill k hf⟩

/-! ## Caps -/

/-- Every small cap used by the step is below `(2^k+2)^2` once `k ≥ 4`. -/
theorem small_le_peak (k deg : ℕ) (hk : 4 ≤ k) (hd : 2 ≤ deg) :
    12 * 2 ^ k + 20 ≤ (2 ^ k + 2) ^ deg := by
  have h8 : 16 ≤ 2 ^ k := (show 16 = 2 ^ 4 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hk
  calc 12 * 2 ^ k + 20 ≤ (2 ^ k + 2) ^ 2 := by nlinarith
    _ ≤ (2 ^ k + 2) ^ deg := Nat.pow_le_pow_right (by omega) hd

theorem W_le (k : ℕ) (hf : 0 < f k) :
    W k * slots k * 2 ^ low k ≤ 2 ^ k := by
  rw [fill k hf]
  unfold AdaptiveDFT.FlatMiddleSchedulerRAM.capacity groups
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem peak_le (k : ℕ) (hf : 0 < f k) :
    AdaptiveDFT.FlatMiddleSchedulerRAM.peak (W k) (R k) (2 ^ low k) (slots k) (2 ^ k) ≤
      12 * 2 ^ k + 20 := by
  have hc := W_le k hf
  have hW := W_pos k
  have hS : 0 < slots k := slots_pos k
  have hV : 0 < 2 ^ low k := Nat.two_pow_pos _
  have hWS : W k * slots k ≤ 2 ^ k :=
    le_trans (Nat.le_mul_of_pos_right _ hV) hc
  have hWl : W k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_right _ hS) hWS
  have hSl : slots k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_left _ hW) hWS
  have hVl : 2 ^ low k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hW hS)) hc
  have hch := chunks_one k
  unfold AdaptiveDFT.FlatMiddleSchedulerRAM.peak AdaptiveDFT.FlatMiddleSchedulerRAM.capacity
  rw [hch, R_eq_slots]
  omega

theorem final_le (k : ℕ) : 2 ^ k + 2 ^ low k * 2 ^ tail k + tail k + 4 ≤ 12 * 2 ^ k + 20 := by
  have h : 2 ^ low k * 2 ^ tail k = 2 ^ k := by rw [← pow_add, split]
  have ht : tail k ≤ 2 ^ k := (Nat.sub_le _ _).trans Nat.lt_two_pow_self.le
  omega

/-! ## Margins in ledger form -/

/-- Children of width at most `c·Q·f` contract the logarithmic width below any
`ρ > 1/2` (`f ≤ ⌊k/m⌋`). -/
theorem width_margin_f (c : ℕ) {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    ∀ᶠ k : ℕ in atTop, ∀ w : ℕ, w ≤ c * Policy.Q k * f k → logWidth w ≤ ρ * logWidth k := by
  filter_upwards [Policy.width_margin c hρ] with k hk w hw
  exact hk w (hw.trans (Nat.mul_le_mul_left _ (f_le k)))

open AdaptiveDFT.AdaptiveRootFreeDriver (scale) in
/-- The ordinary bill `K · 2^k · m · 2^(D0·L) · poly^(c(d+1))` is eventually at
most `scale k · env(s)` for every `s ≥ 0` (in particular `s = 1`, or `s = 0`). -/
theorem ordinary_scale (K c : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ k : ℕ in atTop,
      (K : ℝ) * ((2 ^ k : ℕ) : ℝ) * m k * (2 : ℝ) ^ (Policy.D0 * L k) *
          ((Policy.poly k : ℕ) : ℝ) ^ (c * (d k + 1)) ≤
        scale k * squareRootEnvelope s k := by
  filter_upwards [Policy.ordinary_margin_env K c hs] with k hk
  unfold scale
  have h0 : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : (K : ℝ) * ((2 ^ k : ℕ) : ℝ) * m k * (2 : ℝ) ^ (Policy.D0 * L k) *
      ((Policy.poly k : ℕ) : ℝ) ^ (c * (d k + 1)) =
      ((2 ^ k : ℕ) : ℝ) * ((K : ℝ) * Policy.m k * (2 : ℝ) ^ (Policy.D0 * L k) *
        ((Policy.poly k : ℕ) : ℝ) ^ (c * (d k + 1))) := by unfold m; ring
  rw [e, mul_assoc (((2 ^ k : ℕ) : ℝ))]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hk) h0

end
end Cube.WidthPlan
