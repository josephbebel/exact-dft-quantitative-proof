import Submission.Cube.WidthPlan
import Submission.Multiscale.FreeVolume
import Submission.Multiscale.SurvivorCount
set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # Label-layer counting at the cube width plan

Port of the concrete sections of `Multiscale/CountingLabels.lean` and `Multiscale/FreeVolume.lean`
(credit to the authors of those files) to the cube shape `Cube.WidthPlan.shape k`, whose alphabet
is the one of the configured selector policy (`Cube.Policy.bits`). The generic lemmas (`sum_cnt`,
`prod_indep`, `cnt_local`, `level_length_eq`, `chargedGroups_length_sharp`, `freeVol_le`) are
used unchanged. Results, with `P = poly k = L + 2β + 4` and `W = 2^labelBits`:
* `level_sq_le`: `|level (i+1)|² · (Ab_i + 1) ≤ (W · P^(7(i+1)+1) · 2^β)²` (the weight form);
* `level_le`: `|level ok j| ≤ W · P^(7d) · 17^L` for `j ≤ d` (the work form);
* `NG_sq_m_le`: `|chargedGroups|² · m ≤ W²` (from the band form `NG_sq_m_le_band` and the band
  capacity test `Policy.capacity_band_ge`);
* `FV_le_nat`: `FV ≤ W · P^(2d) · 3^L` (all difference sets);
* `FV_le_surv`: `FV ≤ W · P^(3d) · 2^β` from the selector threshold `k₀` on (surviving types
  only), via `FV_le_nat_on`, `FV_le_of_surv`, `surv_sum_le_of_mass` and `surv_sum_le`. -/

namespace Cube.CountingLabels
variable [Cube.Policy.Cfg]
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale (Shape)
open Multiscale.Shape (BState flags flag)
open Multiscale.CountingLabels (cnt)
open Cube.WidthPlan
open Cube.Policy (beta L d)

/-! ## Charged groups -/

/-- **Band form.** If every set passing the charged test is in the band
`2ω(J) ≤ labelBits + b` and the capacity covers the band (`2L + z + 1 + b ≤ labelBits`), then
`|chargedGroups|² · m ≤ W²`. With the selector, `b` is the band `Policy.band`
(`labelBits_band_ge`). -/
theorem NG_sq_m_le_band (k b : ℕ)
    (hok : ∀ J, (shape k).chargedOK J = true →
      2 * Multiscale.ChargedMask.omega (shape k).r J ≤ (shape k).labelBits + b)
    (hcap : 2 * L k + Policy.z k + 1 + b ≤ labelBits k) :
    (shape k).chargedGroups.length ^ 2 * m k ≤ W k ^ 2 := by
  have h1 := Multiscale.CountingLabels.chargedGroups_length_ok (shape k) b hok
  have hm : m k ≤ 2 ^ (Policy.z k + 1) := by
    unfold m Policy.m; rw [pow_succ]; have := Nat.one_le_two_pow (n := Policy.z k); omega
  have h1 : (shape k).chargedGroups.length ≤ 2 ^ L k * 2 ^ (((shape k).labelBits + b) / 2) := h1
  have hlb : labelBits k = (shape k).labelBits := rfl
  have hhalf : 2 * (((shape k).labelBits + b) / 2) ≤ (shape k).labelBits + b := Nat.mul_div_le _ _
  unfold W
  calc (shape k).chargedGroups.length ^ 2 * m k
      ≤ (2 ^ L k * 2 ^ (((shape k).labelBits + b) / 2)) ^ 2 * 2 ^ (Policy.z k + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) hm
    _ = 2 ^ (2 * L k + Policy.z k + 1 + 2 * (((shape k).labelBits + b) / 2)) := by
        rw [← pow_add, sq, ← pow_add, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (labelBits k + labelBits k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (2 ^ labelBits k) ^ 2 := by rw [sq, ← pow_add]

/-- `|chargedGroups|² · m ≤ W²` (charged test: the band word at `Policy.band`, paid by
`Policy.capacity_band_ge`). -/
theorem NG_sq_m_le (k : ℕ) : (shape k).chargedGroups.length ^ 2 * m k ≤ W k ^ 2 :=
  NG_sq_m_le_band k (Policy.band k) (fun _ hJ => of_decide_eq_true hJ)
    (by have := Policy.capacity_band_ge k; rw [labelBits_eq]; omega)

/-! ## Concrete tree levels -/

/-- Bank-size factor of block `j`: `|F_{j,s}| |Φ_{j,s}| ≤ 4^s · Bk j`. -/
noncomputable def Bk (k j : ℕ) : ℕ :=
  (∑ p ∈ (shape k).block j, (shape k).r p + 2) * (((shape k).size j + 1) * (2 * (shape k).size j + 1) + 1)

theorem bank_prod_le (k j s : ℕ) :
    ((banks k).forms j s).length * ((banks k).flips j s).length ≤ 4 ^ s * Bk k j := by
  have h1 := (shape k).greedyBanks_forms_length j s
  have h2 := (shape k).greedyBanks_flips_length j s
  have hs : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have e1 : ((banks k).forms j s).length ≤ 2 ^ s * (∑ p ∈ (shape k).block j, (shape k).r p + 2) := by
    refine h1.trans ?_; nlinarith
  have e2 : ((banks k).flips j s).length ≤
      2 ^ s * (((shape k).size j + 1) * (2 * (shape k).size j + 1) + 1) := by
    refine h2.trans ?_; nlinarith
  calc _ ≤ (2 ^ s * (∑ p ∈ (shape k).block j, (shape k).r p + 2)) *
        (2 ^ s * (((shape k).size j + 1) * (2 * (shape k).size j + 1) + 1)) := Nat.mul_le_mul e1 e2
    _ = 4 ^ s * Bk k j := by
        unfold Bk; rw [show (4 : ℕ) ^ s = 2 ^ s * 2 ^ s by rw [← mul_pow]; norm_num]; ring

theorem banks_nonzero (k : ℕ) :
    ∀ i s, ∀ ℓ ∈ (banks k).forms i s, ∀ p, (shape k).blk p = i → ℓ p ≠ 0 :=
  fun i s ℓ hℓ p hp => ((shape k).greedyBanks_forms_mem i s ℓ hℓ p).1 hp

theorem block_sum_src (k j : ℕ) :
    (∑ v, cnt (shape k) (banks k) (Shape.srcOK (shape k) (banks k)) j v) * 8 ^ (shape k).size j ≤
      6 * Bk k j * 17 ^ (shape k).size j * Fintype.card (shape k).Label := by
  set n := (shape k).size j
  have h := Multiscale.CountingLabels.sum_cnt (shape k) (banks k) (banks_nonzero k) j
    (fun s => s + Shape.target n s) (Shape.srcOK (shape k) (banks k)) (fun c v => rfl)
  have hst := Multiscale.Cover.source_states n
  have hst' : 4 ^ n * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (s + Shape.target n s) ≤ 6 * 17 ^ n := hst
  set Wl := Fintype.card (shape k).Label
  have hle : ∑ s ∈ range (n + 1), ((banks k).forms j s).length * ((banks k).flips j s).length *
      (n.choose (s + Shape.target n s) * Wl) ≤
      Bk k j * Wl * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (s + Shape.target n s) := by
    rw [mul_sum]
    apply sum_le_sum; intro s _
    have := bank_prod_le k j s
    calc _ ≤ 4 ^ s * Bk k j * (n.choose (s + Shape.target n s) * Wl) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have h8 : (8 : ℕ) ^ n = 2 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
  calc (∑ v, cnt (shape k) (banks k) (Shape.srcOK (shape k) (banks k)) j v) * 8 ^ n
      = ((∑ v, cnt (shape k) (banks k) (Shape.srcOK (shape k) (banks k)) j v) * 2 ^ n) * 4 ^ n := by
        rw [h8]; ring
    _ ≤ (Bk k j * Wl * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (s + Shape.target n s)) * 4 ^ n := by
        rw [h]; exact Nat.mul_le_mul_right _ hle
    _ = Bk k j * Wl * (4 ^ n * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (s + Shape.target n s)) := by ring
    _ ≤ Bk k j * Wl * (6 * 17 ^ n) := Nat.mul_le_mul_left _ hst'
    _ = _ := by ring

theorem block_sum_dst (k j : ℕ) :
    (∑ v, cnt (shape k) (banks k) (Shape.dstOK (shape k) (banks k)) j v) * 8 ^ (shape k).size j ≤
      6 * Bk k j * 17 ^ (shape k).size j * Fintype.card (shape k).Label := by
  set n := (shape k).size j
  have h := Multiscale.CountingLabels.sum_cnt (shape k) (banks k) (banks_nonzero k) j
    (fun s => Shape.target n s) (Shape.dstOK (shape k) (banks k)) (fun c v => rfl)
  have hst := Multiscale.Cover.dest_states n
  have hst' : 4 ^ n * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (n - Shape.target n s) ≤ 6 * 17 ^ n := hst
  have hsym : ∀ s, n.choose (Shape.target n s) = n.choose (n - Shape.target n s) := fun s =>
    (Nat.choose_symm (by unfold Shape.target; omega)).symm
  set Wl := Fintype.card (shape k).Label
  have hle : ∑ s ∈ range (n + 1), ((banks k).forms j s).length * ((banks k).flips j s).length *
      (n.choose (Shape.target n s) * Wl) ≤
      Bk k j * Wl * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (n - Shape.target n s) := by
    rw [mul_sum]
    apply sum_le_sum; intro s _
    have := bank_prod_le k j s
    rw [hsym]
    calc _ ≤ 4 ^ s * Bk k j * (n.choose (n - Shape.target n s) * Wl) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have h8 : (8 : ℕ) ^ n = 2 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
  calc (∑ v, cnt (shape k) (banks k) (Shape.dstOK (shape k) (banks k)) j v) * 8 ^ n
      = ((∑ v, cnt (shape k) (banks k) (Shape.dstOK (shape k) (banks k)) j v) * 2 ^ n) * 4 ^ n := by
        rw [h8]; ring
    _ ≤ (Bk k j * Wl * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (n - Shape.target n s)) * 4 ^ n := by
        rw [h]; exact Nat.mul_le_mul_right _ hle
    _ = Bk k j * Wl * (4 ^ n * ∑ s ∈ range (n + 1), 4 ^ s * n.choose (n - Shape.target n s)) := by ring
    _ ≤ Bk k j * Wl * (6 * 17 ^ n) := Nat.mul_le_mul_left _ hst'
    _ = _ := by ring

/-- `|level ok (i+1)| · 8^{S_i} ≤ W · Π_{j ≤ i} 6 Bk_j · 17^{S_i}`. -/
theorem level_mul_le (k i : ℕ) (u : ℕ → ℕ → ℕ) (ok : ℕ → BState → (shape k).Label → Bool)
    (hok : ∀ j c v, ok j c v = (Shape.redCount (shape k) (banks k) j c v == u j c.1))
    (hblock : ∀ j, (∑ v, cnt (shape k) (banks k) ok j v) * 8 ^ (shape k).size j ≤
      6 * Bk k j * 17 ^ (shape k).size j * Fintype.card (shape k).Label) :
    ((shape k).level (banks k) ok (i + 1)).length * 8 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤
      Fintype.card (shape k).Label * (∏ j ∈ range (i + 1), 6 * Bk k j) *
        17 ^ (∑ j ∈ range (i + 1), (shape k).size j) := by
  set Wl := Fintype.card (shape k).Label
  have hW : 0 < Wl := Fintype.card_pos
  have hind := Multiscale.CountingLabels.prod_indep (shape k) (cnt (shape k) (banks k) ok)
    (fun j v w h => Multiscale.CountingLabels.cnt_local (shape k) (banks k) u ok hok j v w h) (i + 1)
  rw [← Multiscale.CountingLabels.level_length_eq] at hind
  set N := ((shape k).level (banks k) ok (i + 1)).length
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hW (i + 1))
  rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum]
  calc (N * ∏ j ∈ range (i + 1), 8 ^ (shape k).size j) * Wl ^ (i + 1)
      = (N * Wl ^ (i + 1)) * ∏ j ∈ range (i + 1), 8 ^ (shape k).size j := by ring
    _ = Wl * ∏ j ∈ range (i + 1), ((∑ v, cnt (shape k) (banks k) ok j v) * 8 ^ (shape k).size j) := by
        rw [hind, prod_mul_distrib]; ring
    _ ≤ Wl * ∏ j ∈ range (i + 1), (6 * Bk k j * 17 ^ (shape k).size j * Wl) := by
        apply Nat.mul_le_mul_left
        exact prod_le_prod' fun j _ => hblock j
    _ = ((Wl * ∏ j ∈ range (i + 1), (6 * Bk k j)) * ∏ j ∈ range (i + 1), 17 ^ (shape k).size j) *
          Wl ^ (i + 1) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range]; ring

theorem prefix_eq (k i : ℕ) (hi : i < d k) :
    ∑ j ∈ range (i + 1), (shape k).size j = Multiscale.Policy.prefixSize (L k) (d k) i := by
  unfold Multiscale.Policy.prefixSize
  apply sum_congr rfl
  intro j hj
  exact size_eq k j (by have := mem_range.mp hj; omega)

/-- The policy inequality `2^{r_i} 17^{2 S_i} ≤ 4^β 8^{2 S_i}`. -/
theorem bitsAt_spec (k i : ℕ) (hi : i < d k) :
    2 ^ Policy.bits k i * 17 ^ (2 * Multiscale.Policy.prefixSize (L k) (d k) i) ≤
      2 ^ (2 * beta k) * 8 ^ (2 * Multiscale.Policy.prefixSize (L k) (d k) i) := by
  rw [Policy.prefixSize_eq]
  exact Policy.bits_spec k i hi

theorem Ab_succ_le (k i : ℕ) :
    2 * (∑ p ∈ (shape k).block i, (2 ^ (shape k).r p - 1)) + 1 ≤
      (2 * (shape k).size i + 1) * 2 ^ Policy.bits k i := by
  rw [sum_congr rfl (fun p hp => by rw [r_of_block k i p hp]), sum_const, smul_eq_mul]
  change 2 * ((shape k).size i * _) + 1 ≤ _
  have : 1 ≤ 2 ^ Policy.bits k i := Nat.one_le_two_pow
  rw [Nat.mul_sub, mul_one,
    show (2 * (shape k).size i + 1) * 2 ^ Policy.bits k i =
      2 * ((shape k).size i * 2 ^ Policy.bits k i) +
        2 ^ Policy.bits k i by ring]
  omega

/-- `P = L + 2β + 4` (`Cube.Policy.poly`). -/
abbrev Pn (k : ℕ) : ℕ := Policy.poly k

theorem Pn_eq (k : ℕ) : Pn k = L k + 2 * beta k + 4 := rfl

theorem Pn_ge (k : ℕ) : 4 ≤ Pn k := by rw [Pn_eq]; omega

theorem size_le_L (k j : ℕ) : (shape k).size j ≤ L k := by
  unfold Shape.size
  exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin]; rfl)

theorem six_Bk_le (k j : ℕ) : 6 * Bk k j ≤ Pn k ^ 7 := by
  have hA : ∑ p ∈ (shape k).block j, (shape k).r p ≤ L k * (2 * beta k) :=
    (sum_le_sum_of_subset (subset_univ _)).trans (labelBits_le k)
  have hn := size_le_L k j
  unfold Bk
  rw [Pn_eq]
  set n := (shape k).size j
  set A := ∑ p ∈ (shape k).block j, (shape k).r p
  set P := L k + 2 * beta k + 4
  have hP4 : 4 ≤ P := by omega
  have h1 : A + 2 ≤ P ^ 2 := by
    have hm := Nat.mul_le_mul (show L k + 2 ≤ P by omega) (show 2 * beta k + 2 ≤ P by omega)
    have : L k * (2 * beta k) + 2 ≤ (L k + 2) * (2 * beta k + 2) := by nlinarith
    rw [pow_two]; omega
  have h2 : (n + 1) * (2 * n + 1) + 1 ≤ P ^ 3 := by
    have : n + 1 ≤ P := by omega
    have : 2 * n + 1 ≤ 2 * P := by omega
    have : (n + 1) * (2 * n + 1) + 1 ≤ P * (2 * P) + 1 := by nlinarith
    nlinarith
  have h6 : 6 ≤ P ^ 2 := by nlinarith
  calc 6 * ((A + 2) * ((n + 1) * (2 * n + 1) + 1)) ≤ P ^ 2 * (P ^ 2 * P ^ 3) :=
        Nat.mul_le_mul h6 (Nat.mul_le_mul h1 h2)
    _ = P ^ 7 := by ring

/-- The squared level bound in natural numbers (weight form). -/
theorem level_sq_le (k i : ℕ) (hi : i < d k) (N : ℕ)
    (hN : N * 8 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤
      Fintype.card (shape k).Label * (∏ j ∈ range (i + 1), 6 * Bk k j) *
        17 ^ (∑ j ∈ range (i + 1), (shape k).size j)) :
    N ^ 2 * (2 * (∑ p ∈ (shape k).block i, (2 ^ (shape k).r p - 1)) + 1) ≤
      (W k * Pn k ^ (7 * (i + 1) + 1) * 2 ^ beta k) ^ 2 := by
  rw [prefix_eq k i hi] at hN
  set S := Multiscale.Policy.prefixSize (L k) (d k) i
  set M := ∏ j ∈ range (i + 1), 6 * Bk k j
  have hWl : Fintype.card (shape k).Label = W k := Multiscale.CountingLabels.card_label _
  rw [hWl] at hN
  have hM : M ≤ Pn k ^ (7 * (i + 1)) := by
    calc M ≤ ∏ _j ∈ range (i + 1), Pn k ^ 7 := prod_le_prod' fun j _ => six_Bk_le k j
      _ = _ := by rw [prod_const, card_range, ← pow_mul]
  have hA := Ab_succ_le k i
  have hb := bitsAt_spec k i hi
  have hn : 2 * (shape k).size i + 1 ≤ Pn k ^ 2 := by
    have := size_le_L k i; rw [Pn_eq, pow_two]; nlinarith
  set Ab1 := 2 * (∑ p ∈ (shape k).block i, (2 ^ (shape k).r p - 1)) + 1
  set r := Policy.bits k i
  have hsq : (N * 8 ^ S) ^ 2 ≤ (W k * M * 17 ^ S) ^ 2 := Nat.pow_le_pow_left hN 2
  have key : N ^ 2 * Ab1 * 8 ^ (2 * S) ≤
      (W k * M) ^ 2 * (2 * (shape k).size i + 1) * 2 ^ (2 * beta k) * 8 ^ (2 * S) := by
    calc N ^ 2 * Ab1 * 8 ^ (2 * S) = (N * 8 ^ S) ^ 2 * Ab1 := by rw [pow_mul']; ring
      _ ≤ (W k * M * 17 ^ S) ^ 2 * ((2 * (shape k).size i + 1) * 2 ^ r) := Nat.mul_le_mul hsq hA
      _ = (W k * M) ^ 2 * (2 * (shape k).size i + 1) * (2 ^ r * 17 ^ (2 * S)) := by
          rw [pow_mul' 17]; ring
      _ ≤ (W k * M) ^ 2 * (2 * (shape k).size i + 1) * (2 ^ (2 * beta k) * 8 ^ (2 * S)) :=
          Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have key2 := Nat.le_of_mul_le_mul_right key (by positivity)
  calc N ^ 2 * Ab1 ≤ (W k * M) ^ 2 * (2 * (shape k).size i + 1) * 2 ^ (2 * beta k) := key2
    _ ≤ (W k * Pn k ^ (7 * (i + 1))) ^ 2 * Pn k ^ 2 * 2 ^ (2 * beta k) := by
        gcongr
    _ = _ := by rw [pow_mul']; ring

/-- The source and destination level counts. -/
theorem level_src_mul (k i : ℕ) :
    ((shape k).level (banks k) (Shape.srcOK (shape k) (banks k)) (i + 1)).length *
        8 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤
      Fintype.card (shape k).Label * (∏ j ∈ range (i + 1), 6 * Bk k j) *
        17 ^ (∑ j ∈ range (i + 1), (shape k).size j) :=
  level_mul_le k i (fun j s => s + Shape.target ((shape k).size j) s)
    (Shape.srcOK (shape k) (banks k)) (fun j c v => rfl) (block_sum_src k)

theorem level_dst_mul (k i : ℕ) :
    ((shape k).level (banks k) (Shape.dstOK (shape k) (banks k)) (i + 1)).length *
        8 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤
      Fintype.card (shape k).Label * (∏ j ∈ range (i + 1), 6 * Bk k j) *
        17 ^ (∑ j ∈ range (i + 1), (shape k).size j) :=
  level_mul_le k i (fun j s => Shape.target ((shape k).size j) s)
    (Shape.dstOK (shape k) (banks k)) (fun j c v => rfl) (block_sum_dst k)

theorem sum_size_le (k i : ℕ) : ∑ j ∈ range (i + 1), (shape k).size j ≤ L k := by
  rcases Nat.lt_or_ge i (d k) with hi | hi
  · rw [prefix_eq k i hi]
    unfold Multiscale.Policy.prefixSize
    calc ∑ j ∈ range (i + 1), Multiscale.Policy.blockSize (L k) (d k) j
        ≤ ∑ j ∈ range (d k), Multiscale.Policy.blockSize (L k) (d k) j :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
      _ = L k := Multiscale.WidthPlan.sum_blockSize _ _ (d_pos k)
  · have hsub : ∑ j ∈ range (i + 1), (shape k).size j = ∑ j ∈ range (d k), (shape k).size j := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
      intro j hj hj'
      simp only [mem_range, not_lt] at hj hj'
      unfold Shape.size Shape.block
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have := (shape k).blk_lt p
      change (shape k).blk p = j at hp
      have : (shape k).d = d k := rfl
      omega
    rw [hsub]
    have : ∑ j ∈ range (d k), (shape k).size j = (shape k).L :=
      Multiscale.InputsWidth.sum_size (shape k)
    rw [this]; rfl

/-- Crude level bound (work form): `|level ok (i+1)| ≤ W · P^(7(i+1)) · 17^L`. -/
theorem level_succ_le (k i : ℕ) (ok : ℕ → BState → (shape k).Label → Bool)
    (hN : ((shape k).level (banks k) ok (i + 1)).length * 8 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤
      Fintype.card (shape k).Label * (∏ j ∈ range (i + 1), 6 * Bk k j) *
        17 ^ (∑ j ∈ range (i + 1), (shape k).size j)) :
    ((shape k).level (banks k) ok (i + 1)).length ≤ W k * Pn k ^ (7 * (i + 1)) * 17 ^ L k := by
  have hWl : Fintype.card (shape k).Label = W k := Multiscale.CountingLabels.card_label _
  rw [hWl] at hN
  have hM : ∏ j ∈ range (i + 1), 6 * Bk k j ≤ Pn k ^ (7 * (i + 1)) := by
    calc ∏ j ∈ range (i + 1), 6 * Bk k j ≤ ∏ _j ∈ range (i + 1), Pn k ^ 7 :=
          prod_le_prod' fun j _ => six_Bk_le k j
      _ = _ := by rw [prod_const, card_range, ← pow_mul]
  have h8 : 1 ≤ 8 ^ (∑ j ∈ range (i + 1), (shape k).size j) := Nat.one_le_pow _ _ (by norm_num)
  have h17 : 17 ^ (∑ j ∈ range (i + 1), (shape k).size j) ≤ 17 ^ L k :=
    Nat.pow_le_pow_right (by norm_num) (sum_size_le k i)
  calc ((shape k).level (banks k) ok (i + 1)).length
      ≤ ((shape k).level (banks k) ok (i + 1)).length * 8 ^ (∑ j ∈ range (i + 1), (shape k).size j) :=
        Nat.le_mul_of_pos_right _ h8
    _ ≤ _ := hN
    _ ≤ W k * Pn k ^ (7 * (i + 1)) * 17 ^ L k := by gcongr

theorem level_zero (k : ℕ) (ok : ℕ → BState → (shape k).Label → Bool) :
    ((shape k).level (banks k) ok 0).length = W k := by
  simp only [Shape.level, List.length_map]
  exact (shape k).labels_length

/-- Every source/destination level up to `d` has at most `W · P^(7d) · 17^L` nodes. -/
theorem level_le (k j : ℕ) (hj : j ≤ d k) (src : Bool) :
    ((shape k).level (banks k) (if src then Shape.srcOK (shape k) (banks k) else
      Shape.dstOK (shape k) (banks k)) j).length ≤ W k * Pn k ^ (7 * d k) * 17 ^ L k := by
  have hP : 1 ≤ Pn k := by have := Pn_ge k; omega
  rcases j with _ | i
  · rw [level_zero]
    have : 1 ≤ Pn k ^ (7 * d k) * 17 ^ L k :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  · have h : ((shape k).level (banks k) (if src then Shape.srcOK (shape k) (banks k) else
        Shape.dstOK (shape k) (banks k)) (i + 1)).length ≤ W k * Pn k ^ (7 * (i + 1)) * 17 ^ L k := by
      cases src
      · exact level_succ_le k i _ (level_dst_mul k i)
      · exact level_succ_le k i _ (level_src_mul k i)
    refine h.trans ?_
    have : Pn k ^ (7 * (i + 1)) ≤ Pn k ^ (7 * d k) := Nat.pow_le_pow_right hP (by omega)
    gcongr

/-! ## The free volume -/

theorem block_inter_sum (k : ℕ) (D : Finset (Fin (shape k).L)) :
    ∑ i : Fin (shape k).d, (D ∩ (shape k).block i).card = D.card := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (D ∩ (shape k).block i).card),
    card_eq_sum_card_fiberwise (f := (shape k).blk) (t := range (shape k).d)
      (fun p _ => mem_range.mpr ((shape k).blk_lt p))]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ext p
  simp [Shape.block]

theorem forms_le (k i s : ℕ) :
    ((banks k).forms i s).length ≤ 2 ^ s * Pn k ^ 2 := by
  have h1 := (shape k).greedyBanks_forms_length i s
  have hA : ∑ p ∈ (shape k).block i, (shape k).r p ≤ L k * (2 * beta k) :=
    (sum_le_sum_of_subset (subset_univ _)).trans (labelBits_le k)
  have hP : ∑ p ∈ (shape k).block i, (shape k).r p + 2 ≤ Pn k ^ 2 := by
    rw [Pn_eq]
    have : L k * (2 * beta k) + 2 ≤ (L k + 2 * beta k + 4) ^ 2 := by nlinarith
    omega
  have hs : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  calc ((banks k).forms i s).length ≤ 2 ^ s * (∑ p ∈ (shape k).block i, (shape k).r p + 1) + 1 := h1
    _ ≤ 2 ^ s * (∑ p ∈ (shape k).block i, (shape k).r p + 2) := by nlinarith
    _ ≤ 2 ^ s * Pn k ^ 2 := Nat.mul_le_mul_left _ hP

/-- The free volume of the cube plan, `Σ_σ 2^(ell σ)` over the realized keys. -/
noncomputable def FV (k : ℕ) : ℕ := Multiscale.InputsWeight.freeVol (banks k)

/-- **Free volume over a filter.** If every realized key's difference set satisfies `G` (with
the selector: the survivors), then `FV ≤ W · P^(2d) · Σ_{D ∈ G} 2^|D|`. -/
theorem FV_le_nat_on (k : ℕ) (G : Finset (Fin (shape k).L) → Prop) [DecidablePred G]
    (hG : ∀ σ ∈ (shape k).keyList (banks k), G σ.D) :
    FV k ≤ W k * Pn k ^ (2 * d k) * ∑ D ∈ (univ : Finset (Finset (Fin (shape k).L))).filter G,
      2 ^ D.card := by
  have h := Multiscale.FreeVolume.freeVol_le_on (banks k) G hG
  have hD : ∀ D : Finset (Fin (shape k).L),
      ∏ i : Fin (shape k).d, ((banks k).forms i (D ∩ (shape k).block i).card).length ≤
        2 ^ D.card * Pn k ^ (2 * d k) := by
    intro D
    calc ∏ i : Fin (shape k).d, ((banks k).forms i (D ∩ (shape k).block i).card).length
        ≤ ∏ i : Fin (shape k).d, (2 ^ (D ∩ (shape k).block i).card * Pn k ^ 2) :=
          prod_le_prod' fun i _ => forms_le k i _
      _ = 2 ^ D.card * Pn k ^ (2 * d k) := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum, block_inter_sum, prod_const, card_univ,
            Fintype.card_fin, ← pow_mul]
          congr 2
  unfold FV
  calc Multiscale.InputsWeight.freeVol (banks k)
      ≤ 2 ^ (shape k).labelBits * ∑ D ∈ (univ : Finset (Finset (Fin (shape k).L))).filter G,
          ∏ i : Fin (shape k).d, ((banks k).forms i (D ∩ (shape k).block i).card).length := h
    _ ≤ 2 ^ (shape k).labelBits * ∑ D ∈ (univ : Finset (Finset (Fin (shape k).L))).filter G,
          2 ^ D.card * Pn k ^ (2 * d k) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun D _ => hD D)
    _ = W k * Pn k ^ (2 * d k) * ∑ D ∈ (univ : Finset (Finset (Fin (shape k).L))).filter G,
          2 ^ D.card := by
        rw [← sum_mul]; unfold W labelBits; ring

theorem sum_two_pow_card (k : ℕ) : ∑ D : Finset (Fin (shape k).L), 2 ^ D.card = 3 ^ L k := by
  have := Finset.sum_pow_mul_eq_add_pow (2 : ℕ) 1 (univ : Finset (Fin (shape k).L))
  simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at this
  rw [this]; rfl

theorem FV_le_nat (k : ℕ) : FV k ≤ W k * Pn k ^ (2 * d k) * 3 ^ L k := by
  have h := FV_le_nat_on k (fun _ => True) (fun _ _ => trivial)
  rwa [filter_true_of_mem (fun _ _ => trivial), sum_two_pow_card] at h

/-- **The σ-dependent free-volume step.** A survivor bound `Σ_{D ∈ G} 2^|D| ≤ P^d · 2^β` over a
filter containing the realized keys gives `FV ≤ W · P^(3d) · 2^β`. -/
theorem FV_le_of_surv (k : ℕ) (G : Finset (Fin (shape k).L) → Prop) [DecidablePred G]
    (hG : ∀ σ ∈ (shape k).keyList (banks k), G σ.D)
    (hS : ∑ D ∈ (univ : Finset (Finset (Fin (shape k).L))).filter G, 2 ^ D.card ≤
      Pn k ^ d k * 2 ^ beta k) :
    FV k ≤ W k * Pn k ^ (3 * d k) * 2 ^ beta k := by
  refine (FV_le_nat_on k G hG).trans ?_
  calc W k * Pn k ^ (2 * d k) * ∑ D ∈ (univ : Finset (Finset (Fin (shape k).L))).filter G,
        2 ^ D.card
      ≤ W k * Pn k ^ (2 * d k) * (Pn k ^ d k * 2 ^ beta k) := Nat.mul_le_mul_left _ hS
    _ = W k * Pn k ^ (3 * d k) * 2 ^ beta k := by ring

/-! ## Survivors by type (the `σ > 0` survivor bound) -/

/-- The cube blocks all have `n₀` positions. -/
theorem block_card_eq (k : ℕ) (i : Fin (shape k).d) : ((shape k).block i).card = Policy.n0 k := by
  have h := size_eq k i i.isLt
  rw [Policy.blockSize_eq] at h
  exact h

/-- **Survivor bound from the type masses.** If every type passing `G` has binomial mass
`Π_i C(n₀,h_i) 2^(h_i) ≤ τ · 3^L` and the length test gives `3^L · τ ≤ 2^β`, then
`Σ_{D : G(type D)} 2^|D| ≤ P^d · 2^β` (`(n₀+1)^d ≤ P^d`). With `τ = 2^(−σL)` the length
test is `SelectorPolicy.three_pow_le_budget`. -/
theorem surv_sum_le_of_mass (k : ℕ) (G : (Fin (shape k).d → ℕ) → Prop) [DecidablePred G]
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hmass : ∀ h : Fin (shape k).d → ℕ, G h →
      ((∏ i, ((Policy.n0 k).choose (h i) * 2 ^ (h i)) : ℕ) : ℝ) ≤ τ * 3 ^ L k)
    (hlen : (3 : ℝ) ^ L k * τ ≤ 2 ^ beta k) :
    ∑ D ∈ (univ : Finset (Finset (Fin (shape k).L))).filter (fun D => G ((shape k).dtype D)),
      2 ^ D.card ≤ Pn k ^ d k * 2 ^ beta k := by
  have hL : (shape k).d * Policy.n0 k = L k := by
    have := Policy.sum_blockSize k
    rw [Finset.sum_congr rfl fun j _ => Policy.blockSize_eq k j, sum_const, card_range,
      smul_eq_mul] at this
    exact this
  have h := (shape k).survivor_count_le (block_card_eq k) G hτ (by rw [hL]; exact hmass)
  rw [hL] at h
  have hn : Policy.n0 k + 1 ≤ Pn k := by
    have h1 : Policy.n0 k ≤ L k := by
      have := Policy.sum_blockSize k
      rw [Finset.sum_congr rfl fun j _ => Policy.blockSize_eq k j, sum_const, card_range,
        smul_eq_mul] at this
      have hd := d_pos k
      nlinarith
    rw [Pn_eq]; omega
  have hP : (((Policy.n0 k + 1 : ℕ) : ℝ)) ^ (shape k).d ≤ (Pn k : ℝ) ^ d k := by
    have : (((Policy.n0 k + 1 : ℕ) : ℝ)) ≤ (Pn k : ℝ) := by exact_mod_cast hn
    exact pow_le_pow_left₀ (by positivity) this _
  have hR : ((∑ D ∈ (univ : Finset (Finset (Fin (shape k).L))).filter
      (fun D => G ((shape k).dtype D)), 2 ^ D.card : ℕ) : ℝ) ≤ (Pn k : ℝ) ^ d k * 2 ^ beta k :=
    h.trans (mul_le_mul hP hlen (by positivity) (by positivity))
  exact_mod_cast hR

theorem shape_d_le (k : ℕ) : (shape k).d ≤ (shape k).L := Policy.d_le_L k

/-! ## The survivor bound of the policy -/

/-- From the threshold `k₀` on, the shape keeps exactly the sets whose block type is not heavy. -/
theorem filter_surv_eq (k : ℕ) (hk : SelectorCore.k₀ ≤ k) :
    (univ : Finset (Finset (Fin (shape k).L))).filter (fun D => (shape k).surv D = true) =
      univ.filter fun D => ¬ Selector.SurvivorTest.Heavy Policy.S₀.P.θn Policy.S₀.P.θd
        (Policy.n0 k) ((shape k).dtype D) := by
  refine Finset.filter_congr fun D _ => ?_
  rw [WidthPlan.surv_eq, if_pos hk]
  simp

/-- **The survivor bound at the policy's length shift** `σ = θn/θd` (from `k₀` on): a light type
has mass `≤ 2^(−σL)·3^L` (`SurvivorTest.light_mass`), and the planner's length test gives
`3^L·2^(−σL) ≤ 2^β` (`SelectorPolicy.three_pow_le_budget`). -/
theorem surv_sum_le (k : ℕ) (hk : SelectorCore.k₀ ≤ k) :
    ∑ D ∈ (univ : Finset (Finset (Fin (shape k).L))).filter (fun D => (shape k).surv D = true),
      2 ^ D.card ≤ Pn k ^ d k * 2 ^ beta k := by
  classical
  rw [filter_surv_eq k hk]
  set τ : ℝ := (2 : ℝ) ^ (-((Policy.S₀.P.θn : ℝ) / Policy.S₀.P.θd * L k)) with hτ
  refine surv_sum_le_of_mass k (fun h => ¬ Selector.SurvivorTest.Heavy Policy.S₀.P.θn
    Policy.S₀.P.θd (Policy.n0 k) h) (τ := τ) (by positivity) (fun h hG => ?_) ?_
  · by_cases hh : ∀ i, h i ≤ Policy.n0 k
    · have := Selector.SurvivorTest.light_mass Policy.S₀.P.θn Policy.S₀.P.θd (Policy.n0 k)
        Policy.S₀.P.hθd h hh hG
      have hL : ((shape k).d * Policy.n0 k : ℕ) = L k := (Policy.L_eq k).symm
      rw [hL] at this
      exact this
    · push_neg at hh
      obtain ⟨i, hi⟩ := hh
      have h0 : (∏ i, ((Policy.n0 k).choose (h i) * 2 ^ (h i)) : ℕ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi, zero_mul])
      rw [h0, Nat.cast_zero]
      positivity
  · have h := SelectorPolicy.three_pow_le_budget Policy.S₀ k
    rw [Real.rpow_natCast] at h
    exact h

/-- `FV ≤ W · P^(3d) · 2^β` from the threshold `k₀` on (the realized keys survive,
`Multiscale.Shape.mem_keyList_surv`). -/
theorem FV_le_surv (k : ℕ) (hk : SelectorCore.k₀ ≤ k) :
    FV k ≤ W k * Pn k ^ (3 * d k) * 2 ^ beta k :=
  FV_le_of_surv k (fun D => (shape k).surv D = true)
    (fun σ hσ => Multiscale.Shape.mem_keyList_surv (banks k) σ hσ) (surv_sum_le k hk)

end Cube.CountingLabels
