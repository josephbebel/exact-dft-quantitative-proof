import Submission.Cube.Policy
import Submission.Cube.SurvivorWord
import Submission.Multiscale.SelectorBridge
import Submission.Multiscale.SelectorBand
import Submission.Selector.Weights
import Submission.Selector.SolveCost
set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # The selector weight of the cube policy (shape independent part)

This file collects the pure selector data of the cube at width `k`; it only depends on
`Cube.Policy`, so the concrete shape `Cube.WidthPlan.shape` can be built on it.

At width `k` the selector runs on `d = d k` blocks of `n₀ = 2^j − 1` positions
(`j = Planner.j`), with the planner's weights `w_i = r_i / (2β)` (`wv`, `r_i = rw k i`), the
band `2δL` (`δ = δn/δd`, `bandR`) and the base weight `x₀ = x0 (rw k) n₀`:

* `eqv k : Fin L ≃ Fin d × Fin n₀`, `p ↦ (d − 1 − p / n₀, p % n₀)` (reversed blocks);
* `xcut k = Selector.Solve.cutWeight θn θd j (wv k) (bandR k) x₀` (the computed weight);
* `xsel k₀ k`: `xcut k` from `k₀` on, `x₀` below; `survSel k₀ k`: the survivor test
  `¬Heavy` from `k₀` on, `true` below.

For every `k₀`, `k`: `xsel_compl` (complementary on the box) and `xsel_support`
(`xsel u ≠ 0 → 2ω(u) ≤ ω(n) + Policy.band k`).

`CancelAt k₀` (odd non-survivors cancel at every width) and `PivotAt k₀` (every pivot of the
Gram elimination is nonzero from `k₀` on): `exists_good` gives some `k₀` with both, under
`EntropyStatement` and the numeric side conditions of `Planner.weights_eventually` /
`Planner.band_eventually`; `exists_good_zero` gives `k₀ = 0` when `θn = 0` (nothing is heavy,
no rows). -/

namespace Cube.SelectorCore
variable [Cube.Policy.Cfg]
open Finset Filter
open Multiscale Multiscale.SelectorSplit Multiscale.SelectorBand
open Cube.Policy (L d n0)

noncomputable section

/-! ## Positions as (reversed block, offset) -/

/-- Positions as (reversed block, offset). -/
def eqv (k : ℕ) : Fin (L k) ≃ Fin (d k) × Fin (n0 k) :=
  (finCongr (Policy.L_eq k)).trans
    (finProdFinEquiv.symm.trans (Fin.revPerm.prodCongr (Equiv.refl _)))

theorem eqv_apply (k : ℕ) (p : Fin (L k)) :
    eqv k p = (Fin.rev (Fin.divNat (finCongr (Policy.L_eq k) p)),
      Fin.modNat (finCongr (Policy.L_eq k) p)) := rfl

theorem eqv_fst (k : ℕ) (p : Fin (L k)) :
    ((eqv k p).1 : ℕ) = d k - 1 - p.val / n0 k := by
  rw [eqv_apply, Fin.val_rev, Fin.coe_divNat]
  change d k - (p.val / n0 k + 1) = _
  omega

theorem eqv_snd (k : ℕ) (p : Fin (L k)) : ((eqv k p).2 : ℕ) = p.val % n0 k := by
  rw [eqv_apply, Fin.coe_modNat]
  rfl

/-- Selector block weights: selector block `i` is policy block `d − 1 − i`, with `bits_{d−1−i}`
coordinate bits. -/
def rw (k : ℕ) (i : Fin (d k)) : ℕ := Policy.bits k (Fin.rev i)

/-! ## The selector data -/

/-- The planner parameters of the cube policy. -/
abbrev P : Selector.Planner.Params := Policy.S₀.P

/-- `j` with `n₀ = 2^j − 1`. -/
def jk (k : ℕ) : ℕ := Selector.Planner.j P (Policy.beta k)

theorem n0_eq (k : ℕ) : Policy.n0 k = 2 ^ jk k - 1 := rfl

theorem jk_pos (k : ℕ) : 1 ≤ jk k := by
  have h := Policy.n0_pos k
  rw [n0_eq] at h
  by_contra hj
  rw [show jk k = 0 by omega] at h
  simp at h

theorem beta_pos (k : ℕ) : 0 < Policy.beta k :=
  lt_of_lt_of_le (Policy.L_pos k) (Policy.L_le_beta k)

/-- The planner's weights `w_i = bits_(d−1−i) / (2β)` on the selector's blocks. -/
def wv (k : ℕ) : Fin (d k) → ℝ := fun i => Selector.Planner.w P (Policy.beta k) i.val

theorem wv_eq (k : ℕ) : wv k = fun i => (rw k i : ℝ) / (2 * Policy.beta k) := by
  funext i
  simp only [wv, Selector.Planner.w, rw]
  congr 3
  rw [Fin.val_rev]
  change Policy.d k - 1 - i.val = Policy.d k - (i.val + 1)
  omega

/-- The band `2 δ L`, `δ = δn/δd`. -/
def bandR (k : ℕ) : ℝ := 2 * ((Policy.S₀.δn : ℝ) / Policy.S₀.δd) * Policy.L k

/-- The base weight on selector types. -/
def x0k (k : ℕ) : (Fin (d k) → ℕ) → ℚ := x0 (rw k) (Policy.n0 k)

/-- **The computed weight** (`Selector.Solve.cutWeight`). -/
def xcut (k : ℕ) : (Fin (d k) → ℕ) → ℚ :=
  Selector.Solve.cutWeight Policy.S₀.P.θn Policy.S₀.P.θd (jk k) (wv k) (bandR k) (x0k k)

/-- **The selector weight**: `xcut` from `k₀` on, `x₀` below. -/
def xsel (k₀ k : ℕ) : (Fin (d k) → ℕ) → ℚ := if k₀ ≤ k then xcut k else x0k k

/-- **The survivor test**: `¬Heavy` from `k₀` on, `true` below. -/
def survSel (k₀ k : ℕ) (u : Fin (d k) → ℕ) : Bool :=
  if k₀ ≤ k then !decide (Selector.SurvivorTest.Heavy Policy.S₀.P.θn Policy.S₀.P.θd
    (Policy.n0 k) u) else true

/-! ## The integer band -/

theorem band_eq (k : ℕ) :
    bandBits Policy.S₀.δn Policy.S₀.δd (Policy.L k * Policy.beta k) = Policy.band k := by
  unfold bandBits Policy.band
  congr 1
  ring

theorem mem_band_iff (k : ℕ) (u : Fin (d k) → ℕ) (hu : ∀ i, u i ≤ Policy.n0 k) :
    u ∈ Selector.weightedBand (d k) (Policy.n0 k) (wv k) (bandR k) ↔
      bandN (rw k) (Policy.n0 k) Policy.S₀.δn Policy.S₀.δd (Policy.L k * Policy.beta k) u := by
  rw [wv_eq]
  exact mem_weightedBand_iff (rw k) (Policy.n0 k) Policy.S₀.δn Policy.S₀.δd (Policy.L k)
    (Policy.beta k) (beta_pos k) Policy.S₀.hδd u hu

/-- **The columns are the box filtered by the integer band word.** -/
theorem bandCols_cube (k : ℕ) :
    Selector.Solve.bandCols (Policy.n0 k) (wv k) (bandR k) =
      (Selector.Solve.boxList (d k) (Policy.n0 k)).filter fun u =>
        decide (bandN (rw k) (Policy.n0 k) Policy.S₀.δn Policy.S₀.δd
          (Policy.L k * Policy.beta k) u) := by
  rw [wv_eq]
  exact bandCols_eq (rw k) (Policy.n0 k) Policy.S₀.δn Policy.S₀.δd (Policy.L k) (Policy.beta k)
    (beta_pos k) Policy.S₀.hδd

/-! ## Unconditional properties -/

theorem xcut_eq (k : ℕ) (u : Fin (d k) → ℕ) :
    xcut k u = if u ∈ Selector.Solve.bandCols (Policy.n0 k) (wv k) (bandR k) then
      x0k k u + (Selector.Solve.colVal (Selector.Solve.bandCols (Policy.n0 k) (wv k) (bandR k))
          (Selector.Solve.coef0 (Policy.n0 k) (Selector.massOrd (Policy.n0 k))
            (Selector.Solve.cutRows Policy.S₀.P.θn Policy.S₀.P.θd (Policy.n0 k))
            (Selector.Solve.bandCols (Policy.n0 k) (wv k) (bandR k)) (x0k k)) u -
        Selector.Solve.colVal (Selector.Solve.bandCols (Policy.n0 k) (wv k) (bandR k))
          (Selector.Solve.coef0 (Policy.n0 k) (Selector.massOrd (Policy.n0 k))
            (Selector.Solve.cutRows Policy.S₀.P.θn Policy.S₀.P.θd (Policy.n0 k))
            (Selector.Solve.bandCols (Policy.n0 k) (wv k) (bandR k)) (x0k k))
          (Selector.compl (Policy.n0 k) u)) / 2
    else x0k k u := rfl

/-- Off the band the computed weight is `x₀`. -/
theorem xcut_off (k : ℕ) (u : Fin (d k) → ℕ)
    (hu : u ∉ Selector.weightedBand (d k) (Policy.n0 k) (wv k) (bandR k)) :
    xcut k u = x0k k u := by
  rw [xcut_eq, if_neg (fun h => hu (Selector.Solve.mem_bandCols.1 h))]

theorem compl_compl (k : ℕ) (u : Fin (d k) → ℕ) (hu : u ∈ Selector.box (d k) (Policy.n0 k)) :
    Selector.compl (Policy.n0 k) (Selector.compl (Policy.n0 k) u) = u := by
  funext i
  have := Selector.mem_box.1 hu i
  simp only [Selector.compl]
  omega

/-- The computed weight keeps the complementary sums of `x₀`. -/
theorem xcut_compl (k : ℕ) (u : Fin (d k) → ℕ) (hu : u ∈ Selector.box (d k) (Policy.n0 k)) :
    xcut k u + xcut k (Selector.compl (Policy.n0 k) u) =
      x0k k u + x0k k (Selector.compl (Policy.n0 k) u) := by
  have hcc := compl_compl k u hu
  set Bl := Selector.Solve.bandCols (Policy.n0 k) (wv k) (bandR k) with hBl
  have hsymm : ∀ v, v ∈ Bl → Selector.compl (Policy.n0 k) v ∈ Bl := fun v hv =>
    Selector.Solve.mem_bandCols.2 (Selector.weightedBand_symm v (Selector.Solve.mem_bandCols.1 hv))
  rw [xcut_eq, xcut_eq, ← hBl]
  by_cases h : u ∈ Bl
  · have hc := hsymm u h
    rw [if_pos h, if_pos hc, hcc]
    ring
  · have hc : Selector.compl (Policy.n0 k) u ∉ Bl := fun hc => h (hcc ▸ hsymm _ hc)
    rw [if_neg h, if_neg hc]

theorem x0k_compl (k : ℕ) (u : Fin (d k) → ℕ) (hu : u ∈ Selector.box (d k) (Policy.n0 k)) :
    x0k k u + x0k k (Selector.compl (Policy.n0 k) u) = 1 :=
  x0_compl (rw k) (Policy.n0 k) u hu

/-- **`xsel` is complementary on the box.** -/
theorem xsel_compl (k₀ k : ℕ) (u : Fin (d k) → ℕ)
    (hu : u ∈ Selector.box (d k) (Policy.n0 k)) :
    xsel k₀ k u + xsel k₀ k (Selector.compl (Policy.n0 k) u) = 1 := by
  unfold xsel
  split_ifs
  · rw [xcut_compl k u hu, x0k_compl k u hu]
  · exact x0k_compl k u hu

theorem x0k_support (k : ℕ) (u : Fin (d k) → ℕ) (h : x0k k u ≠ 0) :
    2 * typeWeight (rw k) u ≤ typeWeight (rw k) (fun _ => Policy.n0 k) + Policy.band k :=
  (x0_support (rw k) (Policy.n0 k) u h).trans (Nat.le_add_right _ _)

theorem xcut_support (k : ℕ) (u : Fin (d k) → ℕ) (h : xcut k u ≠ 0) :
    2 * typeWeight (rw k) u ≤ typeWeight (rw k) (fun _ => Policy.n0 k) + Policy.band k := by
  by_cases hb : u ∈ Selector.weightedBand (d k) (Policy.n0 k) (wv k) (bandR k)
  · have hu := (Selector.mem_weightedBand.1 hb).1
    have := bandN_upper (rw k) (Policy.n0 k) Policy.S₀.δn Policy.S₀.δd
      (Policy.L k * Policy.beta k) Policy.S₀.hδd u ((mem_band_iff k u hu).1 hb)
    rwa [band_eq] at this
  · rw [xcut_off k u hb] at h
    exact x0k_support k u h

/-- **Band support**: `xsel u ≠ 0 → 2ω(u) ≤ ω(n) + band`. -/
theorem xsel_support (k₀ k : ℕ) (u : Fin (d k) → ℕ) (h : xsel k₀ k u ≠ 0) :
    2 * typeWeight (rw k) u ≤ typeWeight (rw k) (fun _ => Policy.n0 k) + Policy.band k := by
  unfold xsel at h
  split_ifs at h
  · exact xcut_support k u h
  · exact x0k_support k u h

/-! ## Cancellation and valid divisions at the cutoff, eventually -/

/-- The margin of `Planner.weights_eventually` for the grid `K`. -/
abbrev margin (K : ℕ) : ℝ := SelectorPolicy.selMargin Policy.S₀ K

theorem hA : 2 / (P.D : ℝ) < 1 / Selector.Planner.N' P := by
  have h := Policy.S₀.hpos
  unfold SelectorPolicy.limit at h
  have hN : 0 < Selector.Planner.N' P := lt_of_lt_of_le one_pos Policy.S₀.hN1
  have h3 : 3 ≤ P.D := Policy.S₀.hD3
  have hD : (0 : ℝ) < P.D := by exact_mod_cast (show 0 < P.D by omega)
  have h1 : 0 ≤ Real.log (17 / 8) / (2 * Selector.Planner.N' P ^ 2) := by
    have := Real.log_pos (show (1 : ℝ) < 17 / 8 by norm_num); positivity
  have h2 : (0 : ℝ) ≤ 4 * ((Policy.S₀.δn : ℝ) / Policy.S₀.δd) := by positivity
  have h3 : 2 / (P.D : ℝ) < 3 / P.D := div_lt_div_of_pos_right (by norm_num) hD
  change 0 < 1 / Selector.Planner.N' P - _ - 3 / (P.D : ℝ) - _ at h
  linarith

theorem hMN : Real.log (17 / 8) ≤ Selector.Planner.N' P := by
  have h := Policy.S₀.hMN
  have hD : (0 : ℝ) ≤ 1 / (P.D : ℝ) := by positivity
  have hM := Real.log_pos (show (1 : ℝ) < 17 / 8 by norm_num)
  nlinarith

/-- The selector hypotheses of the cube policy (`SelectorPolicy.SelHyp` at `S₀`). -/
abbrev SelHyp (K : ℕ) (aStar cutoff δE : ℝ) : Prop :=
  SelectorPolicy.SelHyp Policy.S₀ K aStar cutoff δE

/-- **Odd-heavy cancellation, eventually.** Under `SelHyp`, eventually in `k` the mask of
`xcut k` vanishes at every odd difference `E` whose normalized type mass is at least the
threshold: `Π_i 2^{|E_i|} C(n₀, |E_i|) / 3^{n₀} ≥ 2^(−(θn/θd) L)`, written as a sum of
`-log` over the blocks. `Selector.mass n h = 2^h C(n, h)` is the unnormalized mass. -/
theorem xcut_cancel_eventually {K : ℕ} {aStar cutoff δE : ℝ} (H : SelHyp K aStar cutoff δE) :
    ∀ᶠ k : ℕ in atTop, ∀ E : Fin (d k) → Finset (Fin (Policy.n0 k)),
      Odd (∑ i, (E i).card) →
      ∑ i, -Real.log ((Selector.mass (Policy.n0 k) (E i).card : ℝ) / 3 ^ (Policy.n0 k)) /
          (Policy.n0 k : ℕ) ≤ (P.θn : ℝ) / P.θd * d k * Real.log 2 →
      Selector.charMask (xcut k) E = 0 := by
  obtain ⟨hK, hKD, hE, haStar, hcut, hδE, hη, hKδ, hδ⟩ := H
  have hbt := SelectorPolicy.beta_tendsto Policy.S₀
  have hN1 := Policy.S₀.hN1
  have hD3 := Policy.S₀.hD3
  filter_upwards [hbt.eventually (Selector.Planner.weights_eventually (P := P) hN1 hD3 hA hMN K hK
      hKD hη),
    hbt.eventually (Selector.Planner.band_eventually (P := P) hN1 hD3 hA hMN K hK hδE hKδ),
    hbt.eventually (Selector.Planner.structure_eventually (P := P) hN1 hD3)] with k hw hb hs
  obtain ⟨hω0, hω1, hwη⟩ := hw
  obtain ⟨hn1, hdD, hd3, hLN, -⟩ := hs
  set β := SelectorPolicy.beta Policy.S₀ k with hβdef
  set dd := Selector.Planner.d P β with hdd
  set N := Selector.gridSize K dd with hN
  have hd' : Selector.retained K dd ≤ dd := Selector.retained_le K dd
  have hβ1 : 1 ≤ β := beta_pos k
  have hLM : (Selector.Planner.L P β : ℝ) * Real.log (17 / 8) ≤ β * Real.log 2 := by
    have h0 : (0 : ℝ) ≤ Selector.Planner.L P β := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hMN h0
    linarith
  have hw1 : ∀ i : Fin dd, |wv k i| ≤ 1 := fun i => by
    show |Selector.Planner.w P β i.val| ≤ 1
    obtain ⟨-, h0, h1⟩ := Selector.Planner.weight_affine hβ1 hLM i.2
    rw [abs_of_nonneg h0]; exact h1
  have key := Selector.Solve.cutWeight_charMask_at_cutoff (d := dd) hd' (jk k) (jk_pos k)
    P.θn P.θd P.hθd (Selector.gridLayer K _)
    (Selector.gridWeight K N (Selector.gridStart N aStar) _) (wv k) (δE * dd)
    (Selector.Planner.ω P β) (δE / 4) (bandR k) (8 * N) hω0.le hw1
    (fun i => by
      have := hwη i.val (by have := i.2; unfold Selector.retained at this; exact this)
      rw [haStar]
      exact this)
    (fun kk hkk hent => by
      have hc : ∑ i, Selector.orderEntropy (2 ^ jk k - 1) (kk i) ≤ cutoff * dd * Real.log 2 := by
        refine hent.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num)))
      exact hE dd (2 ^ jk k - 1) hdD hd3 hn1 kk hkk hc)
    (by
      have hb' := hb
      have hsum : ∑ i : Fin dd, |wv k i| = ∑ i ∈ range dd, |Selector.Planner.w P β i| :=
        Fin.sum_univ_eq_sum_range (fun i => |Selector.Planner.w P β i|) dd
      rw [hsum]
      refine le_trans (le_of_eq ?_) (hb'.trans ?_)
      · rfl
      · unfold bandR
        have hL0 : (0 : ℝ) ≤ Policy.L k := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 2)) hL0
        exact this)
    (x0k k)
  intro E hodd hm
  exact key.2.2.2 E hodd hm

/-- **Valid divisions, eventually** (the setting of `xcut_cancel_eventually`, with
`cut_pivot_complex_ne_zero` in place of the cancellation). -/
theorem pivot_eventually {K : ℕ} {aStar cutoff δE : ℝ} (H : SelHyp K aStar cutoff δE) :
    ∀ᶠ k : ℕ in atTop, ∀ j < (Selector.Solve.cutRows (d := d k) P.θn P.θd (Policy.n0 k)).length,
      Selector.Solve.pivot (fun r s =>
        ((Selector.Solve.cutGram P.θn P.θd (jk k) (wv k) (bandR k) r s : ℚ) : ℂ)) j ≠ 0 := by
  obtain ⟨hK, hKD, hE, haStar, hcut, hδE, hη, hKδ, hδ⟩ := H
  have hbt := SelectorPolicy.beta_tendsto Policy.S₀
  have hN1 := Policy.S₀.hN1
  have hD3 := Policy.S₀.hD3
  filter_upwards [hbt.eventually (Selector.Planner.weights_eventually (P := P) hN1 hD3 hA hMN K hK
      hKD hη),
    hbt.eventually (Selector.Planner.band_eventually (P := P) hN1 hD3 hA hMN K hK hδE hKδ),
    hbt.eventually (Selector.Planner.structure_eventually (P := P) hN1 hD3)] with k hw hb hs
  obtain ⟨hω0, hω1, hwη⟩ := hw
  obtain ⟨hn1, hdD, hd3, hLN, -⟩ := hs
  set β := SelectorPolicy.beta Policy.S₀ k with hβdef
  set dd := Selector.Planner.d P β with hdd
  set N := Selector.gridSize K dd with hN
  have hd' : Selector.retained K dd ≤ dd := Selector.retained_le K dd
  have hβ1 : 1 ≤ β := beta_pos k
  have hLM : (Selector.Planner.L P β : ℝ) * Real.log (17 / 8) ≤ β * Real.log 2 := by
    have h0 : (0 : ℝ) ≤ Selector.Planner.L P β := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hMN h0
    linarith
  have hw1 : ∀ i : Fin dd, |wv k i| ≤ 1 := fun i => by
    show |Selector.Planner.w P β i.val| ≤ 1
    obtain ⟨-, h0, h1⟩ := Selector.Planner.weight_affine hβ1 hLM i.2
    rw [abs_of_nonneg h0]; exact h1
  exact Selector.Solve.cut_pivot_complex_ne_zero (d := dd) hd' (jk k) (jk_pos k)
    P.θn P.θd P.hθd (Selector.gridLayer K _)
    (Selector.gridWeight K N (Selector.gridStart N aStar) _) (wv k) (δE * dd)
    (Selector.Planner.ω P β) (δE / 4) (bandR k) (8 * N) hω0.le hw1
    (fun i => by
      have := hwη i.val (by have := i.2; unfold Selector.retained at this; exact this)
      rw [haStar]
      exact this)
    (fun kk hkk hent => by
      have hc : ∑ i, Selector.orderEntropy (2 ^ jk k - 1) (kk i) ≤ cutoff * dd * Real.log 2 := by
        refine hent.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num)))
      exact hE dd (2 ^ jk k - 1) hdD hd3 hn1 kk hkk hc)
    (by
      have hb' := hb
      have hsum : ∑ i : Fin dd, |wv k i| = ∑ i ∈ range dd, |Selector.Planner.w P β i| :=
        Fin.sum_univ_eq_sum_range (fun i => |Selector.Planner.w P β i|) dd
      rw [hsum]
      refine le_trans (le_of_eq ?_) (hb'.trans ?_)
      · rfl
      · unfold bandR
        have hL0 : (0 : ℝ) ≤ Policy.L k := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 2)) hL0
        exact this)

/-! ## Good thresholds -/

/-- Cancellation of every odd non-survivor at every width. -/
def CancelAt (k₀ : ℕ) : Prop :=
  ∀ k, ∀ E : Fin (d k) → Finset (Fin (Policy.n0 k)), Odd (∑ i, (E i).card) →
    survSel k₀ k (Selector.countType E) = false → Selector.charMask (xsel k₀ k) E = 0

/-- **Valid divisions from `k₀` on**: every pivot of the cube's Gram elimination is nonzero. -/
def PivotAt (k₀ : ℕ) : Prop :=
  ∀ k, k₀ ≤ k → ∀ j < (Selector.Solve.cutRows (d := d k) P.θn P.θd (Policy.n0 k)).length,
    Selector.Solve.pivot (fun r s =>
      ((Selector.Solve.cutGram P.θn P.θd (jk k) (wv k) (bandR k) r s : ℚ) : ℂ)) j ≠ 0

/-- **Some `k₀` both cancels and divides validly at every width from `k₀` on.** -/
theorem exists_good {K : ℕ} {aStar cutoff δE : ℝ} (H : SelHyp K aStar cutoff δE) :
    ∃ k₀, CancelAt k₀ ∧ PivotAt k₀ := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((xcut_cancel_eventually H).and (pivot_eventually H))
  refine ⟨k₀, fun k E hodd hg => ?_, fun k hk => (hk₀ k hk).2⟩
  unfold survSel at hg
  unfold xsel
  split_ifs at hg ⊢ with hk
  exact cancel_of_heavy P.hθd (Policy.n0_pos k) (xcut k) (hk₀ k hk).1 E hodd hg

/-- At length shift `0` nothing is heavy: `k₀ = 0` is good (no rows, every set survives). -/
theorem exists_good_zero (h0 : P.θn = 0) : ∃ k₀, CancelAt k₀ ∧ PivotAt k₀ := by
  have hnh : ∀ k (u : Fin (d k) → ℕ),
      ¬ Selector.SurvivorTest.Heavy P.θn P.θd (Policy.n0 k) u := fun k u => by
    rw [h0]
    exact Cube.SurvivorWord.not_heavy_zero P.θd (Policy.n0 k) (d k) P.hθd (Policy.n0_pos k)
      (Policy.d_pos k) u
  refine ⟨0, fun k E _ hg => ?_, fun k _ j hj => ?_⟩
  · exfalso
    unfold survSel at hg
    rw [if_pos (Nat.zero_le k)] at hg
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hg
    exact hnh k _ hg
  · exfalso
    have hnil : Selector.Solve.cutRows (d := d k) P.θn P.θd (Policy.n0 k) = [] := by
      unfold Selector.Solve.cutRows
      exact List.filter_eq_nil_iff.2 fun u _ => by simpa using hnh k _
    rw [hnil] at hj
    exact absurd hj (Nat.not_lt_zero _)

/-- The good thresholds exist at every configuration (`Policy.Cfg.hSel`). -/
theorem good_exists : ∃ k₀, CancelAt k₀ ∧ PivotAt k₀ := by
  rcases Policy.Cfg.hSel with h0 | ⟨K, aStar, cutoff, δE, H⟩
  · exact exists_good_zero h0
  · exact exists_good H

/-- The threshold of the selector: from `k₀` on the machine runs the solve. -/
def k₀ : ℕ := Classical.choose good_exists

theorem k₀_cancel : CancelAt k₀ := (Classical.choose_spec good_exists).1

theorem k₀_pivot : PivotAt k₀ := (Classical.choose_spec good_exists).2

end

end Cube.SelectorCore
