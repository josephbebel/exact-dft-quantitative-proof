import Submission.Cube.Final
import Submission.Selector.PriceFinal
import Submission.Selector.PriceAssembly
import Submission.Selector.NumericsLimit

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The cube policy configured from a target coefficient

The price certificate (`Selector.layerBound_of_cert`) proves the layer bound at every rate below
`R** = rateR` up to vanishing losses. Here, for each `m ≥ 10^8`, all the parameters are chosen
from `m`:

* block floor `D = 2m⁴ + 1` (odd), grid `K = m`, `Nmin = m²`, band `δ = 1/m`, `ε = 1/m`,
  `γmin = 1.653`;
* length shift `σ = θn/m` with `θn = ⌊(m R** − 6)/ln 2⌋`, so `R** − 7/m < σ ln 2 ≤ R** − 6/m`;
  the price cutoff is `σ` itself.

Every loss is at most a constant over `m`: the rate side `ε/γ + 2/Nmin + 1/(Kγ) + 2K/D ≤ 5/m`
plus the strict slack `1/m` fits under `R** − σ ln 2 ≥ 6/m`; the capacity side gives
`Flim(setup m) ≥ F_lim − 14/m` (`limit_ge`), with `F_lim = 1/N − M/(2N²)`, `N = ln 3 − R**`,
`M = ln(17/8)`. The selector hypotheses (`SelHyp`) hold by `entropyStatement_of_layerBound`
and `layerBound_of_cert`, given the certificate facts `PriceCertData` (the checked price rows,
`Submission/Selector/PriceData`, taken as one hypothesis).

* `cfg hcert m hm : Cube.Policy.Cfg`, with `Flim ≥ F_lim − 14/m` (`cfg_Flim_ge`);
* `race_bound_of_gt hcert C (hC : C_lim < C)`: the race statement at every `C` above
  `C_lim = (1 + 1/√2)/√F_lim = 1/(2 (1 − 1/√2) √F_lim)`;
* `race_bound_q hcert`: the instance at `qLim`, the closest rational above `C_lim` with
  numerator and denominator below `10^40` (both have 39 digits). -/

namespace Cube.SelectorTarget
open Selector.Planner (Params N')
open Cube.SelectorPolicy
open Filter OAI.PowerSaving OAI.PowerSaving.RAM

/-! ## The certified rate and the limit -/

/-- The certified rate `R**` of the price rows (`Selector.certRate` of the price data). -/
def rateR : ℚ := 1514736777582677623251743944163 / 17368507392000000000000000000000

/-- **The certificate facts**: a tariff table, every shift case checked by `checkCase` and the
common rows checked by `checkCommon` at the rate `R**` (the data of
`Submission/Selector/PriceData`: `tarOf_cases`, `caseD*_ok`, `common_ok`). -/
def PriceCertData : Prop :=
  ∃ tarOf : ℕ → List ℚ,
    (∀ g, tarOf g = [] ∨ Selector.TariffTable ((g : ℚ) / 1000) (tarOf g)) ∧
    (∀ c ≤ 7, ∃ d, Selector.checkCase tarOf c d rateR = true) ∧
    (∃ r5 r6 r7, Selector.checkCommon tarOf r5 r6 r7 rateR = true)

/-- `N = ln 3 − R**`. -/
noncomputable def Nlim : ℝ := Real.log 3 - (rateR : ℝ)

/-- The capacity at the limit, `F_lim = 1/N − ln(17/8)/(2N²)`. -/
noncomputable def Flim : ℝ := 1 / Nlim - Real.log (17 / 8) / (2 * Nlim ^ 2)

/-- The limit coefficient `C_lim = 1/(2 (1 − 1/√2) √F_lim) ≈ 2.1675196895988649055595844541`. -/
noncomputable def C_lim : ℝ := 1 / (2 * (1 - 1 / Real.sqrt 2) * Real.sqrt Flim)

theorem rateR_real : (rateR : ℝ) = 1514736777582677623251743944163 / 17368507392000000000000000000000 := by
  unfold rateR; push_cast; ring

theorem rateR_lt_one : (rateR : ℝ) < 1 := by rw [rateR_real]; norm_num

theorem Nlim_ge : 1 ≤ Nlim := by
  have := Selector.Numerics.log3_gt
  unfold Nlim; rw [rateR_real]
  have : (1 : ℝ) + 1514736777582677623251743944163 / 17368507392000000000000000000000 ≤
      Selector.Numerics.l3lo := by norm_num [Selector.Numerics.l3lo]
  linarith

theorem Nlim_le : Nlim ≤ 102 / 100 := by
  have := Selector.Numerics.log3_lt
  unfold Nlim; rw [rateR_real]
  have : Selector.Numerics.l3hi ≤ (102 / 100 : ℝ) +
      1514736777582677623251743944163 / 17368507392000000000000000000000 := by
    norm_num [Selector.Numerics.l3hi]
  linarith

theorem logM_pos : 0 < Real.log (17 / 8) := Real.log_pos (by norm_num)

theorem logM_le : Real.log (17 / 8) ≤ 76 / 100 := by
  have := Selector.Numerics.logM_lt
  have : Selector.Numerics.mhi ≤ (76 / 100 : ℝ) := by norm_num [Selector.Numerics.mhi]
  linarith

theorem logM_ge : 7 / 10 ≤ Real.log (17 / 8) := by
  have := Selector.Numerics.logM_gt
  have : (7 / 10 : ℝ) ≤ Selector.Numerics.mlo := by norm_num [Selector.Numerics.mlo]
  linarith

theorem Flim_gt : 3 / 5 < Flim := by
  have h1 := Nlim_ge; have h2 := Nlim_le; have hM := logM_le; have hM0 := logM_pos
  have hN0 : 0 < Nlim := by linarith
  have ha : 100 / 102 ≤ 1 / Nlim := by rw [le_div_iff₀ hN0]; linarith
  have hb : Real.log (17 / 8) / (2 * Nlim ^ 2) ≤ Real.log (17 / 8) / 2 :=
    div_le_div_of_nonneg_left hM0.le (by norm_num) (by nlinarith)
  unfold Flim; linarith

/-! ## Real lemmas -/

theorem f_drop (x y M : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) (hM : 0 ≤ M) :
    1 / x - M / (2 * x ^ 2) - (y - x) ≤ 1 / y - M / (2 * y ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : 1 / x - 1 / y ≤ y - x := by
    rw [div_sub_div _ _ hx0.ne' hy0.ne', div_le_iff₀ (by positivity)]
    have hxy1 : 1 ≤ x * y := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxy1 (sub_nonneg.2 hxy)]
  have h2 : M / (2 * y ^ 2) ≤ M / (2 * x ^ 2) :=
    div_le_div_of_nonneg_left hM (by positivity) (by nlinarith)
  linarith

theorem first_term (N M D : ℝ) (hN1 : 1 ≤ N) (hN2 : N ≤ 11 / 10) (hM : 7 / 10 ≤ M) (hD : 100 ≤ D) :
    1 / (M * (1 / N - 2 / D)) - N / M ≤ 4 / D := by
  have hN0 : 0 < N := by linarith
  have hD0 : 0 < D := by linarith
  have hM0 : 0 < M := by linarith
  have hiN : 10 / 11 ≤ 1 / N := by rw [le_div_iff₀ hN0]; linarith
  have h2D : 2 / D ≤ 1 / 50 := by rw [div_le_iff₀ hD0]; linarith
  have hu8 : 8 / 10 ≤ 1 / N - 2 / D := by linarith
  have hu0 : 0 < 1 / N - 2 / D := by linarith
  have hNu : 1 - N * (1 / N - 2 / D) = 2 * N / D := by field_simp; ring
  have e : 1 / (M * (1 / N - 2 / D)) - N / M =
      (1 - N * (1 / N - 2 / D)) / (M * (1 / N - 2 / D)) := by
    rw [eq_div_iff (by positivity), sub_mul, one_div_mul_cancel (by positivity)]
    field_simp
  rw [e, hNu, div_le_iff₀ (by positivity)]
  have : 2 * N / D ≤ 4 / D * (M * (8 / 10)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD0]; nlinarith
  have h3 : 4 / D * (M * (8 / 10)) ≤ 4 / D * (M * (1 / N - 2 / D)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu8 hM0.le) (by positivity)
  linarith

/-! ## The parameters at `m` -/

/-- The numerator of the length shift: `θn = ⌊(m R** − 6)/ln 2⌋`. -/
noncomputable def thn (m : ℕ) : ℕ := ⌊((m : ℝ) * rateR - 6) / Real.log 2⌋₊

/-- The planner parameters at `m`: `D = 2m⁴ + 1`, `σ = θn/m`. -/
noncomputable def params (m : ℕ) (hm : 10 ^ 8 ≤ m) : Params where
  D := 2 * m ^ 4 + 1
  θn := thn m
  θd := m
  hD := ⟨m ^ 4, rfl⟩
  hθd := by omega

section Params
variable (m : ℕ) (hm : 10 ^ 8 ≤ m)

include hm in
theorem mr_ge : (10 : ℝ) ^ 8 ≤ m := by exact_mod_cast hm

/-- The length shift `σ = θn/m`. -/
noncomputable def sig : ℝ := (thn m : ℝ) / m

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

include hm in
theorem sig_bounds : (rateR : ℝ) - 7 / m < sig m * Real.log 2 ∧
    sig m * Real.log 2 ≤ (rateR : ℝ) - 6 / m := by
  have hmr := mr_ge m hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hl := log2_pos
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hR : (0 : ℝ) ≤ (m : ℝ) * rateR - 6 := by
    rw [rateR_real]; nlinarith
  have hA : 0 ≤ ((m : ℝ) * rateR - 6) / Real.log 2 := div_nonneg hR hl.le
  have h1 := Nat.floor_le hA
  have h2 := Nat.lt_floor_add_one (((m : ℝ) * rateR - 6) / Real.log 2)
  have e : sig m * Real.log 2 = (thn m : ℝ) * Real.log 2 / m := by unfold sig; ring
  have ht : (thn m : ℝ) = ((⌊((m : ℝ) * rateR - 6) / Real.log 2⌋₊ : ℕ) : ℝ) := rfl
  rw [← ht] at h1 h2
  rw [e]
  constructor
  · rw [lt_div_iff₀ hm0]
    have h3 : (m : ℝ) * rateR - 6 < ((thn m : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hl).1 h2
    have : ((rateR : ℝ) - 7 / m) * m = m * rateR - 7 := by field_simp
    nlinarith
  · rw [div_le_iff₀ hm0]
    have h3 : (thn m : ℝ) * Real.log 2 ≤ (m : ℝ) * rateR - 6 := (le_div_iff₀ hl).1 h1
    have : ((rateR : ℝ) - 6 / m) * m = m * rateR - 6 := by field_simp
    linarith

include hm in
theorem sig_nonneg : 0 ≤ sig m := by unfold sig; positivity

include hm in
/-- The window of `Selector.Numerics.aStar_window`. -/
theorem sig_window : 1258195 / 10 ^ 7 ≤ sig m ∧ sig m ≤ 12582 / 10 ^ 5 := by
  obtain ⟨h1, h2⟩ := sig_bounds m hm
  have hmr := mr_ge m hm
  have hl := log2_pos
  have a := Selector.Numerics.log2_gt; have b := Selector.Numerics.log2_lt
  have h7 : 7 / (m : ℝ) ≤ 7 / 10 ^ 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmr
  have h6 : 0 ≤ 6 / (m : ℝ) := by positivity
  rw [rateR_real] at h1 h2
  constructor
  · by_contra hc
    push_neg at hc
    have : sig m * Real.log 2 ≤ 1258195 / 10 ^ 7 * Selector.Numerics.l2hi := by
      have := mul_le_mul_of_nonneg_right hc.le hl.le
      nlinarith
    have : (1258195 / 10 ^ 7 : ℝ) * Selector.Numerics.l2hi <
        1514736777582677623251743944163 / 17368507392000000000000000000000 - 7 / 10 ^ 8 := by
      norm_num [Selector.Numerics.l2hi]
    linarith
  · by_contra hc
    push_neg at hc
    have : 12582 / 10 ^ 5 * Selector.Numerics.l2lo < sig m * Real.log 2 := by
      have hs0 : (0 : ℝ) < sig m := lt_of_le_of_lt (by norm_num) hc
      calc 12582 / 10 ^ 5 * Selector.Numerics.l2lo < sig m * Selector.Numerics.l2lo :=
            mul_lt_mul_of_pos_right hc (by norm_num [Selector.Numerics.l2lo])
        _ ≤ sig m * Real.log 2 := mul_le_mul_of_nonneg_left a.le hs0.le
    have : 1514736777582677623251743944163 / 17368507392000000000000000000000 <
        (12582 / 10 ^ 5 : ℝ) * Selector.Numerics.l2lo := by
      norm_num [Selector.Numerics.l2lo]
    linarith

theorem params_N' : N' (params m hm) = Real.log 3 - sig m * Real.log 2 := by
  simp only [N', params, sig]

theorem params_D : (((params m hm).D : ℕ) : ℝ) = 2 * (m : ℝ) ^ 4 + 1 := by
  simp only [params]; push_cast; ring

include hm in
theorem D_ge : 2 * (m : ℝ) ^ 4 ≤ 2 * (m : ℝ) ^ 4 + 1 := by linarith

include hm in
/-- `N' = N + η` with `6/m ≤ η < 7/m`. -/
theorem N'_eq : 6 / (m : ℝ) ≤ N' (params m hm) - Nlim ∧ N' (params m hm) - Nlim < 7 / m := by
  obtain ⟨h1, h2⟩ := sig_bounds m hm
  rw [params_N']; unfold Nlim
  constructor <;> linarith

include hm in
theorem N'_ge : 1 ≤ N' (params m hm) := by
  have := N'_eq m hm; have := Nlim_ge
  have : 0 ≤ 6 / (m : ℝ) := by positivity
  linarith

include hm in
theorem N'_le : N' (params m hm) ≤ 103 / 100 := by
  have := N'_eq m hm; have := Nlim_le
  have hmr := mr_ge m hm
  have : 7 / (m : ℝ) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

include hm in
theorem m4_ge : (10 : ℝ) ^ 8 * m ≤ (m : ℝ) ^ 4 := by
  have hmr := mr_ge m hm
  have h1 : (1 : ℝ) ≤ m := by linarith
  have : (m : ℝ) ^ 4 = m * m * m * m := by ring
  rw [this]
  have hm2 : (10 : ℝ) ^ 8 ≤ m * m := by nlinarith
  have hm3 : (10 : ℝ) ^ 8 ≤ m * m * m := by nlinarith
  nlinarith

include hm in
/-- **The capacity at `m`**: `limit ≥ F_lim − 14/m`. -/
theorem limit_ge : Flim - 14 / m ≤ limit (params m hm) 1 m := by
  obtain ⟨h1, h2⟩ := N'_eq m hm
  have hN := Nlim_ge
  have hmr := mr_ge m hm
  have hm0 : (0 : ℝ) < m := by linarith
  have : 0 ≤ 6 / (m : ℝ) := by positivity
  have hf := f_drop Nlim (N' (params m hm)) (Real.log (17 / 8)) hN (by linarith) logM_pos.le
  have hD : 3 / (((params m hm).D : ℕ) : ℝ) ≤ 3 / m := by
    rw [params_D]
    apply div_le_div_of_nonneg_left (by norm_num) hm0
    have := m4_ge m hm; nlinarith
  unfold limit Flim
  have e : (4 : ℝ) * (((1 : ℕ) : ℝ) / ((m : ℕ) : ℝ)) = 4 / m := by push_cast; ring
  rw [e]
  have : (7 : ℝ) / m + 3 / m + 4 / m = 14 / m := by ring
  linarith

end Params

/-! ## The setup at `m` -/

/-- The setup at `m`: `params m`, band `δ = 1/m`. -/
noncomputable def setup (m : ℕ) (hm : 10 ^ 8 ≤ m) : Setup where
  P := params m hm
  δn := 1
  δd := m
  hδd := by omega
  hN1 := N'_ge m hm
  hD3 := by simp only [params]; have : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  hDN := by
    rw [params_D]
    have := N'_le m hm; have := m4_ge m hm; have := mr_ge m hm
    nlinarith
  hMN := by
    rw [params_D]
    have := (Selector.Numerics.side_conditions (sig m) (sig_nonneg m hm)
      ((sig_window m hm).2.trans (by norm_num)) (2 * (m : ℝ) ^ 4 + 1)
      (by have := m4_ge m hm; have := mr_ge m hm; nlinarith)).2
    rw [params_N']; exact this
  hpos := by
    have := limit_ge m hm; have := Flim_gt; have hmr := mr_ge m hm
    have : 14 / (m : ℝ) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith

theorem setup_Flim_ge (m : ℕ) (hm : 10 ^ 8 ≤ m) : Flim - 14 / m ≤ SelectorPolicy.Flim (setup m hm) :=
  limit_ge m hm

theorem setup_axis (m : ℕ) (hm : 10 ^ 8 ≤ m) :
    axisLimit (setup m hm) < N' (setup m hm).P := by
  apply axisLimit_lt_N'
  have hF := setup_Flim_ge m hm
  have := Flim_gt; have hmr := mr_ge m hm
  have : 14 / (m : ℝ) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hN : 1 ≤ N' (setup m hm).P := N'_ge m hm
  have hN2 : 1 ≤ N' (setup m hm).P ^ 2 := by nlinarith
  have hF2 : 1 / 2 ≤ SelectorPolicy.Flim (setup m hm) := by linarith
  nlinarith

theorem setup_shape (m : ℕ) (hm : 10 ^ 8 ≤ m) :
    1 / 2 ≤ (1 / N' (setup m hm).P - 2 / (setup m hm).P.D) * Real.log 2 := by
  change 1 / 2 ≤ (1 / N' (params m hm) - 2 / (((params m hm).D : ℕ) : ℝ)) * Real.log 2
  rw [params_D]
  have hN1 := N'_ge m hm
  have hNu := N'_le m hm
  have hinv : 100 / 103 ≤ 1 / N' (params m hm) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hD : 2 / (2 * (m : ℝ) ^ 4 + 1) ≤ 1 / 100 := by
    have := m4_ge m hm; have := mr_ge m hm
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hl2 := Real.log_two_gt_d9
  nlinarith

/-! ## The selector hypotheses at `m` -/

theorem gridSize_eq (m : ℕ) (hm : 10 ^ 8 ≤ m) :
    Selector.gridSize m (2 * m ^ 4 + 1) = 2 * m ^ 3 := by
  unfold Selector.gridSize
  have h : 2 * m ^ 4 + 1 = 1 + 2 * m * m ^ 3 := by ring
  rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * m), Nat.div_eq_of_lt (by omega)]
  ring

theorem selMargin_lt (m : ℕ) (hm : 10 ^ 8 ≤ m) :
    selMargin (setup m hm) m < (1 / (m : ℝ)) / 4 := by
  unfold selMargin
  have hg : (2 * ((setup m hm).P.D / (2 * m)) : ℕ) = 2 * m ^ 3 := gridSize_eq m hm
  rw [hg]
  change 1 / (Real.log (17 / 8) * (1 / N' (params m hm) - 2 / (((params m hm).D : ℕ) : ℝ))) -
      N' (params m hm) / Real.log (17 / 8) + 2 / (((2 * m ^ 3 : ℕ)) : ℝ) +
      3 * (m : ℝ) / (((params m hm).D : ℕ) : ℝ) < _
  rw [params_D]
  have hmr := mr_ge m hm
  have hm4 := m4_ge m hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 := first_term (N' (params m hm)) (Real.log (17 / 8)) (2 * (m : ℝ) ^ 4 + 1)
    (N'_ge m hm) ((N'_le m hm).trans (by norm_num)) logM_ge (by nlinarith)
  -- the three remaining terms, each at most `1/m³`-small
  have hm3 : (10 : ℝ) ^ 8 * m ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : (m : ℝ) ^ 3 = m * m ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hmr (by positivity)
  have e1 : 4 / (2 * (m : ℝ) ^ 4 + 1) ≤ 1 / (100 * m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e2 : 2 / (((2 * m ^ 3 : ℕ)) : ℝ) ≤ 1 / (100 * m) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e3 : 3 * (m : ℝ) / (2 * (m : ℝ) ^ 4 + 1) ≤ 1 / (100 * m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e4 : 3 * (1 / (100 * (m : ℝ))) < 1 / (m : ℝ) / 4 := by
    rw [div_div, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

/-- The grid origin `a* = N'/M − 1`. -/
noncomputable def aStar (m : ℕ) (hm : 10 ^ 8 ≤ m) : ℝ := N' (params m hm) / Real.log (17 / 8) - 1

theorem aStar_bounds (m : ℕ) (hm : 10 ^ 8 ≤ m) :
    341786 / 10 ^ 6 + 1 / 10 ^ 9 < aStar m hm ∧ aStar m hm < 341787 / 10 ^ 6 := by
  have := Selector.Numerics.aStar_window (sig m) (sig_window m hm).1 (sig_window m hm).2
  unfold aStar; rw [params_N']; exact this

/-- The rate `ρ = R** − ε/γ − 2/Nmin − 1/m` handed to the layer bound. -/
noncomputable def rho (m : ℕ) : ℝ :=
  (rateR : ℝ) - 1 / (m : ℝ) / (1653 / 1000) - 2 / ((m ^ 2 : ℕ) : ℝ) - 1 / m

/-- **The selector hypotheses at `m`** (from the certificate facts). -/
theorem selHyp (hcert : PriceCertData) (m : ℕ) (hm : 10 ^ 8 ≤ m) :
    SelHyp (setup m hm) m (aStar m hm) (sig m) (1 / (m : ℝ)) := by
  obtain ⟨tarOf, htc, hcase, hcom⟩ := hcert
  have hmr := mr_ge m hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm4 := m4_ge m hm
  have hD : (((setup m hm).P.D : ℕ) : ℝ) = 2 * (m : ℝ) ^ 4 + 1 := params_D m hm
  have hm2 : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
  have hm2ge : (10 : ℝ) ^ 8 * m ≤ (m : ℝ) ^ 2 := by nlinarith
  have hLB : Selector.LayerBound m (m ^ 2) (Selector.aMinus : ℝ) (Selector.aPlus : ℝ)
      (1 / (1 / (m : ℝ))) (1653 / 1000) (rho m) := by
    refine Selector.layerBound_of_cert (ε := 1 / (m : ℝ)) tarOf htc rateR hcase hcom
      (by positivity) ?_ ?_ ?_ (le_refl _) ?_
    · rw [div_le_one hm0]; exact hm1
    · have : 6 ≤ m := by omega
      calc 6 ≤ m := this
        _ ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
    · rw [hm2, one_div_one_div, div_le_div_iff₀ (by positivity) hm0]; nlinarith
    · have : 0 < 1 / (m : ℝ) := by positivity
      unfold rho; linarith
  have hab := aStar_bounds m hm
  have hsw := sig_window m hm
  refine
    { hK := by omega
      hKD := by
        change 2 * m ≤ 2 * m ^ 4 + 1
        have : m ≤ m ^ 4 := Nat.le_self_pow (by norm_num) m
        omega
      hE := ?_
      haStar := rfl
      hcut := le_of_eq (by simp only [setup, params, sig])
      hδE := by positivity
      hη := selMargin_lt m hm
      hKδ := by
        rw [hD]
        rw [show 11 * (1 / (m : ℝ)) * (2 * (m : ℝ) ^ 4 + 1) = 11 * (2 * (m : ℝ) ^ 4 + 1) / m by
          ring]
        rw [lt_div_iff₀ hm0]; nlinarith
      hδ := by
        change 1 / (m : ℝ) ≤ ((1 : ℕ) : ℝ) / ((m : ℕ) : ℝ)
        rw [Nat.cast_one] }
  have hKD' : 2 * m < (setup m hm).P.D := by
    change 2 * m < 2 * m ^ 4 + 1
    have : m ≤ m ^ 4 := Nat.le_self_pow (by norm_num) m
    omega
  refine Selector.entropyStatement_of_layerBound (Nmin := m ^ 2) (δ := 1 / (m : ℝ)) (γmin := 1653 / 1000)
    (aLo := (Selector.aMinus : ℝ)) (aHi := (Selector.aPlus : ℝ)) (ρ := rho m) (by omega) hKD' (by positivity)
    (sig_nonneg m hm) (by linarith [hab.1]) (by linarith [hab.2]) (Nat.one_le_pow _ _ (by omega))
    ?_ ?_ ?_ (by norm_num) ?_ hLB
  · change m ^ 2 ≤ Selector.gridSize m (2 * m ^ 4 + 1)
    rw [gridSize_eq m hm]
    have : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  · have : (Selector.aMinus : ℝ) = 341786 / 10 ^ 6 := by
      unfold Selector.aMinus; push_cast; ring
    rw [this, hm2]
    have : 2 / (m : ℝ) ^ 2 ≤ 1 / 10 ^ 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith [hab.1]
  · have : (Selector.aPlus : ℝ) = 341787 / 10 ^ 6 := by
      unfold Selector.aPlus; push_cast; ring
    rw [this]; exact hab.2.le
  · -- `σ ln 2 ≤ R** − 6/m ≤ (1 − 2K/D)(ρ − 1/(Kγ))`
    rw [hD]
    have hs := (sig_bounds m hm).2
    have e6 : (6 : ℝ) / m = 5 / m + 1 / m := by ring
    have hx0 : 0 ≤ 2 * (m : ℝ) / (2 * (m : ℝ) ^ 4 + 1) := by positivity
    have hx1 : 2 * (m : ℝ) / (2 * (m : ℝ) ^ 4 + 1) ≤ 1 / m := by
      rw [div_le_div_iff₀ (by positivity) hm0]; nlinarith
    have hy1 : rho m - 1 / ((m : ℝ) * (1653 / 1000)) ≤ 1 := by
      unfold rho
      have := rateR_lt_one
      have : 0 ≤ 1 / (m : ℝ) / (1653 / 1000) := by positivity
      have : 0 ≤ 2 / ((m ^ 2 : ℕ) : ℝ) := by positivity
      have : 0 ≤ 1 / ((m : ℝ) * (1653 / 1000)) := by positivity
      have : 0 ≤ 1 / (m : ℝ) := by positivity
      linarith
    have hprod : (rho m - 1 / ((m : ℝ) * (1653 / 1000))) - 2 * (m : ℝ) / (2 * (m : ℝ) ^ 4 + 1) ≤
        (1 - 2 * (m : ℝ) / (2 * (m : ℝ) ^ 4 + 1)) * (rho m - 1 / ((m : ℝ) * (1653 / 1000))) := by
      nlinarith
    have hρ : (rateR : ℝ) - 5 / m ≤ rho m - 1 / ((m : ℝ) * (1653 / 1000)) := by
      unfold rho
      rw [hm2]
      have a1 : 1 / (m : ℝ) / (1653 / 1000) ≤ 1 / m := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith [show 0 ≤ 1 / (m : ℝ) by positivity]
      have a2 : 2 / (m : ℝ) ^ 2 ≤ 2 / m := by
        apply div_le_div_of_nonneg_left (by norm_num) hm0; nlinarith
      have a3 : 1 / ((m : ℝ) * (1653 / 1000)) ≤ 1 / m := by
        apply div_le_div_of_nonneg_left (by norm_num) hm0; nlinarith
      have e : (5 : ℝ) / m = 1 / m + 2 / m + 1 / m + 1 / m := by ring
      rw [e]
      linarith
    linarith

/-! ## The configuration and the race bound -/

/-- **The policy configuration at `m`.** -/
noncomputable def cfg (hcert : PriceCertData) (m : ℕ) (hm : 10 ^ 8 ≤ m) : Cube.Policy.Cfg where
  S := setup m hm
  hAx := setup_axis m hm
  hShape := setup_shape m hm
  hSel := Or.inr ⟨m, aStar m hm, sig m, 1 / (m : ℝ), selHyp hcert m hm⟩

theorem cfg_Flim_ge (hcert : PriceCertData) (m : ℕ) (hm : 10 ^ 8 ≤ m) :
    Flim - 14 / m ≤ @Cube.Policy.Flim (cfg hcert m hm) :=
  setup_Flim_ge m hm

theorem coef_lt (a C F : ℝ) (ha : 0 < a) (hC : 0 < C) (hF : (1 / (C * a)) ^ 2 < F) :
    1 / (a * Real.sqrt F) < C := by
  have h0 : 0 ≤ 1 / (C * a) := by positivity
  have hs : 1 / (C * a) < Real.sqrt F := (Real.lt_sqrt h0).2 hF
  have hs0 : 0 < Real.sqrt F := lt_of_le_of_lt h0 hs
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hs
  nlinarith

theorem gap_of_lt (a C F : ℝ) (ha : 0 < a) (hF : 0 < F) (hC : 1 / (a * Real.sqrt F) < C) :
    0 < C ∧ (1 / (C * a)) ^ 2 < F := by
  have hs0 : 0 < Real.sqrt F := Real.sqrt_pos.2 hF
  have hC0 : 0 < C := lt_trans (by positivity) hC
  refine ⟨hC0, ?_⟩
  rw [div_lt_iff₀ (by positivity)] at hC
  have : 1 / (C * a) < Real.sqrt F := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have h0 : 0 ≤ 1 / (C * a) := by positivity
  exact (Real.lt_sqrt h0).1 this

theorem a_pos : 0 < 2 * (1 - 1 / Real.sqrt 2) := by
  have : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

/-- **The race statement at every coefficient above `C_lim`**, given the certificate facts. -/
theorem race_bound_of_gt (hcert : PriceCertData) (C : ℝ) (hC : C_lim < C) :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (C * Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  have ha := a_pos
  have hF0 : 0 < Flim := lt_trans (by norm_num) Flim_gt
  obtain ⟨hC0, hgap⟩ := gap_of_lt _ C Flim ha hF0 hC
  set T := (1 / (C * (2 * (1 - 1 / Real.sqrt 2)))) ^ 2 with hT
  -- choose `m` with `14/m < F_lim − T`
  obtain ⟨n, hn⟩ := exists_nat_gt (14 / (Flim - T))
  set m := max (10 ^ 8) n with hmdef
  have hm : 10 ^ 8 ≤ m := le_max_left _ _
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast le_max_right (10 ^ 8) n
  have hg0 : 0 < Flim - T := by linarith
  have hm0 : (0 : ℝ) < m := by
    have : (10 : ℝ) ^ 8 ≤ m := by exact_mod_cast hm
    linarith
  have h14 : 14 / (m : ℝ) < Flim - T := by
    rw [div_lt_iff₀ hm0]
    have := (div_lt_iff₀ hg0).1 (lt_of_lt_of_le hn hnm)
    linarith
  have hFm := cfg_Flim_ge hcert m hm
  have hlt : @Cube.Numerics.cubeC (cfg hcert m hm) < C := by
    unfold Cube.Numerics.cubeC
    exact coef_lt _ C _ ha hC0 (by linarith)
  exact @Cube.Final.race_bound_cfg (cfg hcert m hm) C hlt

/-! ## The instance at `qLim`, a rational just above `C_lim` -/

/-- The closest rational above `C_lim` with numerator and denominator below `10^40`
(both have 39 digits; the excess over `C_lim` is `≈ 1.46·10^-79`). -/
def qLim : ℚ := 519740048615551151960180308031282455145 / 239785618146674173253254217135855210226

/-- `√2` from above, 100 digits. -/
noncomputable def sqrtTwoUpper : ℝ :=
  (14142135623730950488016887242096980785696718753769480731766797379907324784621070388503875343276415728 : ℝ) / 10^100

theorem sqrt_two_lt : Real.sqrt 2 < sqrtTwoUpper :=
  (Real.sqrt_lt' (by norm_num [sqrtTwoUpper])).2 (by norm_num [sqrtTwoUpper])

open AdaptiveDFT.OptimalCoefficientNumerics (logUpper) in
open Multiscale.Numerics (logRatioUpper logThreeLower) in
/-- A 100-digit lower bound for `F_lim`. -/
theorem Flim_lo :
    1 / (logUpper - (rateR : ℝ)) - logRatioUpper / (2 * (logThreeLower - (rateR : ℝ)) ^ 2) ≤ Flim := by
  have a := Multiscale.Numerics.log_three_gt
  have b := AdaptiveDFT.OptimalCoefficientNumerics.log_three_lt
  have f := Multiscale.Numerics.log_ratio_lt
  have hM0 : 0 ≤ Real.log (17 / 8) := logM_pos.le
  have hlo : 0 < logThreeLower - (rateR : ℝ) := by
    rw [rateR_real]; norm_num [logThreeLower]
  have hNhi : Nlim ≤ logUpper - (rateR : ℝ) := by unfold Nlim; linarith
  have hNlo : logThreeLower - (rateR : ℝ) ≤ Nlim := by unfold Nlim; linarith
  have hN0 : 0 < Nlim := lt_of_lt_of_le hlo hNlo
  have h1 : 1 / (logUpper - (rateR : ℝ)) ≤ 1 / Nlim := one_div_le_one_div_of_le hN0 hNhi
  have h2 : Real.log (17 / 8) / (2 * Nlim ^ 2) ≤
      logRatioUpper / (2 * (logThreeLower - (rateR : ℝ)) ^ 2) := by
    apply div_le_div₀ (hM0.trans f.le) f.le (by positivity)
    have := pow_le_pow_left₀ hlo.le hNlo 2
    linarith
  unfold Flim
  linarith

open AdaptiveDFT.OptimalCoefficientNumerics (logUpper) in
open Multiscale.Numerics (logRatioUpper logThreeLower) in
theorem C_lim_lt_qLim : C_lim < (qLim : ℝ) := by
  have hF := Flim_lo
  have hF0 : 0 < Flim := lt_trans (by norm_num) Flim_gt
  have h2 := sqrt_two_lt
  have hq : (qLim : ℝ) = (519740048615551151960180308031282455145 : ℝ) /
      239785618146674173253254217135855210226 := by
    unfold qLim; push_cast; ring
  set q : ℝ := (qLim : ℝ) with hqdef
  set L : ℝ := 1 / (logUpper - (rateR : ℝ)) -
    logRatioUpper / (2 * (logThreeLower - (rateR : ℝ)) ^ 2) with hL
  have hFL0 : (0 : ℝ) < L := by
    rw [hL, rateR_real]; norm_num [logUpper, logRatioUpper, logThreeLower]
  have hnum : 1 < q ^ 2 * (6 - 4 * sqrtTwoUpper) * L := by
    rw [hq, hL, rateR_real]
    norm_num [sqrtTwoUpper, logUpper, logRatioUpper, logThreeLower]
  have hq0 : (0 : ℝ) < q := by rw [hq]; norm_num
  have hs6 : (0 : ℝ) < 6 - 4 * sqrtTwoUpper := by norm_num [sqrtTwoUpper]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < 2 - Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hsF0 : 0 < Real.sqrt Flim := Real.sqrt_pos.2 hF0
  have hsF : Real.sqrt Flim ^ 2 = Flim := Real.sq_sqrt hF0.le
  have hsq : (q * ((2 - Real.sqrt 2) * Real.sqrt Flim)) ^ 2 =
      q ^ 2 * (6 - 4 * Real.sqrt 2) * Flim := by
    have h62 : (2 - Real.sqrt 2) ^ 2 = 6 - 4 * Real.sqrt 2 := by nlinarith
    rw [mul_pow, mul_pow, hsF, h62]; ring
  have hA : q ^ 2 * (6 - 4 * sqrtTwoUpper) ≤ q ^ 2 * (6 - 4 * Real.sqrt 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB : q ^ 2 * (6 - 4 * sqrtTwoUpper) * L ≤ q ^ 2 * (6 - 4 * Real.sqrt 2) * Flim :=
    mul_le_mul hA hF hFL0.le (by nlinarith)
  have hkey : (1 : ℝ) ^ 2 < (q * ((2 - Real.sqrt 2) * Real.sqrt Flim)) ^ 2 := by
    rw [hsq]; linarith
  have hlt : 1 < q * ((2 - Real.sqrt 2) * Real.sqrt Flim) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hkey
  have e2 : 2 * (1 - 1 / Real.sqrt 2) = 2 - Real.sqrt 2 := by
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    field_simp
    linear_combination hs2
  unfold C_lim
  rw [e2, div_lt_iff₀ (by positivity)]
  exact hlt

/-- **The race statement at `qLim`** (numerator and denominator below `10^40`), given the
certificate facts. -/
theorem race_bound_q (hcert : PriceCertData) :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((519740048615551151960180308031282455145 : ℝ) /
            239785618146674173253254217135855210226) *
              Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  have hq : ((qLim : ℚ) : ℝ) = (519740048615551151960180308031282455145 : ℝ) /
      239785618146674173253254217135855210226 := by
    unfold qLim; push_cast; ring
  have h := C_lim_lt_qLim
  rw [hq] at h
  exact race_bound_of_gt hcert _ h

end Cube.SelectorTarget
