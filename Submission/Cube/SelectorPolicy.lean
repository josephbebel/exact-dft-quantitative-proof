import Submission.Selector.Planner
import Submission.Selector.Survivors
import Submission.Selector.Weights
import Submission.AdaptiveNative.AdaptiveWalshRecurrence

set_option autoImplicit false

/-! # The exact-mass width policy of the full-cube step and its asymptotic margins

Replacement for `Cube/Policy.lean` built on the shared selector planner
(`Selector/Planner.lean`). All parameters are natural-number functions of the Walsh width `k`.

* `u`, `z = ⌊u/2⌋ - D0·⌊√u⌋` (`D0 = 16`) and `m = 2^z + 1` are exactly the accepted ones.
* The planner parameters (odd block floor `D`, length shift `σ = θn/θd`, band width
  `δ = δn/δd`) are symbolic: a `Setup` bundles them with the planner's side conditions and the
  positivity of the planner limit `Flim = 1/N' − M/(2N'²) − 3/D − 4δ`
  (`N' = ln 3 − σ ln 2`, `M = ln(17/8)`).
* `β` is the least budget passing the planner's integer budget test `BudgetOK` at `2m`
  (`W ≥ 4^L · 2m · B^(8δL)`); `L = d·n₀`, `d`, `n₀ = 2^j − 1` and the block alphabets
  `bits i = bitsAt β (n₀(i+1))` are the planner's at `β`.

The axis coefficient is `axisLimit = √(1/(4 Flim))`. The margins mirror the accepted ones:
* `capacity_ge`, `capacity_test`, `budget_test`: `W ≥ 2·4^L·m`, with the band factor `B^(8δL)`;
* `weight_margin`: `poly^(c(d+1)) · 2^β ≤ env(a)` for every `a > axisLimit`
  (and `weight_margin_of_F` for `a > √(1/(4F))`, any `0 < F < Flim`);
* `Q_le`: `Q ≤ 8^β`;
* `width_margin`: children of width `≤ c·Q·⌊k/m⌋` have `logWidth ≤ ρ·logWidth k`, any `ρ > 1/2`;
* `ordinary_margin`: `K·m·2^(D0·L)·poly^(c(d+1)) ≤ √(k+1)`, given `axisLimit < N'`.

The asymptotic helper lemmas are copies (with the block count now bounded by `3D`) of the
private lemmas of `Cube/Policy.lean`, which are themselves copies of `Multiscale/Policy.lean`;
credit to their authors. -/

namespace Cube.SelectorPolicy
open Finset Filter
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
open Selector.Planner (Params N' Fits BudgetOK bitsAt fits_iff)

/-- The planner limit `1/N' − M/(2N'²) − 3/D − 4δ` with `δ = δn/δd`. -/
noncomputable def limit (P : Params) (δn δd : ℕ) : ℝ :=
  1 / N' P - Real.log (17 / 8) / (2 * N' P ^ 2) - 3 / P.D - 4 * (δn / δd : ℝ)

/-- The symbolic planner parameters and the side conditions of `Selector.Planner.budget_ok`. -/
structure Setup where
  P : Params
  δn : ℕ
  δd : ℕ
  hδd : 0 < δd
  hN1 : 1 ≤ N' P
  hD3 : 3 ≤ P.D
  hDN : 2 * N' P ≤ P.D
  hMN : Real.log (17 / 8) * (1 + 1 / (P.D : ℝ)) ≤ N' P
  hpos : 0 < limit P δn δd

variable (S : Setup)

/-- The fixed constant of `log m = x/2 - D0·√x` (as accepted). -/
def D0 : ℕ := 16

def u (k : ℕ) : ℕ := Nat.log 2 (k + 1)
def z (k : ℕ) : ℕ := u k / 2 - D0 * Nat.sqrt (u k)
def m (k : ℕ) : ℕ := 2 ^ z k + 1

/-- The capacity of the planner, `Flim = 1/N' − M/(2N'²) − 3/D − 4δ`. -/
noncomputable def Flim : ℝ := limit S.P S.δn S.δd

/-! ## Helper lemmas (constants) -/

private lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma m_pos (k : ℕ) : 1 ≤ m k := by unfold m; exact Nat.le_add_left 1 _

private lemma m_le (k : ℕ) : m k ≤ 2 ^ (z k + 1) := by
  unfold m; rw [pow_succ]; have := Nat.one_le_two_pow (n := z k); omega

/-- For `0 < F`, every target is met by large budgets. -/
private lemma quad_large {F A y : ℝ} (hF : 0 < F) (hA : 0 ≤ A) (hy : (A + 3) / F + 1 ≤ y) :
    A + 2 * y + 1 ≤ F * y ^ 2 := by
  have hq : 0 ≤ (A + 3) / F := by positivity
  have hy1 : 1 ≤ y := by linarith
  have hFy : A + 3 ≤ F * y := by
    have : (A + 3) / F ≤ y := by linarith
    rw [div_le_iff₀ hF] at this; linarith
  nlinarith

/-! ## Facts at a fixed budget -/

section Budget
variable (P : Params)

theorem planner_d_le (β : ℕ) : Selector.Planner.d P β ≤ 3 * P.D := Nat.findGreatest_le _

theorem planner_d_odd (β : ℕ) (h : Selector.Planner.d P β ≠ 0) : Odd (Selector.Planner.d P β) :=
  (Nat.findGreatest_of_ne_zero rfl h).1

/-- The planner's length test holds at `L` itself. -/
theorem fits_L (β : ℕ) : Fits P β (Selector.Planner.L P β) := by
  by_cases h : Selector.Planner.d P β = 0
  · unfold Selector.Planner.L; rw [h, zero_mul]
    unfold Fits; simp only [zero_mul, pow_zero]; exact Nat.one_le_two_pow
  · exact (Nat.findGreatest_of_ne_zero rfl h).2

theorem L_mul_N'_le (β : ℕ) : (Selector.Planner.L P β : ℝ) * N' P ≤ β * Real.log 2 :=
  (fits_iff P β _).mp (fits_L P β)

theorem L_le_beta (hN1 : 1 ≤ N' P) (β : ℕ) : Selector.Planner.L P β ≤ β := by
  have h := L_mul_N'_le P β
  have hl2 := log2_pos
  have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h0 : (0 : ℝ) ≤ Selector.Planner.L P β := Nat.cast_nonneg _
  have hβ : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  have : (Selector.Planner.L P β : ℝ) ≤ β := by nlinarith
  exact_mod_cast this

theorem bitsAt_le (β S : ℕ) : bitsAt β S ≤ 2 * β := by
  unfold bitsAt
  have h : 2 ^ (2 * β) * 8 ^ (2 * S) / 17 ^ (2 * S) ≤ 2 ^ (2 * β) := by
    apply Nat.div_le_of_le_mul
    rw [mul_comm (17 ^ (2 * S))]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
  calc Nat.log 2 _ ≤ Nat.log 2 (2 ^ (2 * β)) := Nat.log_mono_right h
    _ = 2 * β := Nat.log_pow (by norm_num) _

theorem logW_le (β : ℕ) : Selector.Planner.logW P β ≤ 2 * β * Selector.Planner.L P β := by
  unfold Selector.Planner.logW Selector.Planner.L
  calc ∑ i ∈ range (Selector.Planner.d P β), Selector.Planner.n0 P β * Selector.Planner.bits P β i
      ≤ ∑ i ∈ range (Selector.Planner.d P β), Selector.Planner.n0 P β * (2 * β) := by
        apply Finset.sum_le_sum; intro i _
        exact Nat.mul_le_mul_left _ (bitsAt_le _ _)
    _ = 2 * β * (Selector.Planner.d P β * Selector.Planner.n0 P β) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- Every block alphabet is nonempty once `D + 1 ≤ 2β`: by `M(D+1) ≤ N'D` and `L N' ≤ β ln 2`,
`(2β − 1) ln 2 − 2 n₀(i+1) M ≥ (2β − D − 1) ln 2 / (D+1) ≥ 0`. -/
theorem bits_pos_of (hMN : Real.log (17 / 8) * (1 + 1 / (P.D : ℝ)) ≤ N' P) (hD : 1 ≤ P.D)
    (β : ℕ) (hβ : P.D + 1 ≤ 2 * β) :
    ∀ i < Selector.Planner.d P β, 1 ≤ Selector.Planner.bits P β i := by
  intro i hi
  have hl2 := log2_pos
  have hM : 0 < Real.log (17 / 8) := Real.log_pos (by norm_num)
  have hDr : (1 : ℝ) ≤ P.D := by exact_mod_cast hD
  set s := Selector.Planner.n0 P β * (i + 1) with hs
  have hb := Selector.Planner.bitsAt_lower β s
  have hsL : s ≤ Selector.Planner.L P β := by
    unfold Selector.Planner.L; rw [hs, mul_comm]; exact Nat.mul_le_mul_right _ hi
  have hsL' : (s : ℝ) ≤ Selector.Planner.L P β := by exact_mod_cast hsL
  have hLN := L_mul_N'_le P β
  have hMD : Real.log (17 / 8) * (P.D + 1) ≤ N' P * P.D := by
    have e : Real.log (17 / 8) * (P.D + 1) = Real.log (17 / 8) * (1 + 1 / (P.D : ℝ)) * P.D := by
      field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right hMN (by linarith)
  have hN0 : 0 ≤ N' P := le_trans (by positivity) hMN
  have hβr : (P.D : ℝ) + 1 ≤ 2 * β := by exact_mod_cast hβ
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  -- `2 s M (D+1) ≤ 2 β ln 2 · D`
  have h1 : 2 * s * Real.log (17 / 8) * (P.D + 1) ≤ 2 * (β * Real.log 2) * P.D := by
    have e1 : (s : ℝ) * (Real.log (17 / 8) * (P.D + 1)) ≤ s * (N' P * P.D) :=
      mul_le_mul_of_nonneg_left hMD hs0
    have e2 : (s : ℝ) * N' P ≤ Selector.Planner.L P β * N' P :=
      mul_le_mul_of_nonneg_right hsL' hN0
    have e3 : (s : ℝ) * N' P * P.D ≤ β * Real.log 2 * P.D :=
      mul_le_mul_of_nonneg_right (e2.trans hLN) (by linarith)
    nlinarith
  have h2 : 0 ≤ ((2 : ℝ) * β - 1) * Real.log 2 - 2 * s * Real.log (17 / 8) := by
    have : 0 ≤ (((2 : ℝ) * β - 1) * Real.log 2 - 2 * s * Real.log (17 / 8)) * (P.D + 1) := by
      nlinarith
    exact nonneg_of_mul_nonneg_left this (by linarith)
  have h3 : (0 : ℝ) < Selector.Planner.bits P β i * Real.log 2 := by
    unfold Selector.Planner.bits; rw [← hs]; linarith
  have : (0 : ℝ) < Selector.Planner.bits P β i := by
    by_contra hc; push Not at hc; nlinarith
  exact_mod_cast this

end Budget

/-! ## The least feasible budget -/

/-- The feasibility test: a label position, nonempty alphabets and the budget test at `2m`. -/
def Feasible (k β : ℕ) : Prop :=
  1 ≤ Selector.Planner.L S.P β ∧
    (∀ i < Selector.Planner.d S.P β, 1 ≤ Selector.Planner.bits S.P β i) ∧
    BudgetOK S.P S.δn S.δd (2 * m k) β

instance (k β : ℕ) : Decidable (Feasible S k β) := by unfold Feasible; infer_instance

/-- Large budgets have a label position and nonempty alphabets. -/
private lemma large_ok : ∃ B₁ : ℕ, ∀ β, B₁ ≤ β → 1 ≤ Selector.Planner.L S.P β ∧
    ∀ i < Selector.Planner.d S.P β, 1 ≤ Selector.Planner.bits S.P β i := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (Selector.Planner.structure_eventually (P := S.P) S.hN1 S.hD3)
  have hD := S.hD3
  refine ⟨max B (S.P.D + 1), fun β hβ => ⟨?_, bits_pos_of S.P S.hMN (by omega) β ?_⟩⟩
  · obtain ⟨hn, hdD, -⟩ := hB β (le_of_max_le_left hβ)
    unfold Selector.Planner.L
    exact Nat.mul_pos (by omega) hn
  · have := le_of_max_le_right hβ; omega

private lemma budget_large {F : ℝ} (hF : F < Flim S) :
    ∃ β₀ : ℕ, ∀ β : ℕ, β₀ ≤ β → ∀ m : ℕ, 1 ≤ m →
      Real.log m / 2 + 2 * (β * Real.log 2) + 1 ≤ F * (β * Real.log 2) ^ 2 →
      BudgetOK S.P S.δn S.δd m β :=
  Selector.Planner.budget_ok S.P S.hN1 S.hD3 S.hDN S.hMN S.δn S.δd S.hδd (F := F)
    (by unfold Flim limit at hF; exact hF)

/-- Every width has a feasible budget. -/
theorem feasible_exists (k : ℕ) : ∃ β, Feasible S k β := by
  have hF0 : 0 < Flim S := S.hpos
  have hl2 := log2_pos
  obtain ⟨B₁, hB₁⟩ := large_ok S
  obtain ⟨β₀, hβ₀⟩ := budget_large S (F := Flim S / 2) (by linarith)
  set A : ℝ := Real.log ((2 * m k : ℕ) : ℝ) / 2 with hA
  have hA0 : 0 ≤ A := by
    have : (1 : ℝ) ≤ ((2 * m k : ℕ) : ℝ) := by have := m_pos k; exact_mod_cast (by omega)
    have := Real.log_nonneg this; rw [hA]; positivity
  set F := Flim S / 2
  have hF : 0 < F := by positivity
  set β := max (max β₀ B₁) ⌈((A + 3) / F + 1) / Real.log 2⌉₊
  have hβ0 : β₀ ≤ β := le_trans (le_max_left _ _) (le_max_left _ _)
  have hβ1 : B₁ ≤ β := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨β, (hB₁ β hβ1).1, (hB₁ β hβ1).2, hβ₀ β hβ0 _ (by have := m_pos k; omega) ?_⟩
  have h1 : ((A + 3) / F + 1) / Real.log 2 ≤ (β : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  rw [div_le_iff₀ hl2] at h1
  have := quad_large hF hA0 h1
  linarith

/-! ## The policy -/

def beta (k : ℕ) : ℕ := Nat.find (feasible_exists S k)
def L (k : ℕ) : ℕ := Selector.Planner.L S.P (beta S k)
def d (k : ℕ) : ℕ := Selector.Planner.d S.P (beta S k)
def n0 (k : ℕ) : ℕ := Selector.Planner.n0 S.P (beta S k)
def bits (k i : ℕ) : ℕ := Selector.Planner.bits S.P (beta S k) i
/-- `log₂ W = ∑_i n₀ r_i`. -/
def logW (k : ℕ) : ℕ := Selector.Planner.logW S.P (beta S k)
/-- Ambient dimension `Q = ∑ n₀ 2^(r_i)`. -/
def Q (k : ℕ) : ℕ := ∑ i ∈ range (d S k), n0 S k * 2 ^ bits S k i
/-- The polynomial base of the ledger bounds (as accepted). -/
def poly (k : ℕ) : ℕ := L S k + 2 * beta S k + 4

theorem beta_feasible (k : ℕ) : Feasible S k (beta S k) := Nat.find_spec (feasible_exists S k)

theorem beta_ok (k : ℕ) : BudgetOK S.P S.δn S.δd (2 * m k) (beta S k) := (beta_feasible S k).2.2

theorem L_eq (k : ℕ) : L S k = d S k * n0 S k := rfl

theorem d_le (k : ℕ) : d S k ≤ 3 * S.P.D := planner_d_le _ _

theorem L_le_beta' (k : ℕ) : L S k ≤ beta S k := L_le_beta _ S.hN1 _

/-! ## The capacity test -/

private lemma clog_two_m (k : ℕ) : z k + 2 ≤ Nat.clog 2 (2 * m k) := by
  have : z k + 1 < Nat.clog 2 (2 * m k) := by
    rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
    unfold m; rw [pow_succ]; omega
  omega

/-- The budget test with the band factor, in log form:
`δd (2L + z + 2) + 8 δn β L ≤ δd log₂ W`. -/
theorem budget_ge (k : ℕ) :
    S.δd * (2 * L S k + z k + 2) + 8 * S.δn * beta S k * L S k ≤ S.δd * logW S k := by
  have h := beta_ok S k
  unfold BudgetOK at h
  have hc := clog_two_m k
  have : S.δd * (2 * L S k + z k + 2) ≤ S.δd * (2 * L S k + Nat.clog 2 (2 * m k)) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold L logW
  unfold L at this
  omega

/-- The capacity test: `2L + z + 2 ≤ log₂ W`. -/
theorem capacity_ge (k : ℕ) : 2 * L S k + z k + 2 ≤ logW S k := by
  have h := budget_ge S k
  have : S.δd * (2 * L S k + z k + 2) ≤ S.δd * logW S k := by omega
  exact Nat.le_of_mul_le_mul_left this S.hδd

/-- The capacity test with the band: `2L + z + 2 + b ≤ log₂ W` for the band width
`b = ⌊8 δn β L / δd⌋` (in label bits). This pays for the selector's charged-group band. -/
theorem capacity_band_ge (k : ℕ) :
    2 * L S k + z k + 2 + 8 * S.δn * beta S k * L S k / S.δd ≤ logW S k := by
  have h := budget_ge S k
  have hb : S.δd * (8 * S.δn * beta S k * L S k / S.δd) ≤ 8 * S.δn * beta S k * L S k :=
    Nat.mul_div_le _ _
  have : S.δd * (2 * L S k + z k + 2 + 8 * S.δn * beta S k * L S k / S.δd) ≤ S.δd * logW S k := by
    rw [Nat.mul_add]; omega
  exact Nat.le_of_mul_le_mul_left this S.hδd

/-- The capacity test in multiplicative form: `2 · 4^L · m ≤ W = 2^(log₂ W)`. -/
theorem capacity_test (k : ℕ) : 2 * (4 ^ L S k * m k) ≤ 2 ^ logW S k := by
  have h4 : 4 ^ L S k = 2 ^ (2 * L S k) := by rw [pow_mul]; norm_num
  calc 2 * (4 ^ L S k * m k) ≤ 2 * (2 ^ (2 * L S k) * 2 ^ (z k + 1)) := by
        rw [h4]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (m_le k))
    _ = 2 ^ (2 * L S k + z k + 2) := by rw [← pow_add]; ring
    _ ≤ 2 ^ logW S k := Nat.pow_le_pow_right (by norm_num) (capacity_ge S k)

/-- The budget test `W ≥ 2·4^L·m·B^(8δL)` (`δ = δn/δd`, `B = 2^β`), raised to the power `δd`. -/
theorem budget_test (k : ℕ) :
    (2 * (4 ^ L S k * m k)) ^ S.δd * 2 ^ (8 * S.δn * beta S k * L S k) ≤
      2 ^ (S.δd * logW S k) := by
  have h4 : 4 ^ L S k = 2 ^ (2 * L S k) := by rw [pow_mul]; norm_num
  have h1 : 2 * (4 ^ L S k * m k) ≤ 2 ^ (2 * L S k + z k + 2) := by
    calc 2 * (4 ^ L S k * m k) ≤ 2 * (2 ^ (2 * L S k) * 2 ^ (z k + 1)) := by
          rw [h4]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (m_le k))
      _ = 2 ^ (2 * L S k + z k + 2) := by rw [← pow_add]; ring
  calc (2 * (4 ^ L S k * m k)) ^ S.δd * 2 ^ (8 * S.δn * beta S k * L S k)
      ≤ (2 ^ (2 * L S k + z k + 2)) ^ S.δd * 2 ^ (8 * S.δn * beta S k * L S k) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
    _ = 2 ^ (S.δd * (2 * L S k + z k + 2) + 8 * S.δn * beta S k * L S k) := by
        rw [← pow_mul, ← pow_add, mul_comm (2 * L S k + z k + 2)]
    _ ≤ 2 ^ (S.δd * logW S k) := Nat.pow_le_pow_right (by norm_num) (budget_ge S k)

/-- The planner's mass margin at `L`: `3^L · 2^(−σL) ≤ B` (`σ = θn/θd`). -/
theorem three_pow_le_budget (k : ℕ) :
    (3 : ℝ) ^ L S k * (2 : ℝ) ^ (-((S.P.θn : ℝ) / S.P.θd * L S k)) ≤ 2 ^ (beta S k : ℝ) :=
  Selector.Survivors.three_pow_le_budget S.P (fits_L S.P _)


/-! ## Structural facts at every width -/

theorem d_pos (k : ℕ) : 1 ≤ d S k := by
  have h := (beta_feasible S k).1
  change 1 ≤ d S k * n0 S k at h
  rcases Nat.eq_zero_or_pos (d S k) with h0 | h0
  · rw [h0, zero_mul] at h; omega
  · exact h0

theorem n0_pos (k : ℕ) : 1 ≤ n0 S k := by
  have h := (beta_feasible S k).1
  change 1 ≤ d S k * n0 S k at h
  rcases Nat.eq_zero_or_pos (n0 S k) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

theorem L_pos (k : ℕ) : 1 ≤ L S k := (beta_feasible S k).1

theorem bits_pos (k : ℕ) : ∀ i < d S k, 1 ≤ bits S k i := (beta_feasible S k).2.1

theorem d_le_L (k : ℕ) : d S k ≤ L S k := by
  rw [L_eq]; exact Nat.le_mul_of_pos_right _ (n0_pos S k)

theorem d_odd (k : ℕ) : Odd (d S k) := planner_d_odd _ _ (Nat.one_le_iff_ne_zero.mp (d_pos S k))

theorem n0_odd (k : ℕ) : Odd (n0 S k) := by
  have h := n0_pos S k
  change 1 ≤ 2 ^ Selector.Planner.j S.P (beta S k) - 1 at h
  change Odd (2 ^ Selector.Planner.j S.P (beta S k) - 1)
  set j := Selector.Planner.j S.P (beta S k)
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · rw [h0] at h; simp at h
  · have e : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    have := Nat.one_le_two_pow (n := j - 1)
    exact ⟨2 ^ (j - 1) - 1, by omega⟩

theorem L_odd (k : ℕ) : Odd (L S k) ∧ 1 ≤ L S k := ⟨(d_odd S k).mul (n0_odd S k), L_pos S k⟩

theorem L_odd_eventually : ∀ᶠ k : ℕ in atTop, Odd (L S k) ∧ 1 ≤ L S k :=
  Filter.Eventually.of_forall (L_odd S)

/-- Equal blocks: the block sizes `n₀` sum to `L`. -/
theorem sum_blockSize (k : ℕ) : ∑ _i ∈ range (d S k), n0 S k = L S k := by
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, L_eq]

/-- The alphabet bound of block `i`: `2^(r_i) · 17^(2 n₀(i+1)) ≤ 4^β · 8^(2 n₀(i+1))`. -/
theorem bits_spec (k i : ℕ) (hi : i < d S k) :
    2 ^ bits S k i * 17 ^ (2 * (n0 S k * (i + 1))) ≤
      2 ^ (2 * beta S k) * 8 ^ (2 * (n0 S k * (i + 1))) := by
  set s := n0 S k * (i + 1)
  have hq : 2 ^ bits S k i ≤ 2 ^ (2 * beta S k) * 8 ^ (2 * s) / 17 ^ (2 * s) := by
    change 2 ^ Nat.log 2 (2 ^ (2 * beta S k) * 8 ^ (2 * s) / 17 ^ (2 * s)) ≤ _
    rcases Nat.eq_zero_or_pos (2 ^ (2 * beta S k) * 8 ^ (2 * s) / 17 ^ (2 * s)) with h0 | h0
    · have hb := bits_pos S k i hi
      change 1 ≤ Nat.log 2 (2 ^ (2 * beta S k) * 8 ^ (2 * s) / 17 ^ (2 * s)) at hb
      rw [h0] at hb; simp at hb
    · exact Nat.pow_log_le_self 2 h0.ne'
  calc 2 ^ bits S k i * 17 ^ (2 * s) ≤
        2 ^ (2 * beta S k) * 8 ^ (2 * s) / 17 ^ (2 * s) * 17 ^ (2 * s) :=
        Nat.mul_le_mul_right _ hq
    _ ≤ 2 ^ (2 * beta S k) * 8 ^ (2 * s) := Nat.div_mul_le_self _ _

theorem bits_le (k i : ℕ) : bits S k i ≤ 2 * beta S k := bitsAt_le _ _

theorem logW_le' (k : ℕ) : logW S k ≤ 2 * beta S k * L S k := logW_le _ _

theorem L_mul_N'_le' (k : ℕ) : (L S k : ℝ) * N' S.P ≤ beta S k * Real.log 2 := L_mul_N'_le _ _

/-! ## Helper lemmas (asymptotics; copies of the private lemmas of `Cube/Policy.lean`) -/

private lemma logWidth_nonneg (k : ℕ) : 0 ≤ logWidth k := by
  unfold logWidth; exact Real.log_nonneg (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)

private lemma u_mul_log2_le (k : ℕ) : (u k : ℝ) * Real.log 2 ≤ logWidth k := by
  have h1 : 2 ^ u k ≤ k + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ)) ^ u k ≤ (k : ℝ) + 1 := by exact_mod_cast h1
  have := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at this; unfold logWidth; exact this

private lemma logWidth_lt (k : ℕ) : logWidth k < ((u k : ℝ) + 1) * Real.log 2 := by
  have h1 : k + 1 < 2 ^ (u k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : (k : ℝ) + 1 < (2 : ℝ) ^ (u k + 1) := by exact_mod_cast h1
  have := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow] at this; unfold logWidth; push_cast at this; linarith

theorem two_z_le (k : ℕ) : 2 * z k ≤ u k := by unfold z; omega

private lemma z_mul_log2_le (k : ℕ) : 2 * (z k : ℝ) * Real.log 2 ≤ logWidth k := by
  have h : ((2 * z k : ℕ) : ℝ) ≤ u k := by exact_mod_cast two_z_le k
  have := u_mul_log2_le k
  push_cast at h
  nlinarith [log2_pos]

private lemma eventually_ge_sqrt (T : ℝ) : ∀ᶠ k : ℕ in atTop, T ≤ Real.sqrt (logWidth k) := by
  rw [Filter.eventually_atTop]
  refine ⟨⌈Real.exp (T ^ 2)⌉₊, fun k hk => ?_⟩
  rcases le_or_gt T 0 with hT | hT
  · exact hT.trans (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  unfold logWidth
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : Real.exp (T ^ 2) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  linarith

private lemma sqrtu_mul_log2_le (k : ℕ) :
    (Nat.sqrt (u k) : ℝ) * Real.log 2 ≤ Real.sqrt (logWidth k) := by
  have hℓ := log2_pos
  have hℓ1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  apply Real.le_sqrt_of_sq_le
  have h1 : ((Nat.sqrt (u k) * Nat.sqrt (u k) : ℕ) : ℝ) ≤ u k := by
    exact_mod_cast Nat.sqrt_le (u k)
  push_cast at h1
  have h2 := u_mul_log2_le k
  have h0 : (0 : ℝ) ≤ Nat.sqrt (u k) := Nat.cast_nonneg _
  calc ((Nat.sqrt (u k) : ℝ) * Real.log 2) ^ 2
      = (Nat.sqrt (u k) : ℝ) * Nat.sqrt (u k) * Real.log 2 * Real.log 2 := by ring
    _ ≤ (u k : ℝ) * Real.log 2 * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hℓ.le) hℓ1.le hℓ.le
        have : (0 : ℝ) ≤ u k := Nat.cast_nonneg _
        positivity
    _ ≤ logWidth k := by linarith

private lemma sqrt_lt_sqrtu (k : ℕ) : Real.sqrt (logWidth k) < (Nat.sqrt (u k) : ℝ) + 1 := by
  have hℓ := log2_pos
  have hℓ1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : u k + 1 ≤ (Nat.sqrt (u k) + 1) * (Nat.sqrt (u k) + 1) := Nat.lt_succ_sqrt (u k)
  have h1' : ((u k : ℝ) + 1) ≤ ((Nat.sqrt (u k) : ℝ) + 1) ^ 2 := by
    have : ((u k + 1 : ℕ) : ℝ) ≤ (((Nat.sqrt (u k) + 1) * (Nat.sqrt (u k) + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at this; nlinarith
  have h2 := logWidth_lt k
  have h3 : logWidth k < (u k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ u k := Nat.cast_nonneg _
    nlinarith
  rw [Real.sqrt_lt' (by positivity)]
  linarith

private lemma sqrt_mul_log_le {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ y : ℝ, 0 ≤ y → (Real.sqrt y + 1) * Real.log (3 * y + 4) ≤ ε * y + B := by
  set P := 24 / ε with hP
  have hP0 : 0 < P := by positivity
  refine ⟨8 * P ^ 3 + 32 / P, fun y hy => ?_⟩
  set p := Real.sqrt (Real.sqrt (3 * y + 4)) with hp
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = Real.sqrt (3 * y + 4) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hp4 : p ^ 4 = 3 * y + 4 := by
    rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hp2, Real.sq_sqrt (by linarith)]
  have hp1 : 1 ≤ p ^ 2 := by
    rw [hp2]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hppos : 0 < p := by
    rcases hp0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hp1; norm_num at hp1
  have hlog : Real.log (3 * y + 4) ≤ 4 * p := by
    rw [← hp4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hppos
    push_cast; linarith
  have hlog0 : 0 ≤ Real.log (3 * y + 4) := Real.log_nonneg (by linarith)
  have hsy : Real.sqrt y + 1 ≤ 2 * p ^ 2 := by
    have : Real.sqrt y ≤ Real.sqrt (3 * y + 4) := Real.sqrt_le_sqrt (by linarith)
    rw [← hp2] at this; linarith
  have hmain : (Real.sqrt y + 1) * Real.log (3 * y + 4) ≤ 8 * p ^ 3 := by
    calc (Real.sqrt y + 1) * Real.log (3 * y + 4) ≤ (2 * p ^ 2) * (4 * p) :=
          mul_le_mul hsy hlog hlog0 (by positivity)
      _ = 8 * p ^ 3 := by ring
  refine hmain.trans ?_
  have hPd : 0 < 32 / P := by positivity
  rcases le_or_gt p P with h | h
  · have : p ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hp0 h 3
    nlinarith
  · have e : 8 * p ^ 3 * P ≤ 8 * p ^ 4 := by
      have : p ^ 3 * P ≤ p ^ 3 * p := mul_le_mul_of_nonneg_left h.le (by positivity)
      nlinarith
    rw [hp4] at e
    have e2 : 8 * p ^ 3 ≤ (8 * (3 * y + 4)) / P := by rw [le_div_iff₀ hP0]; exact e
    have e3 : (8 * (3 * y + 4)) / P = ε * y + 32 / P := by
      rw [hP]; field_simp; ring
    have : 0 ≤ 8 * P ^ 3 := by positivity
    linarith

private lemma natpow_eq_exp (n e : ℕ) (hn : 0 < n) :
    ((n : ℕ) : ℝ) ^ e = Real.exp ((e : ℝ) * Real.log n) := by
  rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hn)]

private lemma poly_pos (k : ℕ) : 0 < poly S k := by unfold poly; omega

/-! ## Small facts about `z` and `m` (as accepted) -/

theorem two_pow_z_sq_le (k : ℕ) : 2 ^ z k * 2 ^ z k ≤ k + 1 := by
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by norm_num) (show z k + z k ≤ u k by have := two_z_le k; omega)).trans
    (Nat.pow_log_le_self 2 (by omega))

/-- `m ≤ 2√(k+1)`. -/
theorem m_le_sqrt (k : ℕ) : (m k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
  have h1 : ((2 ^ z k * 2 ^ z k : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast two_pow_z_sq_le k
  have h2 : (2 : ℝ) ^ z k ≤ Real.sqrt ((k : ℝ) + 1) := by
    apply Real.le_sqrt_of_sq_le; push_cast at h1; nlinarith
  have h3 : (1 : ℝ) ≤ 2 ^ z k := one_le_pow₀ (by norm_num)
  unfold m; push_cast; linarith

theorem m_odd (k : ℕ) (hz : 1 ≤ z k) : Odd (m k) := by
  unfold m
  have : Even (2 ^ z k) := (Nat.even_pow' (by omega)).2 even_two
  exact this.add_one

theorem z_tendsto : Tendsto z atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  set n := 2 * D0 + 2 * b + 2 with hn
  refine ⟨2 ^ (n * n), fun k hk => ?_⟩
  have hu : n * n ≤ u k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  set s := Nat.sqrt (u k) with hs
  have h1 : n ≤ s := Nat.le_sqrt.2 hu
  have hss : s * s ≤ u k := Nat.sqrt_le (u k)
  have h2 : s * n ≤ s * s := Nat.mul_le_mul_left _ h1
  have h3 : b ≤ b * s := Nat.le_mul_of_pos_right b (by omega)
  have e : s * n = 2 * (D0 * s) + 2 * (b * s) + 2 * s := by rw [hn]; ring
  unfold z
  rw [← hs]
  omega

theorem eventually_z (n : ℕ) : ∀ᶠ k : ℕ in atTop, n ≤ z k :=
  z_tendsto.eventually_ge_atTop n

/-! ## The budget grows: the planner's eventual structure at every large width -/

theorem beta_tendsto : Tendsto (beta S) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [eventually_z (2 * (b * b))] with k hk
  by_contra hlt
  push Not at hlt
  have h1 := capacity_ge S k
  have h2 := logW_le' S k
  have h3 : beta S k * L S k ≤ beta S k * beta S k := Nat.mul_le_mul_left _ (L_le_beta' S k)
  have h4 : beta S k * beta S k < b * b := Nat.mul_self_lt_mul_self hlt
  have e : 2 * beta S k * L S k = 2 * (beta S k * L S k) := by ring
  omega

/-- The planner's block structure at every large width: `n₀ ≥ 1`, `D ≤ d ≤ 3D`,
`L N' ≤ β ln 2` and `(1/N' − 2/D) β ln 2 ≤ L`. -/
theorem structure_k : ∀ᶠ k : ℕ in atTop, 1 ≤ n0 S k ∧ S.P.D ≤ d S k ∧ d S k ≤ 3 * S.P.D ∧
    (L S k : ℝ) * N' S.P ≤ beta S k * Real.log 2 ∧
    (1 / N' S.P - 2 / S.P.D) * (beta S k * Real.log 2) ≤ L S k :=
  (beta_tendsto S).eventually (Selector.Planner.structure_eventually (P := S.P) S.hN1 S.hD3)

/-- If `(1/N' − 2/D) ln 2 ≥ 1/2` then `β ≤ 2L` eventually, so `8^β ≤ C · 64^L` for a constant
`C` (the accepted form has `C = 729` at every width). -/
theorem eight_pow_le (hE : 1 / 2 ≤ (1 / N' S.P - 2 / S.P.D) * Real.log 2) :
    ∃ C : ℕ, ∀ k, 8 ^ beta S k ≤ C * 64 ^ L S k := by
  have hev : ∀ᶠ k : ℕ in atTop, 8 ^ beta S k ≤ 64 ^ L S k := by
    filter_upwards [structure_k S] with k hk
    obtain ⟨-, -, -, -, h5⟩ := hk
    have hβ : (beta S k : ℝ) ≤ 2 * L S k := by
      have hb0 : (0 : ℝ) ≤ beta S k := Nat.cast_nonneg _
      have : (beta S k : ℝ) * (1 / 2) ≤ beta S k * ((1 / N' S.P - 2 / S.P.D) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hE hb0
      nlinarith
    have hβ' : beta S k ≤ 2 * L S k := by exact_mod_cast hβ
    calc 8 ^ beta S k ≤ 8 ^ (2 * L S k) := Nat.pow_le_pow_right (by norm_num) hβ'
      _ = 64 ^ L S k := by rw [pow_mul]; norm_num
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨∑ k ∈ range K, 8 ^ beta S k + 1, fun k => ?_⟩
  have h64 : 1 ≤ 64 ^ L S k := Nat.one_le_pow _ _ (by norm_num)
  rcases lt_or_ge k K with hk | hk
  · have : 8 ^ beta S k ≤ ∑ k ∈ range K, 8 ^ beta S k :=
      Finset.single_le_sum (f := fun k => 8 ^ beta S k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hk)
    calc 8 ^ beta S k ≤ (∑ k ∈ range K, 8 ^ beta S k + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h64
  · calc 8 ^ beta S k ≤ 64 ^ L S k := hK k hk
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

/-- Every block alphabet is nonempty (part of `beta_feasible`; stated as the accepted
eventual form). -/
theorem bits_pos_eventually : ∀ᶠ k : ℕ in atTop, ∀ i < d S k, 1 ≤ bits S k i :=
  Filter.Eventually.of_forall (bits_pos S)

/-! ## Limiting constants -/

theorem Flim_pos : 0 < Flim S := S.hpos

/-- The local axis coefficient: `√(1/(4 Flim))`. -/
noncomputable def axisLimit : ℝ := Real.sqrt (1 / (4 * Flim S))

theorem axisLimit_pos : 0 < axisLimit S := by
  have := Flim_pos S; unfold axisLimit; positivity

theorem axisLimit_sq : axisLimit S ^ 2 = 1 / (4 * Flim S) := by
  have := Flim_pos S
  unfold axisLimit
  rw [Real.sq_sqrt (by positivity)]

/-- `√(1/(4F))` is above the axis limit for every `0 < F ≤ Flim`. -/
theorem axisLimit_le_of_F {F : ℝ} (hF0 : 0 < F) (hF : F ≤ Flim S) :
    axisLimit S ≤ Real.sqrt (1 / (4 * F)) := by
  unfold axisLimit
  apply Real.sqrt_le_sqrt
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- A numeric sufficient condition for the hypothesis of `ordinary_margin`. -/
theorem axisLimit_lt_N' (h : 1 < 4 * Flim S * N' S.P ^ 2) : axisLimit S < N' S.P := by
  have hF := Flim_pos S
  have hN : 0 < N' S.P := by linarith [S.hN1]
  have hsq : axisLimit S ^ 2 < N' S.P ^ 2 := by
    rw [axisLimit_sq, div_lt_iff₀ (by positivity)]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 hN.le hsq

/-! ## Asymptotic margins used by the ledger -/

private lemma beta_bound {a' : ℝ} (ha : axisLimit S < a') :
    ∀ᶠ k : ℕ in atTop, (beta S k : ℝ) * Real.log 2 ≤ a' * Real.sqrt (logWidth k) := by
  have hℓ := log2_pos
  have hFl := Flim_pos S
  have hax := axisLimit_pos S
  set a'' := (axisLimit S + a') / 2 with ha''
  have ha''1 : axisLimit S < a'' := by linarith
  have ha''2 : a'' < a' := by linarith
  have ha''0 : 0 < a'' := by linarith
  have hsq : axisLimit S ^ 2 < a'' ^ 2 := pow_lt_pow_left₀ ha''1 hax.le (by norm_num)
  rw [axisLimit_sq] at hsq
  have h1 : 1 < 4 * Flim S * a'' ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hsq; linarith
  have hq : 1 / (4 * a'' ^ 2) < Flim S := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  set F := (1 / (4 * a'' ^ 2) + Flim S) / 2 with hFdef
  have hFlt : F < Flim S := by rw [hFdef]; linarith
  have hgt : 1 / (4 * a'' ^ 2) < F := by rw [hFdef]; linarith
  have hF0 : 0 < F := lt_of_le_of_lt (by positivity) hgt
  set g := F * a'' ^ 2 - 1 / 4 with hg
  have hg0 : 0 < g := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * a'' ^ 2)).mp hgt
    rw [hg]; nlinarith
  obtain ⟨B₁, hB₁⟩ := large_ok S
  obtain ⟨β₀, hβ₀⟩ := budget_large S hFlt
  set b := a'' / Real.log 2 with hb
  have hb0 : 0 < b := div_pos ha''0 hℓ
  have hbl : b * Real.log 2 = a'' := by rw [hb]; field_simp
  filter_upwards [eventually_ge_sqrt (max (max (((max β₀ B₁ : ℕ) : ℝ) / b) 1)
      (max ((2 * a'' + 3 * Real.log 2 + 1) / g) (Real.log 2 / (a' - a''))))] with k hk
  set t := Real.sqrt (logWidth k) with ht
  have ht2 : t ^ 2 = logWidth k := Real.sq_sqrt (logWidth_nonneg k)
  have hbB : ((max β₀ B₁ : ℕ) : ℝ) ≤ b * t := by
    have := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
    rwa [div_le_iff₀ hb0, mul_comm] at this
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have htg : 2 * a'' + 3 * Real.log 2 + 1 ≤ g * t := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
    rw [div_le_iff₀ hg0] at this; linarith
  have hlt : Real.log 2 ≤ (a' - a'') * t := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    rwa [div_le_iff₀ (by linarith), mul_comm] at this
  set β₁ := ⌈b * t⌉₊ with hβ₁
  have hβ₁ge : b * t ≤ (β₁ : ℝ) := Nat.le_ceil _
  have hβ₁lt : (β₁ : ℝ) < b * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmax : max β₀ B₁ ≤ β₁ := by exact_mod_cast hbB.trans hβ₁ge
  have hy1 : a'' * t ≤ β₁ * Real.log 2 := by
    rw [← hbl]; nlinarith
  have hy2 : (β₁ : ℝ) * Real.log 2 < a'' * t + Real.log 2 := by
    rw [← hbl]; nlinarith
  have h2m0 : (0 : ℝ) < ((2 * m k : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := m_pos k; omega)
  have hlogm : Real.log ((2 * m k : ℕ) : ℝ) ≤ logWidth k / 2 + 2 * Real.log 2 := by
    have h2m : 2 * m k ≤ 2 ^ (z k + 2) := by have := m_le k; rw [pow_succ]; omega
    have : ((2 * m k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (z k + 2) := by exact_mod_cast h2m
    have hl := Real.log_le_log h2m0 this
    rw [Real.log_pow] at hl
    have hz := z_mul_log2_le k
    push_cast at hl ⊢; nlinarith
  have hfeas : Feasible S k β₁ := by
    obtain ⟨hL, hbp⟩ := hB₁ β₁ (le_of_max_le_right hmax)
    refine ⟨hL, hbp, hβ₀ β₁ (le_of_max_le_left hmax) _ (by have := m_pos k; omega) ?_⟩
    have hFy : F * (a'' * t) ^ 2 ≤ F * ((β₁ : ℝ) * Real.log 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hF0.le
      exact pow_le_pow_left₀ (by positivity) hy1 2
    have e : F * (a'' * t) ^ 2 = g * t ^ 2 + 1 / 4 * logWidth k := by
      rw [hg, ← ht2]; ring
    have h6 : (2 * a'' + 3 * Real.log 2 + 1) * t ≤ g * t * t :=
      mul_le_mul_of_nonneg_right htg (by linarith)
    have h5 : (3 * Real.log 2 + 1) * 1 ≤ (3 * Real.log 2 + 1) * t :=
      mul_le_mul_of_nonneg_left ht1 (by positivity)
    have e5 : g * t ^ 2 = g * t * t := by ring
    have e6 : (2 * a'' + 3 * Real.log 2 + 1) * t = 2 * (a'' * t) + (3 * Real.log 2 + 1) * t := by
      ring
    linarith
  have hle : beta S k ≤ β₁ := Nat.find_min' (feasible_exists S k) hfeas
  have hle' : (beta S k : ℝ) ≤ β₁ := by exact_mod_cast hle
  have := mul_le_mul_of_nonneg_right hle' hℓ.le
  linarith

private lemma poly_small (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      ((c * (d S k + 1) : ℕ) : ℝ) * Real.log ((poly S k : ℕ) : ℝ) ≤
        δ * Real.sqrt (logWidth k) := by
  have hℓ := log2_pos
  set c' : ℕ := c * (3 * S.P.D + 1) with hc'
  set b1 := (axisLimit S + 1) / Real.log 2 with hb1
  have hb10 : 0 < b1 := by have := axisLimit_pos S; positivity
  set ε := δ / (2 * ((c' : ℝ) + 1) * b1) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨B, hB⟩ := sqrt_mul_log_le hε0
  have hB0 : 0 ≤ B := by
    have := hB 0 le_rfl
    simp at this; nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  filter_upwards [beta_bound S (show axisLimit S < axisLimit S + 1 by linarith),
    eventually_ge_sqrt (2 * c' * B / δ)] with k hk1 hk2
  set t := Real.sqrt (logWidth k)
  set β := beta S k with hβ
  have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  have hβt : (β : ℝ) ≤ b1 * t := by
    rw [hb1, div_mul_eq_mul_div, le_div_iff₀ hℓ]; linarith
  have hLb : L S k ≤ β := L_le_beta' S k
  have hlog : Real.log ((poly S k : ℕ) : ℝ) ≤ Real.log (3 * β + 4) := by
    apply Real.log_le_log (by unfold poly; positivity)
    have : ((L S k : ℕ) : ℝ) ≤ β := by exact_mod_cast hLb
    unfold poly; push_cast; linarith
  have hlog0 : 0 ≤ Real.log ((poly S k : ℕ) : ℝ) :=
    Real.log_nonneg (by unfold poly; push_cast; have : (0 : ℝ) ≤ L S k := Nat.cast_nonneg _; linarith)
  have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  have hcd : ((c * (d S k + 1) : ℕ) : ℝ) ≤ c' := by
    exact_mod_cast Nat.mul_le_mul_left c (by have := d_le S k; omega)
  have hl3 : 0 ≤ Real.log (3 * (β : ℝ) + 4) := Real.log_nonneg (by linarith)
  have hs0 : 0 ≤ Real.sqrt (β : ℝ) := Real.sqrt_nonneg _
  have h1 : ((c * (d S k + 1) : ℕ) : ℝ) * Real.log ((poly S k : ℕ) : ℝ) ≤
      c' * ((Real.sqrt β + 1) * Real.log (3 * β + 4)) := by
    calc ((c * (d S k + 1) : ℕ) : ℝ) * Real.log ((poly S k : ℕ) : ℝ)
        ≤ (c' : ℝ) * Real.log (3 * β + 4) := mul_le_mul hcd hlog hlog0 hc0
      _ ≤ c' * ((Real.sqrt β + 1) * Real.log (3 * β + 4)) := by
        apply mul_le_mul_of_nonneg_left _ hc0; nlinarith
  have h2 := hB β hβ0
  have hcB : c' * B ≤ δ / 2 * t := by
    have := hk2; rw [div_le_iff₀ hδ] at this; linarith
  have hεb : c' * ε * b1 ≤ δ / 2 := by
    have e : (c' : ℝ) * ε * b1 = δ / 2 * (c' / (c' + 1)) := by
      rw [hε]; field_simp
    rw [e]
    have : (c' : ℝ) / (c' + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  calc _ ≤ c' * ((Real.sqrt β + 1) * Real.log (3 * β + 4)) := h1
    _ ≤ c' * (ε * β + B) := mul_le_mul_of_nonneg_left h2 hc0
    _ ≤ c' * (ε * (b1 * t) + B) := by
        apply mul_le_mul_of_nonneg_left _ hc0
        nlinarith
    _ = (c' * ε * b1) * t + c' * B := by ring
    _ ≤ δ / 2 * t + δ / 2 * t := by nlinarith
    _ = δ * t := by ring

/-- The local weight bound: the budget `2^β` times a polynomial in `L, β` of degree
proportional to the number of blocks, for any axis coefficient above
`axisLimit = √(1/(4 Flim))`. -/
theorem weight_margin (c : ℕ) {a : ℝ} (ha : axisLimit S < a) :
    ∀ᶠ k : ℕ in atTop,
      ((poly S k : ℕ) : ℝ) ^ (c * (d S k + 1)) * (2 : ℝ) ^ beta S k ≤ squareRootEnvelope a k := by
  set a' := (axisLimit S + a) / 2 with ha'
  filter_upwards [beta_bound S (show axisLimit S < a' by linarith),
    poly_small S c (show 0 < a - a' by linarith)] with k h1 h2
  unfold squareRootEnvelope
  rw [natpow_eq_exp _ _ (poly_pos S k)]
  have h2' : (2 : ℝ) ^ beta S k = Real.exp ((beta S k : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2', ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- `weight_margin` for every `a > √(1/(4F))`, any `0 < F < Flim`. -/
theorem weight_margin_of_F (c : ℕ) {F a : ℝ} (hF0 : 0 < F) (hF : F < Flim S)
    (ha : Real.sqrt (1 / (4 * F)) < a) :
    ∀ᶠ k : ℕ in atTop,
      ((poly S k : ℕ) : ℝ) ^ (c * (d S k + 1)) * (2 : ℝ) ^ beta S k ≤ squareRootEnvelope a k :=
  weight_margin S c ((axisLimit_le_of_F S hF0 hF.le).trans_lt ha)

/-- The ambient dimension is at most `8^β`. -/
theorem Q_le (k : ℕ) : Q S k ≤ 8 ^ beta S k := by
  have h1 : Q S k ≤ L S k * 4 ^ beta S k := by
    unfold Q
    calc ∑ i ∈ range (d S k), n0 S k * 2 ^ bits S k i
        ≤ ∑ i ∈ range (d S k), n0 S k * 4 ^ beta S k := by
          apply Finset.sum_le_sum; intro i _
          apply Nat.mul_le_mul_left
          calc 2 ^ bits S k i ≤ 2 ^ (2 * beta S k) := Nat.pow_le_pow_right (by norm_num) (bits_le S k i)
            _ = 4 ^ beta S k := by rw [pow_mul]; norm_num
      _ = L S k * 4 ^ beta S k := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, L_eq]; ring
  have h2 : L S k < 2 ^ beta S k := (L_le_beta' S k).trans_lt Nat.lt_two_pow_self
  calc Q S k ≤ L S k * 4 ^ beta S k := h1
    _ ≤ 2 ^ beta S k * 4 ^ beta S k := Nat.mul_le_mul_right _ h2.le
    _ = 8 ^ beta S k := by rw [← mul_pow]; norm_num

/-- The lower bound `z·log 2 ≥ x/2 - log 2 - D0·√x`. -/
private lemma z_lower (k : ℕ) :
    logWidth k / 2 - Real.log 2 - D0 * Real.sqrt (logWidth k) ≤ z k * Real.log 2 := by
  have hℓ := log2_pos
  have hN : u k ≤ 2 * z k + 2 * (D0 * Nat.sqrt (u k)) + 1 := by unfold z; omega
  have hR : (u k : ℝ) ≤ 2 * z k + 2 * (D0 * Nat.sqrt (u k)) + 1 := by exact_mod_cast hN
  have h1 := logWidth_lt k
  have h2 := sqrtu_mul_log2_le k
  have hD : (0 : ℝ) ≤ D0 := Nat.cast_nonneg _
  have h3 : (D0 : ℝ) * (Nat.sqrt (u k) * Real.log 2) ≤ D0 * Real.sqrt (logWidth k) :=
    mul_le_mul_of_nonneg_left h2 hD
  have h4 : ((u k : ℝ) + 1) * Real.log 2 ≤
      (2 * z k + 2 * (D0 * Nat.sqrt (u k)) + 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hℓ.le
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Every child of width at most `c·Q·⌊k/m⌋` contracts the logarithmic width
below any `ρ > 1/2`. -/
theorem width_margin (c : ℕ) {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    ∀ᶠ k : ℕ in atTop, ∀ w : ℕ, w ≤ c * Q S k * (k / m k) →
      logWidth w ≤ ρ * logWidth k := by
  have hℓ := log2_pos
  set g := ρ - 1 / 2 with hg
  have hg0 : 0 < g := by linarith
  set a1 := axisLimit S + 1 with ha1
  have ha10 : 0 < a1 := by have := axisLimit_pos S; linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hlc : 0 ≤ Real.log ((c : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hD : (0 : ℝ) ≤ D0 := Nat.cast_nonneg _
  filter_upwards [beta_bound S (show axisLimit S < a1 by linarith),
    eventually_ge_sqrt (max 1 ((3 * a1 + D0 + Real.log ((c : ℝ) + 1) + 2 * Real.log 2) / g))]
    with k hk1 hk2 w hw
  set t := Real.sqrt (logWidth k) with ht
  have ht2 : t ^ 2 = logWidth k := Real.sq_sqrt (logWidth_nonneg k)
  have ht1 : 1 ≤ t := (le_max_left _ _).trans hk2
  have htg : 3 * a1 + D0 + Real.log ((c : ℝ) + 1) + 2 * Real.log 2 ≤ g * t := by
    have := (le_max_right _ _).trans hk2; rw [div_le_iff₀ hg0] at this; linarith
  set β := beta S k with hβ
  have hQr : (Q S k : ℝ) ≤ (8 : ℝ) ^ β := by exact_mod_cast Q_le S k
  have hzk : 2 ^ z k ≤ k + 1 :=
    (Nat.pow_le_pow_right (by norm_num) (by have := two_z_le k; omega : z k ≤ u k)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hzr : (2 : ℝ) ^ z k ≤ (k : ℝ) + 1 := by exact_mod_cast hzk
  have hz0 : (0 : ℝ) < 2 ^ z k := by positivity
  have hdiv : ((k / m k : ℕ) : ℝ) ≤ ((k : ℝ) + 1) / 2 ^ z k := by
    refine Nat.cast_div_le.trans ?_
    apply div_le_div₀ (by positivity) (by linarith) hz0
    unfold m; push_cast; linarith
  have h8 : (1 : ℝ) ≤ 8 ^ β := one_le_pow₀ (by norm_num)
  have hE1 : (1 : ℝ) ≤ ((k : ℝ) + 1) / 2 ^ z k := by rw [le_div_iff₀ hz0]; linarith
  have hw' : (w : ℝ) + 1 ≤ ((c : ℝ) + 1) * ((8 : ℝ) ^ β * (((k : ℝ) + 1) / 2 ^ z k)) := by
    have : (w : ℝ) ≤ c * Q S k * ((k / m k : ℕ) : ℝ) := by exact_mod_cast hw
    have e1 : (c : ℝ) * Q S k * ((k / m k : ℕ) : ℝ) ≤
        c * ((8 : ℝ) ^ β * (((k : ℝ) + 1) / 2 ^ z k)) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc0
      exact mul_le_mul hQr hdiv (Nat.cast_nonneg _) (by positivity)
    have e2 : (1 : ℝ) ≤ (8 : ℝ) ^ β * (((k : ℝ) + 1) / 2 ^ z k) := by nlinarith
    nlinarith
  have hlog : logWidth w ≤ Real.log ((c : ℝ) + 1) + β * (3 * Real.log 2) + logWidth k -
      z k * Real.log 2 := by
    unfold logWidth
    refine (Real.log_le_log (by positivity) hw').trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hzl := z_lower k
  rw [← ht] at hzl
  have hgt : (3 * a1 + D0) * t + Real.log ((c : ℝ) + 1) + Real.log 2 ≤ g * t ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_right htg (show (0 : ℝ) ≤ t by linarith)
    have e2 : Real.log ((c : ℝ) + 1) + Real.log 2 ≤
        (Real.log ((c : ℝ) + 1) + Real.log 2) * t := by
      have : 0 ≤ Real.log ((c : ℝ) + 1) + Real.log 2 := by linarith
      nlinarith
    have e3 : t ^ 2 = t * t := by ring
    have e4 : 0 ≤ Real.log 2 * t := mul_nonneg hℓ.le (by linarith)
    rw [e3]
    linarith
  have hb3 : (β : ℝ) * (3 * Real.log 2) ≤ 3 * (a1 * t) := by linarith
  rw [← ht2] at hlog hzl ⊢
  rw [hg] at hgt
  linarith

/-- Eventually `D0·⌊√u⌋ ≤ ⌊u/2⌋`, so `2z + 2·D0·⌊√u⌋ ≤ u`. -/
private lemma z_upper : ∀ᶠ k : ℕ in atTop, 2 * z k + 2 * (D0 * Nat.sqrt (u k)) ≤ u k := by
  filter_upwards [eventually_ge_atTop (2 ^ ((2 * D0) * (2 * D0)))] with k hk
  have hu : (2 * D0) * (2 * D0) ≤ u k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hs : 2 * D0 ≤ Nat.sqrt (u k) := Nat.le_sqrt.2 hu
  have hss : Nat.sqrt (u k) * Nat.sqrt (u k) ≤ u k := Nat.sqrt_le (u k)
  have h1 : Nat.sqrt (u k) * (2 * D0) ≤ Nat.sqrt (u k) * Nat.sqrt (u k) :=
    Nat.mul_le_mul_left _ hs
  have h2 : 2 * (D0 * Nat.sqrt (u k)) ≤ u k := by
    have : 2 * (D0 * Nat.sqrt (u k)) = Nat.sqrt (u k) * (2 * D0) := by ring
    omega
  unfold z
  omega

/-- The ordinary bill: `K · m · 2^(D0·L) · poly^(c(d+1)) ≤ √(k+1)` eventually, for every
constant `K` and degree `c`, provided `axisLimit < N'` (e.g. `axisLimit_lt_N'`). Since
`⌊√u⌋ ≈ √(x/log 2)` while `L ≤ θ·√x` with `θ = (axisLimit + N')/(2N') < 1`, the factor
`2^(-D0·⌊√u⌋)` inside `m` pays `2^(D0·L)`. (The accepted policy had `N' = log 3`.) -/
theorem ordinary_margin (hAx : axisLimit S < N' S.P) (K c : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      (K : ℝ) * m k * (2 : ℝ) ^ (D0 * L S k) * ((poly S k : ℕ) : ℝ) ^ (c * (d S k + 1)) ≤
        Real.sqrt ((k : ℝ) + 1) := by
  have hℓ := log2_pos
  have hN : 0 < N' S.P := by linarith [S.hN1]
  set a' := (axisLimit S + N' S.P) / 2 with ha'
  have ha'1 : axisLimit S < a' := by linarith
  have ha'2 : a' < N' S.P := by linarith
  set η := 1 - a' / N' S.P with hη
  have hη0 : 0 < η := by
    have : a' / N' S.P < 1 := by rw [div_lt_one hN]; exact ha'2
    linarith
  have hD : (0 : ℝ) < D0 := by norm_num [D0]
  set δ := D0 * η * Real.log 2 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hK0 : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg _; linarith)
  filter_upwards [beta_bound S ha'1, poly_small S c hδ0, z_upper,
    eventually_ge_sqrt ((2 * Real.log ((K : ℝ) + 1) + (2 * D0 + 2) * Real.log 2) /
      (D0 * η * Real.log 2))]
    with k h1 h2 h3 h4
  set t := Real.sqrt (logWidth k) with ht
  have ht2 : t ^ 2 = logWidth k := Real.sq_sqrt (logWidth_nonneg k)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have h4' : 2 * Real.log ((K : ℝ) + 1) + (2 * D0 + 2) * Real.log 2 ≤ D0 * η * Real.log 2 * t := by
    have := (div_le_iff₀ (by positivity)).1 h4
    linarith
  -- `L ≤ (1 - η) t`
  have hLN : (L S k : ℝ) * N' S.P ≤ beta S k * Real.log 2 := L_mul_N'_le' S k
  have hLt : (L S k : ℝ) ≤ (1 - η) * t := by
    rw [hη, sub_sub_cancel, div_mul_eq_mul_div, le_div_iff₀ hN]; linarith
  -- `z ≤ u/2 - D0·⌊√u⌋` and `t < ⌊√u⌋ + 1`
  have hz : 2 * (z k : ℝ) + 2 * (D0 * Nat.sqrt (u k)) ≤ u k := by exact_mod_cast h3
  have hs := sqrt_lt_sqrtu k
  rw [← ht] at hs
  have hu := u_mul_log2_le k
  have hzl : 2 * (z k : ℝ) * Real.log 2 ≤ logWidth k - 2 * D0 * (t - 1) * Real.log 2 := by
    have e : 2 * (z k : ℝ) * Real.log 2 ≤ ((u k : ℝ) - 2 * (D0 * Nat.sqrt (u k))) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hℓ.le
    have e2 : (D0 : ℝ) * (t - 1) ≤ D0 * Nat.sqrt (u k) :=
      mul_le_mul_of_nonneg_left (by linarith) hD.le
    nlinarith
  -- the exponential form
  set n := c * (d S k + 1)
  set P : ℝ := ((poly S k : ℕ) : ℝ)
  have hm : (m k : ℝ) ≤ (2 : ℝ) ^ (z k + 1) := by exact_mod_cast m_le k
  have e2 : (2 : ℝ) ^ (z k + 1) = Real.exp (((z k : ℝ) + 1) * Real.log 2) := by
    rw [show ((z k : ℝ) + 1) * Real.log 2 = ((z k + 1 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e3 : (2 : ℝ) ^ (D0 * L S k) = Real.exp (((D0 : ℝ) * L S k) * Real.log 2) := by
    rw [show ((D0 : ℝ) * L S k) * Real.log 2 = ((D0 * L S k : ℕ) : ℝ) * Real.log 2 by
        push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e4 : P ^ n = Real.exp ((n : ℝ) * Real.log P) := natpow_eq_exp _ _ (poly_pos S k)
  have e1 : (K : ℝ) + 1 = Real.exp (Real.log ((K : ℝ) + 1)) := (Real.exp_log (by positivity)).symm
  have esq : Real.sqrt ((k : ℝ) + 1) = Real.exp (logWidth k / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    unfold logWidth; ring_nf
  have hKle : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
  calc (K : ℝ) * m k * (2 : ℝ) ^ (D0 * L S k) * P ^ n
      ≤ ((K : ℝ) + 1) * (2 : ℝ) ^ (z k + 1) * (2 : ℝ) ^ (D0 * L S k) * P ^ n := by
        gcongr
    _ = Real.exp (Real.log ((K : ℝ) + 1) + ((z k : ℝ) + 1) * Real.log 2 +
          ((D0 : ℝ) * L S k) * Real.log 2 + (n : ℝ) * Real.log P) := by
        rw [e2, e3, e4, Real.exp_add, Real.exp_add, Real.exp_add, ← e1]
    _ ≤ Real.exp (logWidth k / 2) := by
        rw [Real.exp_le_exp]
        have hDL : ((D0 : ℝ) * L S k) * Real.log 2 ≤ D0 * ((1 - η) * t) * Real.log 2 := by
          apply mul_le_mul_of_nonneg_right _ hℓ.le
          exact mul_le_mul_of_nonneg_left hLt hD.le
        have h2' : (n : ℝ) * Real.log P ≤ δ * t := by simpa [n, P] using h2
        rw [hδ] at h2'
        nlinarith
    _ = Real.sqrt ((k : ℝ) + 1) := esq.symm

/-- The ordinary margin against the envelope: any `s ≥ 0`. -/
theorem ordinary_margin_env (hAx : axisLimit S < N' S.P) (K c : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ k : ℕ in atTop,
      (K : ℝ) * m k * (2 : ℝ) ^ (D0 * L S k) * ((poly S k : ℕ) : ℝ) ^ (c * (d S k + 1)) ≤
        Real.sqrt ((k : ℝ) + 1) * squareRootEnvelope s k := by
  filter_upwards [ordinary_margin S hAx K c] with k hk
  have h1 : 1 ≤ squareRootEnvelope s k := by
    unfold squareRootEnvelope
    exact Real.one_le_exp (mul_nonneg hs (Real.sqrt_nonneg _))
  have h0 : 0 ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_nonneg _
  nlinarith

end Cube.SelectorPolicy
