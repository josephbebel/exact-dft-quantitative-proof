import Submission.Cube.SelectorHyp
import Submission.Multiscale.Numerics

set_option autoImplicit false

/-! # The width policy of the full-cube step: the exact-mass planner at a configured setup

**Phase B7.** The setup is no longer fixed: it is the field `S` of the configuration class
`Cfg`, which also carries the two numeric hypotheses of the policy margins (`hAx`, `hShape`) and
the selector hypotheses (`hSel`: either length shift `0`, or `SelectorPolicy.SelHyp`). Every
file of the cube tree from here on has `variable [Cfg]`. The former fixed setup (`D = 10^90+1`,
`σ = 0`, `δ = 0`) is `Cube.PolicyZero.cfgZero`. The description below is that of the former
fixed setup.

All parameters are natural-number functions of the Walsh width `k`.

* `u = ⌊log₂(k+1)⌋`, `z = ⌊u/2⌋ - D0·⌊√u⌋` with the fixed `D0 = 16`, and
  `m = 2^z + 1` real queries (odd once `z ≥ 1`), as in the previous (accepted) policy.
* The label alphabet is the one of the shared exact-mass planner `Selector.Planner`, through
  `Cube.SelectorPolicy` at the setup `S₀`: odd block floor `D = Dz = 10^90 + 1`, length shift
  `σ = 0` (`θn = 0`, `θd = 1`, so the length test `Fits` is `3^L ≤ 2^β`) and band width
  `δ = 0`. `β` is the least budget with `L ≥ 1`, nonempty alphabets and
  `log₂ W ≥ 2L + ⌈log₂ 2m⌉`; `L = d·n₀` with `d` blocks of the equal size `n₀ = 2^j - 1`.
* In the multiscale block notation (`Multiscale.Policy.blockSize`, `prefixSize`) of the
  consumers, `blockSize L d i = n₀` and `prefixSize L d i = n₀(i+1)` (`blockSize_eq`,
  `prefixSize_eq`), so the label shape is unchanged in form.

The planner limit is `Flim = F_∞ - 3/Dz` (`Flim_eq`, `F_∞ = 1/log 3 - log(17/8)/(2 (log 3)^2)`)
and the axis coefficient is `axisLimit = √(1/(4 Flim))`. The margins are those of
`Cube.SelectorPolicy` at `S₀`: `weight_margin`, `width_margin`, `ordinary_margin(_env)`
(`axisLimit < log 3`), `eight_pow_le` (`8^β ≤ C·64^L` for a fixed `C`), plus
`three_pow_L_le : 3^L ≤ 2^β` (the length test at `σ = 0`).

The previous version of this file (the accepted policy with `L` the largest odd number with
`3^L ≤ 2^β` and `max 1 ⌊√L⌋` blocks) is in the git history; its helper lemmas were copies of
`Multiscale/Policy.lean`, and the asymptotic lemmas of `Cube.SelectorPolicy` are copies of them
(credit to their authors). -/

namespace Cube.Policy
open Finset Filter
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
open Multiscale.Policy (blockSize prefixSize)
open Selector.Planner (Params N' Fits)

/-- The fixed constant of `log m = x/2 - D0·√x`. -/
def D0 : ℕ := 16

def u (k : ℕ) : ℕ := Nat.log 2 (k + 1)
def z (k : ℕ) : ℕ := u k / 2 - D0 * Nat.sqrt (u k)
def m (k : ℕ) : ℕ := 2 ^ z k + 1

/-! ## The configuration -/

/-- **The policy configuration**: the planner setup and the hypotheses of the policy margins
and of the selector. -/
class Cfg where
  /-- The planner setup (block floor `D`, length shift `σ = θn/θd`, band width `δ = δn/δd`). -/
  S : SelectorPolicy.Setup
  /-- The hypothesis of `ordinary_margin`. -/
  hAx : SelectorPolicy.axisLimit S < N' S.P
  /-- The hypothesis of `eight_pow_le`. -/
  hShape : 1 / 2 ≤ (1 / N' S.P - 2 / S.P.D) * Real.log 2
  /-- The selector hypotheses: length shift `0`, or `SelHyp` (entropy statement and side
  conditions). -/
  hSel : S.P.θn = 0 ∨ ∃ (K : ℕ) (aStar cutoff δE : ℝ), SelectorPolicy.SelHyp S K aStar cutoff δE

variable [Cfg]

/-- The configured setup. -/
def S₀ : SelectorPolicy.Setup := Cfg.S

/-! ## The policy -/

/-- The feasibility test of `Cube.SelectorPolicy` at `S₀`. -/
abbrev Feasible (k β : ℕ) : Prop := SelectorPolicy.Feasible S₀ k β

theorem feasible_exists (k : ℕ) : ∃ β, Feasible k β := SelectorPolicy.feasible_exists S₀ k

def beta (k : ℕ) : ℕ := SelectorPolicy.beta S₀ k
def L (k : ℕ) : ℕ := SelectorPolicy.L S₀ k
def d (k : ℕ) : ℕ := SelectorPolicy.d S₀ k
/-- The common block size `n₀ = 2^j - 1`. -/
def n0 (k : ℕ) : ℕ := SelectorPolicy.n0 S₀ k
def bits (k i : ℕ) : ℕ := SelectorPolicy.bits S₀ k i
/-- `log₂ W = ∑_i n₀ r_i`. -/
def logW (k : ℕ) : ℕ := SelectorPolicy.logW S₀ k
/-- Ambient dimension `Q = ∑ n₀ 2^(r_i)`. -/
def Q (k : ℕ) : ℕ := SelectorPolicy.Q S₀ k
/-- The polynomial base of the ledger bounds (as in `Multiscale.TopLevel.poly`). -/
def poly (k : ℕ) : ℕ := L k + 2 * beta k + 4

theorem beta_eq_find (k : ℕ) : beta k = Nat.find (feasible_exists k) := rfl

theorem beta_feasible (k : ℕ) : Feasible k (beta k) := SelectorPolicy.beta_feasible S₀ k

theorem L_eq (k : ℕ) : L k = d k * n0 k := rfl

theorem L_pos (k : ℕ) : 1 ≤ L k := SelectorPolicy.L_pos S₀ k
theorem d_pos (k : ℕ) : 1 ≤ d k := SelectorPolicy.d_pos S₀ k
theorem n0_pos (k : ℕ) : 1 ≤ n0 k := SelectorPolicy.n0_pos S₀ k
theorem d_le_L (k : ℕ) : d k ≤ L k := SelectorPolicy.d_le_L S₀ k
theorem L_odd (k : ℕ) : Odd (L k) := (SelectorPolicy.L_odd S₀ k).1
theorem L_le_beta (k : ℕ) : L k ≤ beta k := SelectorPolicy.L_le_beta' S₀ k
theorem bits_pos (k : ℕ) : ∀ i < d k, 1 ≤ bits k i := SelectorPolicy.bits_pos S₀ k
theorem bits_le (k i : ℕ) : bits k i ≤ 2 * beta k := SelectorPolicy.bits_le S₀ k i

theorem bits_eq (k i : ℕ) : bits k i = Multiscale.Policy.bitsAt (beta k) (n0 k * (i + 1)) := rfl

/-- Equal blocks: `blockSize L d i = n₀`. -/
theorem blockSize_eq (k i : ℕ) : blockSize (L k) (d k) i = n0 k := by
  unfold blockSize
  have hd := d_pos k
  rw [L_eq, Nat.mul_div_cancel_left _ hd, Nat.mul_mod_right]
  simp

/-- `prefixSize L d i = n₀ (i+1)`. -/
theorem prefixSize_eq (k i : ℕ) : prefixSize (L k) (d k) i = n0 k * (i + 1) := by
  unfold prefixSize
  rw [Finset.sum_congr rfl fun j _ => blockSize_eq k j, sum_const, card_range, smul_eq_mul,
    mul_comm]

theorem sum_blockSize (k : ℕ) : ∑ i ∈ range (d k), blockSize (L k) (d k) i = L k := by
  rw [Finset.sum_congr rfl fun j _ => blockSize_eq k j]
  exact SelectorPolicy.sum_blockSize S₀ k

/-- `log₂ W` in the multiscale block notation. -/
theorem logW_eq (k : ℕ) : logW k = ∑ i ∈ range (d k), blockSize (L k) (d k) i * bits k i := by
  rw [Finset.sum_congr rfl fun j _ => by rw [blockSize_eq k j]]; rfl

/-- The alphabet bound of block `i`: `2^(r_i) 17^(2 n₀(i+1)) ≤ 4^β 8^(2 n₀(i+1))`. -/
theorem bits_spec (k i : ℕ) (hi : i < d k) :
    2 ^ bits k i * 17 ^ (2 * (n0 k * (i + 1))) ≤ 2 ^ (2 * beta k) * 8 ^ (2 * (n0 k * (i + 1))) :=
  SelectorPolicy.bits_spec S₀ k i hi

theorem d_le (k : ℕ) : d k ≤ 3 * S₀.P.D := SelectorPolicy.d_le S₀ k

/-! ## The capacity test -/

theorem capacity_ge (k : ℕ) : 2 * L k + z k + 2 ≤ logW k := SelectorPolicy.capacity_ge S₀ k

/-- The band width of the selector's charged groups, in label bits: `b = ⌊8 δn β L / δd⌋`. -/
def band (k : ℕ) : ℕ := 8 * S₀.δn * beta k * L k / S₀.δd

/-- The capacity test with the band: `2L + z + 2 + b ≤ log₂ W`. -/
theorem capacity_band_ge (k : ℕ) : 2 * L k + z k + 2 + band k ≤ logW k :=
  SelectorPolicy.capacity_band_ge S₀ k

/-- The capacity test in multiplicative form: `2 · 4^L · m ≤ 2^(log₂ W)`. -/
theorem capacity_test (k : ℕ) : 2 * (4 ^ L k * m k) ≤ 2 ^ logW k :=
  SelectorPolicy.capacity_test S₀ k

/-! ## Limiting constants -/

/-- The planner limit at `S₀`. -/
noncomputable def Flim : ℝ := SelectorPolicy.Flim S₀

theorem Flim_pos : 0 < Flim := S₀.hpos

/-- The local axis coefficient of the cube: `√(1/(4 Flim))`. -/
noncomputable def axisLimit : ℝ := Real.sqrt (1 / (4 * Flim))

theorem axisLimit_lt_log3 : axisLimit < N' S₀.P := Cfg.hAx

/-- The hypothesis of `SelectorPolicy.eight_pow_le` at `S₀`. -/
theorem shape_cond : 1 / 2 ≤ (1 / N' S₀.P - 2 / S₀.P.D) * Real.log 2 := Cfg.hShape

/-! ## Asymptotic margins used by the ledger -/

/-- The local weight bound for any axis coefficient above `axisLimit = √(1/(4 Flim))`. -/
theorem weight_margin (c : ℕ) {a : ℝ} (ha : axisLimit < a) :
    ∀ᶠ k : ℕ in atTop,
      ((poly k : ℕ) : ℝ) ^ (c * (d k + 1)) * (2 : ℝ) ^ beta k ≤ squareRootEnvelope a k :=
  SelectorPolicy.weight_margin S₀ c ha

/-- The ambient dimension is at most `8^β`. -/
theorem Q_le (k : ℕ) : Q k ≤ 8 ^ beta k := SelectorPolicy.Q_le S₀ k

/-- `Q` in the multiscale block notation. -/
theorem Q_eq (k : ℕ) : Q k = ∑ i ∈ range (d k), blockSize (L k) (d k) i * 2 ^ bits k i := by
  rw [Finset.sum_congr rfl fun j _ => by rw [blockSize_eq k j]]; rfl

/-- Children of width at most `c·Q·⌊k/m⌋` contract the logarithmic width below any `ρ > 1/2`. -/
theorem width_margin (c : ℕ) {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    ∀ᶠ k : ℕ in atTop, ∀ w : ℕ, w ≤ c * Q k * (k / m k) → logWidth w ≤ ρ * logWidth k :=
  SelectorPolicy.width_margin S₀ c hρ

/-- The ordinary bill: `K · m · 2^(D0·L) · poly^(c(d+1)) ≤ √(k+1)` eventually. -/
theorem ordinary_margin (K c : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      (K : ℝ) * m k * (2 : ℝ) ^ (D0 * L k) * ((poly k : ℕ) : ℝ) ^ (c * (d k + 1)) ≤
        Real.sqrt ((k : ℝ) + 1) :=
  SelectorPolicy.ordinary_margin S₀ axisLimit_lt_log3 K c

/-- The ordinary margin against the envelope: any `s ≥ 0`. -/
theorem ordinary_margin_env (K c : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ k : ℕ in atTop,
      (K : ℝ) * m k * (2 : ℝ) ^ (D0 * L k) * ((poly k : ℕ) : ℝ) ^ (c * (d k + 1)) ≤
        Real.sqrt ((k : ℝ) + 1) * squareRootEnvelope s k :=
  SelectorPolicy.ordinary_margin_env S₀ axisLimit_lt_log3 K c hs

/-! ## Size facts -/

/-- `β ≤ 2L` at every large width. -/
theorem beta_le_two_L : ∀ᶠ k : ℕ in atTop, beta k ≤ 2 * L k := by
  filter_upwards [SelectorPolicy.structure_k S₀] with k hk
  obtain ⟨-, -, -, -, h5⟩ := hk
  have hE := shape_cond
  have hβ : (beta k : ℝ) ≤ 2 * L k := by
    have hb0 : (0 : ℝ) ≤ beta k := Nat.cast_nonneg _
    have : (beta k : ℝ) * (1 / 2) ≤ beta k * ((1 / N' S₀.P - 2 / S₀.P.D) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hE hb0
    change (1 / N' S₀.P - 2 / S₀.P.D) * (beta k * Real.log 2) ≤ L k at h5
    nlinarith
  exact_mod_cast hβ

/-- The constant of `eight_pow_le`. -/
noncomputable def eightC : ℕ := (SelectorPolicy.eight_pow_le S₀ shape_cond).choose

/-- `8^β ≤ eightC · 64^L` at every width (the accepted policy had the constant `729`). -/
theorem eight_pow_le (k : ℕ) : 8 ^ beta k ≤ eightC * 64 ^ L k :=
  (SelectorPolicy.eight_pow_le S₀ shape_cond).choose_spec k

theorem two_z_le (k : ℕ) : 2 * z k ≤ u k := by unfold z; omega

theorem two_pow_z_sq_le (k : ℕ) : 2 ^ z k * 2 ^ z k ≤ k + 1 := SelectorPolicy.two_pow_z_sq_le k

/-- `m ≤ 2√(k+1)`. -/
theorem m_le_sqrt (k : ℕ) : (m k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := SelectorPolicy.m_le_sqrt k

theorem L_odd_eventually : ∀ᶠ k : ℕ in atTop, Odd (L k) ∧ 1 ≤ L k :=
  Filter.Eventually.of_forall fun k => ⟨L_odd k, L_pos k⟩

theorem m_odd (k : ℕ) (hz : 1 ≤ z k) : Odd (m k) := SelectorPolicy.m_odd k hz

theorem z_tendsto : Tendsto z atTop atTop := SelectorPolicy.z_tendsto

theorem eventually_z (n : ℕ) : ∀ᶠ k : ℕ in atTop, n ≤ z k :=
  z_tendsto.eventually_ge_atTop n

/-- `⌈log₂ 2m⌉ = z + 2`. -/
theorem clog_two_m (k : ℕ) : Nat.clog 2 (2 * m k) = z k + 2 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    unfold m; rw [pow_succ, pow_succ]; have := Nat.one_le_two_pow (n := z k); omega
  · have : z k + 1 < Nat.clog 2 (2 * m k) := by
      rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
      unfold m; rw [pow_succ]; omega
    omega

end Cube.Policy
