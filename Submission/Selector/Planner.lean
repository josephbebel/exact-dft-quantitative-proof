import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Field.Basic

/-! # The exact-mass planner and its capacity

The budget is `B = 2^β`, so `z = β ln 2`. Fix an odd block-count floor `D` and a rational
length shift `θ = θn/θd`, with `N' = ln 3 − θ ln 2`. Then:

* `n₀ + 1 = 2^j` is the largest power of two (`j ≤ β`) with `D (n₀+1) N' ≤ z`;
* `d` is the largest odd block count `≤ 3D` with `L = d n₀` satisfying `L N' ≤ z`;
* block `i = 1..d` has alphabet `q_i = 2^(bitsAt β (n₀ i))`, the largest power of two with
  `q_i (17/8)^(2 n₀ i) ≤ B²`;
* `logW = Σ_i n₀ log₂ q_i` is the base-two log of the label count `W`.

These maxima are computed by `Nat.findGreatest` and `Nat.log`, which return `0` when no
candidate passes. For `N' ≥ 1` and `D ≥ 3`, `structure_eventually` shows `n₀ ≥ 1` and
`D ≤ d ≤ 3D` for all large `β`.

`capacity_core` is the exact estimate
`(logW ln 2)/2 ≥ L z − (M/2)(1 + 1/d) L² − (L ln 2)/2` with `M = ln(17/8)`. The asymptotic
capacity theorem gives `(logW ln 2)/2 ≥ F z²` eventually for every
`F < 1/N' − M/(2N'²) − 3/D`.
-/

namespace Selector.Planner

open Finset Filter

/-- `⌊log₂ ⌊2^(2β) 8^(2S) / 17^(2S)⌋⌋`: the largest `r` with `2^r · 17^(2S) ≤ 2^(2β) · 8^(2S)`
when `17^(2S) ≤ 2^(2β) · 8^(2S)`, and `0` otherwise (then `r = 0` fails the inequality). -/
def bitsAt (β S : ℕ) : ℕ := Nat.log 2 (2 ^ (2 * β) * 8 ^ (2 * S) / 17 ^ (2 * S))

/-- Parameters: odd block-count floor `D` and length shift `θ = θn / θd`. -/
structure Params where
  D : ℕ
  θn : ℕ
  θd : ℕ
  hD : Odd D
  hθd : 0 < θd

variable (P : Params)

/-- Integer form of `len · N' ≤ β ln 2`: `3^(len θd) ≤ 2^(β θd + θn len)`. -/
def Fits (β len : ℕ) : Prop := 3 ^ (len * P.θd) ≤ 2 ^ (β * P.θd + P.θn * len)

instance (β len : ℕ) : Decidable (Fits P β len) := by unfold Fits; infer_instance

/-- `j β`: largest `j ≤ β` with `D 2^j N' ≤ z` (`Fits`), or `0` if there is none. -/
def j (β : ℕ) : ℕ := Nat.findGreatest (fun j => Fits P β (P.D * 2 ^ j)) β

/-- Block length `n₀ = 2^j − 1`. -/
def n0 (β : ℕ) : ℕ := 2 ^ j P β - 1

/-- Largest odd block count `d ≤ 3D` with `d n₀ N' ≤ z` (`Fits`), or `0` if there is none. -/
def d (β : ℕ) : ℕ :=
  Nat.findGreatest (fun d => Odd d ∧ Fits P β (d * n0 P β)) (3 * P.D)

/-- Total number of label positions. -/
def L (β : ℕ) : ℕ := d P β * n0 P β

/-- Alphabet bits of block `i` (0-based; block `i+1` in the module docstring). -/
def bits (β i : ℕ) : ℕ := bitsAt β (n0 P β * (i + 1))

/-- Base-two log of the label count `W = ∏ q_i^(n₀)`. -/
def logW (β : ℕ) : ℕ := ∑ i ∈ range (d P β), n0 P β * bits P β i

/-! ## The real form of the length test -/

/-- `N' = ln 3 − θ ln 2`. -/
noncomputable def N' : ℝ := Real.log 3 - (P.θn / P.θd : ℝ) * Real.log 2

lemma fits_iff (β len : ℕ) : Fits P β len ↔ (len : ℝ) * N' P ≤ β * Real.log 2 := by
  have hθd : (0 : ℝ) < P.θd := by exact_mod_cast P.hθd
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Fits N'
  rw [← Nat.pow_le_pow_iff_left (n := 1) (by norm_num), pow_one, pow_one]
  constructor
  · intro h
    have h' : ((3 : ℝ) ^ (len * P.θd)) ≤ (2 : ℝ) ^ (β * P.θd + P.θn * len) := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    have key : ((len : ℝ) * Real.log 3 - (len : ℝ) * (P.θn / P.θd) * Real.log 2) * P.θd ≤
        (β : ℝ) * Real.log 2 * P.θd := by
      field_simp; nlinarith
    nlinarith [le_of_mul_le_mul_right key hθd]
  · intro h
    have key : (len : ℝ) * P.θd * Real.log 3 ≤ ((β : ℝ) * P.θd + P.θn * len) * Real.log 2 := by
      have h2 : ((len : ℝ) * (Real.log 3 - (P.θn / P.θd) * Real.log 2)) * P.θd ≤
          (β * Real.log 2) * P.θd := mul_le_mul_of_nonneg_right h hθd.le
      have h3 : ((len : ℝ) * (Real.log 3 - (P.θn / P.θd) * Real.log 2)) * P.θd =
          (len : ℝ) * P.θd * Real.log 3 - P.θn * len * Real.log 2 := by field_simp
      nlinarith
    have : Real.log ((3 : ℝ) ^ (len * P.θd)) ≤ Real.log ((2 : ℝ) ^ (β * P.θd + P.θn * len)) := by
      rw [Real.log_pow, Real.log_pow]; push_cast; linarith
    have := (Real.log_le_log_iff (by positivity) (by positivity)).mp this
    exact_mod_cast this

/-! ## The exact capacity estimate -/

lemma bitsAt_lower (β S : ℕ) :
    ((2 : ℝ) * β - 1) * Real.log 2 - 2 * S * Real.log (17 / 8) < bitsAt β S * Real.log 2 := by
  set q := 2 ^ (2 * β) * 8 ^ (2 * S) / 17 ^ (2 * S)
  have h1 : q < 2 ^ (bitsAt β S + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have h2 : 2 ^ (2 * β) * 8 ^ (2 * S) < 17 ^ (2 * S) * (q + 1) :=
    Nat.lt_mul_div_succ _ (by positivity)
  have h3 : 2 ^ (2 * β) * 8 ^ (2 * S) < 17 ^ (2 * S) * 2 ^ (bitsAt β S + 1) :=
    h2.trans_le (Nat.mul_le_mul_left _ h1)
  have h4 : ((2 : ℝ) ^ (2 * β) * 8 ^ (2 * S)) < (17 : ℝ) ^ (2 * S) * 2 ^ (bitsAt β S + 1) := by
    exact_mod_cast h3
  have h5 := Real.log_lt_log (by positivity) h4
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h5
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_div (by norm_num) (by norm_num), h8]
  rw [h8] at h5
  push_cast at h5
  nlinarith

/-- **Exact capacity estimate.** With `z = β ln 2` and `M = ln(17/8)`,
`(logW · ln 2)/2 ≥ L z − (M/2)(1 + 1/d) L² − (L ln 2)/2`. -/
theorem capacity_core (β : ℕ) (hd : 0 < d P β) :
    (L P β : ℝ) * (β * Real.log 2) -
        Real.log (17 / 8) / 2 * (1 + 1 / (d P β : ℝ)) * (L P β : ℝ) ^ 2 -
        (L P β : ℝ) * Real.log 2 / 2 ≤
      (logW P β : ℝ) * Real.log 2 / 2 := by
  set n := n0 P β with hn
  set dd := d P β with hdd
  have hdpos : (0 : ℝ) < dd := by exact_mod_cast hd
  have hL : (L P β : ℝ) = dd * n := by simp [L, hn, hdd]
  have hsum : ∑ i ∈ range dd, ((i : ℝ) + 1) = dd * (dd + 1) / 2 := by
    induction dd with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hterm : ∀ i ∈ range dd,
      (n : ℝ) * (((2 : ℝ) * β - 1) * Real.log 2 - 2 * (n * ((i : ℝ) + 1)) * Real.log (17 / 8)) ≤
      (n : ℝ) * (bits P β i * Real.log 2) := by
    intro i _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have := bitsAt_lower β (n * (i + 1))
    push_cast at this
    exact this.le
  have hW : (logW P β : ℝ) * Real.log 2 = ∑ i ∈ range dd, (n : ℝ) * (bits P β i * Real.log 2) := by
    unfold logW; push_cast; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  have hlow := Finset.sum_le_sum hterm
  have hexp : ∑ i ∈ range dd,
      (n : ℝ) * (((2 : ℝ) * β - 1) * Real.log 2 - 2 * (n * ((i : ℝ) + 1)) * Real.log (17 / 8)) =
      (dd : ℝ) * n * (((2 : ℝ) * β - 1) * Real.log 2) -
        2 * (n : ℝ) ^ 2 * Real.log (17 / 8) * ∑ i ∈ range dd, ((i : ℝ) + 1) := by
    calc ∑ i ∈ range dd,
          (n : ℝ) * (((2 : ℝ) * β - 1) * Real.log 2 - 2 * (n * ((i : ℝ) + 1)) * Real.log (17 / 8))
        = ∑ i ∈ range dd, ((n : ℝ) * (((2 : ℝ) * β - 1) * Real.log 2) -
            2 * (n : ℝ) ^ 2 * Real.log (17 / 8) * ((i : ℝ) + 1)) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i ∈ range dd, (n : ℝ) * (((2 : ℝ) * β - 1) * Real.log 2) -
            ∑ i ∈ range dd, 2 * (n : ℝ) ^ 2 * Real.log (17 / 8) * ((i : ℝ) + 1) :=
          Finset.sum_sub_distrib _ _
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [hexp, hsum] at hlow
  rw [hL]
  have e1 : Real.log (17 / 8) / 2 * (1 + 1 / (dd : ℝ)) * ((dd : ℝ) * n) ^ 2 =
      Real.log (17 / 8) / 2 * ((n : ℝ) ^ 2 * (dd * (dd + 1))) := by field_simp
  rw [e1]
  have h2 : (logW P β : ℝ) * Real.log 2 / 2 =
      (∑ i ∈ range dd, (n : ℝ) * (bits P β i * Real.log 2)) / 2 := by rw [hW]
  rw [h2]
  have key : (dd : ℝ) * n * (((2 : ℝ) * β - 1) * Real.log 2) -
      2 * (n : ℝ) ^ 2 * Real.log (17 / 8) * ((dd : ℝ) * (dd + 1) / 2) =
      2 * ((dd : ℝ) * n * (β * Real.log 2) -
        Real.log (17 / 8) / 2 * ((n : ℝ) ^ 2 * (dd * (dd + 1))) - dd * n * Real.log 2 / 2) := by
    ring
  linarith

/-! ## The eventual block structure -/

section Structure

variable {P}

lemma fits_of_le {β len len' : ℕ} (_hN : 0 < N' P) (h : Fits P β len) (hl : len' ≤ len) :
    Fits P β len' := by
  rw [fits_iff] at h ⊢
  have : (len' : ℝ) ≤ len := by exact_mod_cast hl
  nlinarith

lemma fits_large (_hN : 0 < N' P) (len : ℕ) : ∀ᶠ β : ℕ in atTop, Fits P β len := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_ge ((len : ℝ) * N' P / Real.log 2)
  filter_upwards [eventually_ge_atTop K] with β hβ
  rw [fits_iff]
  have hβK : (K : ℝ) ≤ β := by exact_mod_cast hβ
  rw [div_le_iff₀ hl2] at hK
  nlinarith

/-- `2^j ≤ β` whenever `D 2^j` fits, given `ln 2 ≤ N'` and `1 ≤ D`. -/
lemma pow_le_of_fits {β i : ℕ} (hN : Real.log 2 ≤ N' P) (hD : 1 ≤ P.D)
    (h : Fits P β (P.D * 2 ^ i)) : 2 ^ i ≤ β := by
  rw [fits_iff] at h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD' : (1 : ℝ) ≤ P.D := by exact_mod_cast hD
  have h2 : ((2 : ℝ) ^ i) * Real.log 2 ≤ β * Real.log 2 := by
    push_cast at h
    have hp : (0 : ℝ) ≤ 2 ^ i := by positivity
    have e1 : (2 : ℝ) ^ i * Real.log 2 ≤ 2 ^ i * N' P := mul_le_mul_of_nonneg_left hN hp
    have e2 : (2 : ℝ) ^ i * N' P ≤ P.D * 2 ^ i * N' P := by
      have : 0 ≤ (2 : ℝ) ^ i * N' P := by
        have : 0 ≤ N' P := le_trans hl2.le hN
        positivity
      nlinarith
    linarith
  exact_mod_cast le_of_mul_le_mul_right h2 hl2

/-- Facts about `j`: `D 2^j` fits and `D 2^(j+1)` does not, once `D` fits. -/
lemma j_spec {β : ℕ} (hN : Real.log 2 ≤ N' P) (hD : 1 ≤ P.D) (h0 : Fits P β P.D) :
    Fits P β (P.D * 2 ^ j P β) ∧ ¬ Fits P β (P.D * 2 ^ (j P β + 1)) := by
  have hex : Fits P β (P.D * 2 ^ 0) := by simpa using h0
  have hspec : Fits P β (P.D * 2 ^ j P β) :=
    Nat.findGreatest_spec (P := fun j => Fits P β (P.D * 2 ^ j)) (Nat.zero_le β) hex
  refine ⟨hspec, fun hnext => ?_⟩
  have hle : j P β + 1 ≤ β :=
    (Nat.lt_two_pow_self (n := j P β + 1)).le.trans (pow_le_of_fits hN hD hnext)
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle hnext

/-- Eventual block structure: `D ≤ d ≤ 3D`, `L N' ≤ z` and `(1/N' − 2/D) z ≤ L`. -/
theorem structure_eventually (hN1 : 1 ≤ N' P) (hD3 : 3 ≤ P.D) :
    ∀ᶠ β : ℕ in atTop, 1 ≤ n0 P β ∧ P.D ≤ d P β ∧ d P β ≤ 3 * P.D ∧
      (L P β : ℝ) * N' P ≤ β * Real.log 2 ∧
      (1 / N' P - 2 / P.D) * (β * Real.log 2) ≤ L P β := by
  have hN : 0 < N' P := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2N : Real.log 2 ≤ N' P := by
    have : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
    linarith
  have hD1 : 1 ≤ P.D := by omega
  have hDr : (3 : ℝ) ≤ P.D := by exact_mod_cast hD3
  -- large budgets
  obtain ⟨K, hK⟩ := exists_nat_ge (18 * P.D * N' P / Real.log 2 + 1)
  filter_upwards [fits_large hN (P.D * 2), eventually_ge_atTop K] with β h2 hβK
  have hβr : (K : ℝ) ≤ β := by exact_mod_cast hβK
  have hz : 18 * P.D * N' P < β * Real.log 2 := by
    have := (div_lt_iff₀ hl2).mp (by linarith : 18 * P.D * N' P / Real.log 2 < (β : ℝ))
    linarith
  have hβ1 : 1 ≤ β := by
    have : (1 : ℝ) ≤ β := by
      have : 0 ≤ 18 * P.D * N' P / Real.log 2 := by positivity
      linarith
    exact_mod_cast this
  have h0 : Fits P β P.D := fits_of_le hN h2 (by omega)
  obtain ⟨hj, hj1⟩ := j_spec hl2N hD1 h0
  -- `j ≥ 1`, so `n₀ ≥ 1`
  have hj1' : 1 ≤ j P β :=
    Nat.le_findGreatest (P := fun j => Fits P β (P.D * 2 ^ j)) hβ1 (by simpa using h2)
  set n := n0 P β with hn
  have hn2 : n + 1 = 2 ^ j P β := by
    simp only [hn, n0]; exact Nat.sub_add_cancel Nat.one_le_two_pow
  have hn1 : 1 ≤ n := by
    have : 2 ≤ 2 ^ j P β := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j P β := Nat.pow_le_pow_right (by norm_num) hj1'
    omega
  -- (A) and (B) in real form
  rw [← hn2] at hj
  rw [pow_succ, ← hn2] at hj1
  have hjF : Fits P β (P.D * (n + 1)) := hj
  rw [fits_iff] at hj hj1
  push_cast at hj hj1
  -- the block count
  have hcand : Odd P.D ∧ Fits P β (P.D * n) :=
    ⟨P.hD, fits_of_le hN hjF (Nat.mul_le_mul_left _ (Nat.le_succ n))⟩
  have hdD : P.D ≤ d P β :=
    Nat.le_findGreatest (P := fun d => Odd d ∧ Fits P β (d * n)) (by omega) hcand
  have hd3 : d P β ≤ 3 * P.D := Nat.findGreatest_le _
  have hdspec : Odd (d P β) ∧ Fits P β (d P β * n) :=
    Nat.findGreatest_spec (P := fun d => Odd d ∧ Fits P β (d * n)) (by omega : P.D ≤ 3 * P.D)
      hcand
  have hLN : (L P β : ℝ) * N' P ≤ β * Real.log 2 := by
    have := (fits_iff P β _).mp hdspec.2
    simpa [L, hn] using this
  have hLeq : (L P β : ℝ) = d P β * n := by simp [L, hn]
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨hn1, hdD, hd3, hLN, ?_⟩
  by_cases hroom : d P β + 2 ≤ 3 * P.D
  · have hnot : ¬ (Odd (d P β + 2) ∧ Fits P β ((d P β + 2) * n)) :=
      Nat.findGreatest_is_greatest (P := fun d => Odd d ∧ Fits P β (d * n))
        (show d P β < d P β + 2 by omega) hroom
    have hnf : ¬ Fits P β ((d P β + 2) * n) := fun h =>
      hnot ⟨by obtain ⟨r, hr⟩ := hdspec.1; exact ⟨r + 1, by omega⟩, h⟩
    rw [fits_iff] at hnf
    push_cast at hnf
    -- `L N' > z − 2 n N' ≥ z − 2z/D`
    have h2n : 2 * ((n : ℝ) * N' P) ≤ 2 * (β * Real.log 2) / P.D := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hgt : (β : ℝ) * Real.log 2 - 2 * (β * Real.log 2) / P.D < L P β * N' P := by
      rw [hLeq]; nlinarith
    have hzpos : 0 < (β : ℝ) * Real.log 2 := by positivity
    -- divide by `N' ≥ 1`
    have hdiv : ((β : ℝ) * Real.log 2 - 2 * (β * Real.log 2) / P.D) / N' P < L P β := by
      rw [div_lt_iff₀ hN]; linarith
    have hcmp : (1 / N' P - 2 / P.D) * (β * Real.log 2) ≤
        ((β : ℝ) * Real.log 2 - 2 * (β * Real.log 2) / P.D) / N' P := by
      have hD0 : (0 : ℝ) < P.D := by linarith
      rw [le_div_iff₀ hN]
      have e : (1 / N' P - 2 / P.D) * (β * Real.log 2) * N' P =
          β * Real.log 2 - 2 * (β * Real.log 2) / P.D * N' P := by field_simp
      rw [e]
      have : 2 * (β * Real.log 2) / P.D ≤ 2 * (β * Real.log 2) / P.D * N' P := by
        have : 0 ≤ 2 * (β * Real.log 2) / P.D := by positivity
        nlinarith
      linarith
    linarith
  · exfalso
    -- `d ≥ 3D − 2`, so `2D · L N' ≥ (3D − 2)(z − 2 D N')`, impossible for `z > 14 D N'`
    have h3 : (3 * P.D - 2 : ℝ) ≤ d P β := by
      have : 3 * P.D ≤ d P β + 2 := by omega
      have : (3 * P.D : ℝ) ≤ d P β + 2 := by exact_mod_cast this
      linarith
    have hB : β * Real.log 2 < 2 * P.D * (n + 1) * N' P := by
      have := not_le.mp hj1; nlinarith
    have hnN : 0 ≤ (n : ℝ) * N' P := by positivity
    have hLlow : (3 * P.D - 2 : ℝ) * (n * N' P) ≤ L P β * N' P := by
      rw [hLeq]; nlinarith
    have hstep : (3 * P.D - 2 : ℝ) * (β * Real.log 2 - 2 * P.D * N' P) ≤
        (3 * P.D - 2 : ℝ) * (2 * P.D * (n * N' P)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    have hfin : (3 * P.D - 2 : ℝ) * (β * Real.log 2 - 2 * P.D * N' P) ≤
        2 * P.D * (β * Real.log 2) := by
      have : (3 * P.D - 2 : ℝ) * (2 * P.D * (n * N' P)) ≤ 2 * P.D * (L P β * N' P) := by
        nlinarith
      have h' : 2 * P.D * (L P β * N' P) ≤ 2 * P.D * (β * Real.log 2) :=
        mul_le_mul_of_nonneg_left hLN (by positivity)
      linarith
    nlinarith

end Structure

/-! ## The capacity theorem -/

/-- **Planner capacity.** If `N' ≥ 1`, `3 ≤ D`, `2N' ≤ D` and `M(1 + 1/D) ≤ N'` with
`M = ln(17/8)`, then for every `F < 1/N' − M/(2N'²) − 3/D`, eventually
`F z² ≤ (log₂ W · ln 2)/2 = ln √W` with `z = β ln 2`. -/
theorem capacity_eventually (hN1 : 1 ≤ N' P) (hD3 : 3 ≤ P.D) (hDN : 2 * N' P ≤ P.D)
    (hMN : Real.log (17 / 8) * (1 + 1 / (P.D : ℝ)) ≤ N' P) {F : ℝ}
    (hF : F < 1 / N' P - Real.log (17 / 8) / (2 * N' P ^ 2) - 3 / P.D) :
    ∀ᶠ β : ℕ in atTop, F * (β * Real.log 2) ^ 2 ≤ (logW P β : ℝ) * Real.log 2 / 2 := by
  have hN : 0 < N' P := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < Real.log (17 / 8) := Real.log_pos (by norm_num)
  have hDr : (3 : ℝ) ≤ P.D := by exact_mod_cast hD3
  set Flim : ℝ := 1 / N' P - Real.log (17 / 8) / (2 * N' P ^ 2) - 3 / P.D with hFlim
  have hgap : 0 < Flim - F := by linarith
  obtain ⟨K, hK⟩ := exists_nat_ge (Real.log 2 / (2 * (Flim - F) * Real.log 2) + 1)
  filter_upwards [structure_eventually hN1 hD3, eventually_ge_atTop K] with β hs hβK
  obtain ⟨_, hdD, _, hLN, hLlow⟩ := hs
  have hdpos : 0 < d P β := by omega
  have hcore := capacity_core P β hdpos
  set z : ℝ := β * Real.log 2 with hz
  set Lr : ℝ := (L P β : ℝ) with hLr
  set dr : ℝ := (d P β : ℝ) with hdr
  have hβr : (K : ℝ) ≤ β := by exact_mod_cast hβK
  have hzpos : 0 < z := by
    have : 0 ≤ Real.log 2 / (2 * (Flim - F) * Real.log 2) := by positivity
    have : (1 : ℝ) ≤ β := by linarith
    rw [hz]; nlinarith
  -- `z (Flim − F) ≥ ln 2 / 2`
  have hzlarge : Real.log 2 / 2 ≤ z * (Flim - F) := by
    have h1 : Real.log 2 / (2 * (Flim - F) * Real.log 2) ≤ β := by linarith
    have e : Real.log 2 / (2 * (Flim - F) * Real.log 2) = 1 / (2 * (Flim - F)) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at h1
    rw [hz]; nlinarith
  set c : ℝ := Real.log (17 / 8) / 2 * (1 + 1 / (P.D : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  -- `(1 + 1/d) ≤ (1 + 1/D)`
  have hdDr : (P.D : ℝ) ≤ dr := by rw [hdr]; exact_mod_cast hdD
  have hinv : 1 / dr ≤ 1 / (P.D : ℝ) := one_div_le_one_div_of_le (by linarith) hdDr
  have hL0 : 0 ≤ Lr := Nat.cast_nonneg _
  have hstep1 : Lr * z - c * Lr ^ 2 - Lr * Real.log 2 / 2 ≤
      Lr * z - Real.log (17 / 8) / 2 * (1 + 1 / dr) * Lr ^ 2 - Lr * Real.log 2 / 2 := by
    have : Real.log (17 / 8) / 2 * (1 + 1 / dr) * Lr ^ 2 ≤ c * Lr ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [hc]; apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    linarith
  -- monotonicity of `g(ℓ) = ℓ z − c ℓ²` between `a = A z` and `L`
  set A : ℝ := 1 / N' P - 2 / P.D with hA
  have hA0 : 0 ≤ A := by
    rw [hA, sub_nonneg, div_le_div_iff₀ (by linarith) hN]; linarith
  have hA1 : A ≤ 1 / N' P := by
    rw [hA]
    have : 0 ≤ 2 / (P.D : ℝ) := by positivity
    linarith
  have hLup : Lr ≤ z / N' P := by rw [le_div_iff₀ hN]; exact hLN
  have hc2 : c * (2 / N' P) ≤ 1 := by
    rw [hc]
    have : Real.log (17 / 8) * (1 + 1 / (P.D : ℝ)) / N' P ≤ 1 := by
      rw [div_le_one hN]; exact hMN
    calc Real.log (17 / 8) / 2 * (1 + 1 / (P.D : ℝ)) * (2 / N' P)
        = Real.log (17 / 8) * (1 + 1 / (P.D : ℝ)) / N' P := by ring
      _ ≤ 1 := this
  have hmono : A * z * z - c * (A * z) ^ 2 ≤ Lr * z - c * Lr ^ 2 := by
    have hsum : c * (Lr + A * z) ≤ z := by
      have h1 : Lr + A * z ≤ 2 * (z / N' P) := by
        have : A * z ≤ z / N' P := by
          rw [div_eq_mul_one_div, mul_comm z]; exact mul_le_mul_of_nonneg_right hA1 hzpos.le
        linarith
      calc c * (Lr + A * z) ≤ c * (2 * (z / N' P)) := mul_le_mul_of_nonneg_left h1 hc0
        _ = c * (2 / N' P) * z := by ring
        _ ≤ 1 * z := mul_le_mul_of_nonneg_right hc2 hzpos.le
        _ = z := one_mul z
    have hdiff : Lr * z - c * Lr ^ 2 - (A * z * z - c * (A * z) ^ 2) =
        (Lr - A * z) * (z - c * (Lr + A * z)) := by ring
    have : 0 ≤ (Lr - A * z) * (z - c * (Lr + A * z)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  -- `A − c A² ≥ Flim`
  have hcA : c * A ^ 2 ≤ Real.log (17 / 8) / (2 * N' P ^ 2) + 1 / P.D := by
    have hA2 : A ^ 2 ≤ (1 / N' P) ^ 2 := pow_le_pow_left₀ hA0 hA1 2
    have hMle : Real.log (17 / 8) ≤ N' P := by
      have h1 : (1 : ℝ) ≤ 1 + 1 / (P.D : ℝ) := by
        have : 0 ≤ 1 / (P.D : ℝ) := by positivity
        linarith
      have : Real.log (17 / 8) ≤ Real.log (17 / 8) * (1 + 1 / (P.D : ℝ)) :=
        le_mul_of_one_le_right hM.le h1
      linarith
    have hhalf : Real.log (17 / 8) / (2 * N' P ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : N' P ≤ N' P ^ 2 := le_self_pow₀ hN1 (by norm_num)
      linarith
    calc c * A ^ 2 ≤ c * (1 / N' P) ^ 2 := mul_le_mul_of_nonneg_left hA2 hc0
      _ = Real.log (17 / 8) / (2 * N' P ^ 2) * (1 + 1 / (P.D : ℝ)) := by
          rw [hc]; field_simp
      _ = Real.log (17 / 8) / (2 * N' P ^ 2) +
            Real.log (17 / 8) / (2 * N' P ^ 2) * (1 / (P.D : ℝ)) := by ring
      _ ≤ Real.log (17 / 8) / (2 * N' P ^ 2) + 1 * (1 / (P.D : ℝ)) := by
          gcongr
      _ = _ := by ring
  have hAc : Flim ≤ A - c * A ^ 2 := by
    rw [hFlim, hA]
    have : 3 / (P.D : ℝ) = 2 / P.D + 1 / P.D := by ring
    rw [hA] at hcA
    linarith
  -- the linear term
  have hlin : Lr * Real.log 2 / 2 ≤ z * Real.log 2 / 2 := by
    have : Lr ≤ z := by
      have : z / N' P ≤ z := div_le_self hzpos.le hN1
      linarith
    have := mul_le_mul_of_nonneg_right this hl2.le
    linarith
  have hga : A * z * z - c * (A * z) ^ 2 = (A - c * A ^ 2) * z ^ 2 := by ring
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hFz : F * z ^ 2 ≤ Flim * z ^ 2 - z * Real.log 2 / 2 := by
    have e : Flim * z ^ 2 - F * z ^ 2 = z * (z * (Flim - F)) := by ring
    have : z * (Real.log 2 / 2) ≤ z * (z * (Flim - F)) :=
      mul_le_mul_of_nonneg_left hzlarge hzpos.le
    linarith
  have hAz : Flim * z ^ 2 ≤ (A - c * A ^ 2) * z ^ 2 := mul_le_mul_of_nonneg_right hAc hz2
  calc F * z ^ 2 ≤ Flim * z ^ 2 - z * Real.log 2 / 2 := hFz
    _ ≤ (A - c * A ^ 2) * z ^ 2 - Lr * Real.log 2 / 2 := by linarith
    _ ≤ Lr * z - c * Lr ^ 2 - Lr * Real.log 2 / 2 := by linarith
    _ ≤ _ := hstep1
    _ ≤ _ := hcore

/-! ## The band and the budget test -/

/-- Capacity with the interpolation band: for `F < 1/N' − M/(2N'²) − 3/D − 4δ` (`δ ≥ 0`),
eventually `F z² + 4δ L z ≤ ln √W`. -/
theorem capacity_band (hN1 : 1 ≤ N' P) (hD3 : 3 ≤ P.D) (hDN : 2 * N' P ≤ P.D)
    (hMN : Real.log (17 / 8) * (1 + 1 / (P.D : ℝ)) ≤ N' P) {F δ : ℝ} (hδ : 0 ≤ δ)
    (hF : F < 1 / N' P - Real.log (17 / 8) / (2 * N' P ^ 2) - 3 / P.D - 4 * δ) :
    ∀ᶠ β : ℕ in atTop, F * (β * Real.log 2) ^ 2 + 4 * δ * (L P β) * (β * Real.log 2) ≤
      (logW P β : ℝ) * Real.log 2 / 2 := by
  filter_upwards [capacity_eventually P hN1 hD3 hDN hMN (F := F + 4 * δ) (by linarith),
    structure_eventually hN1 hD3] with β h hs
  obtain ⟨_, _, _, hLN, _⟩ := hs
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set z : ℝ := β * Real.log 2
  have hz : 0 ≤ z := by positivity
  have hLz : (L P β : ℝ) ≤ z := by
    have h0 : (0 : ℝ) ≤ L P β := Nat.cast_nonneg _
    nlinarith
  have : 4 * δ * (L P β) * z ≤ 4 * δ * z ^ 2 := by
    have := mul_le_mul_of_nonneg_left hLz (by positivity : (0 : ℝ) ≤ 4 * δ * z)
    nlinarith
  nlinarith

/-- The budget test `W ≥ 4^L · m · B^(8δL)` with `δ = δn/δd`, in integer form:
`δd · log₂ W ≥ δd (2L + ⌈log₂ m⌉) + 8 δn β L`. -/
def BudgetOK (δn δd m β : ℕ) : Prop :=
  δd * (2 * L P β + Nat.clog 2 m) + 8 * δn * β * L P β ≤ δd * logW P β

instance (δn δd m β : ℕ) : Decidable (BudgetOK P δn δd m β) := by
  unfold BudgetOK; infer_instance

lemma clog_mul_log2_le (m : ℕ) (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) * Real.log 2 ≤ Real.log m + Real.log 2 := by
  rcases Nat.eq_or_lt_of_le hm with h | h
  · subst h; simp; exact (Real.log_pos (by norm_num)).le
  have hc : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) h
  have hlt : 2 ^ (Nat.clog 2 m - 1) < m := Nat.pow_pred_clog_lt_self (by norm_num) h
  have hr : (2 : ℝ) ^ (Nat.clog 2 m - 1) < m := by exact_mod_cast hlt
  have := Real.log_lt_log (by positivity) hr
  rw [Real.log_pow] at this
  have e : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
    rw [Nat.cast_sub hc]; simp
  rw [e] at this
  linarith

/-- **Budget theorem.** Under the capacity hypotheses, for `F < 1/N' − M/(2N'²) − 3/D − 4δ`
there is `β₀` such that the budget test holds at every `β ≥ β₀` with
`F (β ln 2)² ≥ (ln m)/2 + 2 β ln 2 + 1`. In particular the least passing budget satisfies
`β ln 2 ≤ max(β₀ ln 2, √(ln m/(2F)) + O(1))`. -/
theorem budget_ok (hN1 : 1 ≤ N' P) (hD3 : 3 ≤ P.D) (hDN : 2 * N' P ≤ P.D)
    (hMN : Real.log (17 / 8) * (1 + 1 / (P.D : ℝ)) ≤ N' P) (δn δd : ℕ) (hδd : 0 < δd)
    {F : ℝ}
    (hF : F < 1 / N' P - Real.log (17 / 8) / (2 * N' P ^ 2) - 3 / P.D - 4 * (δn / δd : ℝ)) :
    ∃ β₀ : ℕ, ∀ β : ℕ, β₀ ≤ β → ∀ m : ℕ, 1 ≤ m →
      Real.log m / 2 + 2 * (β * Real.log 2) + 1 ≤ F * (β * Real.log 2) ^ 2 →
      BudgetOK P δn δd m β := by
  have hδ : (0 : ℝ) ≤ δn / δd := by positivity
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp (capacity_band P hN1 hD3 hDN hMN hδ hF)
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp (structure_eventually (P := P) hN1 hD3)
  refine ⟨max β₀ β₁, fun β hβ m hm hmF => ?_⟩
  have hcap := hβ₀ β (le_of_max_le_left hβ)
  obtain ⟨_, _, _, hLN, _⟩ := hβ₁ β (le_of_max_le_right hβ)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : 0 < N' P := by linarith
  set z : ℝ := β * Real.log 2 with hz
  have hz0 : 0 ≤ z := by positivity
  have hLz : (L P β : ℝ) ≤ z := by
    have h0 : (0 : ℝ) ≤ L P β := Nat.cast_nonneg _
    nlinarith
  have hclog := clog_mul_log2_le m hm
  have hδd' : (0 : ℝ) < δd := by exact_mod_cast hδd
  -- real form: `(2L + clog m) ln 2 + 8 δ β L ln 2 ≤ logW ln 2`
  have hreal : ((2 * L P β + Nat.clog 2 m : ℕ) : ℝ) * Real.log 2 +
      8 * (δn / δd : ℝ) * (L P β) * z ≤ (logW P β : ℝ) * Real.log 2 := by
    push_cast
    have hl21 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
    have hLl : (L P β : ℝ) * Real.log 2 ≤ z := by
      have := mul_le_mul_of_nonneg_right hLz hl2.le
      have : z * Real.log 2 ≤ z := by nlinarith
      linarith
    linarith
  -- clear `ln 2` and `δd`
  have hreal2 : (δd : ℝ) * ((2 * L P β + Nat.clog 2 m : ℕ) : ℝ) + 8 * δn * β * L P β ≤
      δd * (logW P β : ℝ) := by
    have e : 8 * (δn / δd : ℝ) * (L P β) * z =
        (8 * δn * β * L P β / δd) * Real.log 2 := by rw [hz]; field_simp
    rw [e, ← add_mul] at hreal
    have h1 := le_of_mul_le_mul_right hreal hl2
    have h2 := mul_le_mul_of_nonneg_left h1 hδd'.le
    have e2 : (δd : ℝ) * (((2 * L P β + Nat.clog 2 m : ℕ) : ℝ) + 8 * δn * β * L P β / δd) =
        δd * ((2 * L P β + Nat.clog 2 m : ℕ) : ℝ) + 8 * δn * β * L P β := by field_simp
    linarith
  unfold BudgetOK
  exact_mod_cast hreal2

end Selector.Planner
