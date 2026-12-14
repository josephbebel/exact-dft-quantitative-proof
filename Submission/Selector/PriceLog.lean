import Mathlib
import Submission.Selector.PriceTilt

/-!
# Rational log enclosures and the knot tariff (E5/E7)

The finite certificate bounds `e_k + (1 - 2k/n) p/γ` from below at every price knot
`p = κ/144` by the *tariff* of `check_entropy.py` (`research/integer_path_review`):
\[ u - b\,A(r_-) - (1-b)\,A(r_+),\qquad u = p/γ,\ b = 1/2 + 0.128p + 0.043p^3, \]
with rational tilts `r_±` satisfying `ln r_- ≥ -2u/b`, `ln r_+ ≥ 2u/(1-b)` and rational upper
bounds for `A(r) = ln((1+2r)/3)` (entropy.md, "Reading the finite certificate").

This file is an exact Lean replica of the Python routines `log_bounds`, `log_moment_hi` and
`tariff` (same reductions, same 20-term atanh series, same tail `2u^41/(41(1-u^2))`, same
rounding to `10^-18` and same repeated squaring with `10^-22` rounding), so that the computed
tariffs coincide with the Python ones. Soundness:

* `log_le_series_add_tail`: the sharp tail
  `ln((1+x)/(1-x)) ≤ 2∑_{i<n} x^{2i+1}/(2i+1) + 2x^{2n+1}/((2n+1)(1-x^2))` from the power
  series (`Real.hasSum_log_sub_log_of_abs_lt_one`); the lower bound is Mathlib's
  `Real.sum_range_le_log_div`.
* `logBounds_sound`, `lmh_sound`, `tariff_sound`: `tariff p γ = some t` implies
  `t ≤ e_k + (1 - 2k/n) p/γ` for all `n ≥ 1`, `k ≤ n` (via `orderEntropy_tilt_pair`).
-/

namespace Selector

open Finset Real

/-! ### The sharp atanh tail -/

theorem log_le_series_add_tail {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    Real.log ((1 + x) / (1 - x)) ≤
      2 * ∑ i ∈ range n, x ^ (2 * i + 1) / (2 * i + 1) +
        2 * x ^ (2 * n + 1) / ((2 * n + 1) * (1 - x ^ 2)) := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have hS := Real.hasSum_log_sub_log_of_abs_lt_one hx
  set f : ℕ → ℝ := fun k => 2 * (1 / (2 * k + 1)) * x ^ (2 * k + 1) with hf
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hx20 : 0 ≤ x ^ 2 := sq_nonneg x
  -- split off the first `n` terms
  have hsplit := (hasSum_nat_add_iff' n).mpr hS
  -- compare the tail with a geometric series
  set g : ℕ → ℝ := fun k => 2 / (2 * n + 1) * x ^ (2 * n + 1) * (x ^ 2) ^ k with hg
  have hgsum : HasSum g (2 / (2 * n + 1) * x ^ (2 * n + 1) * (1 - x ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one hx20 hx2).mul_left _
  have hle : ∀ k, f (k + n) ≤ g k := by
    intro k
    simp only [hf, hg]
    have e : x ^ (2 * ((k + n : ℕ) : ℝ) + 1) = x ^ (2 * n + 1) * (x ^ 2) ^ k := by
      rw [← pow_mul]
      have : (2 * ((k + n : ℕ) : ℝ) + 1) = ((2 * n + 1 + 2 * k : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast, pow_add]
    have e2 : x ^ (2 * (k + n) + 1) = x ^ (2 * n + 1) * (x ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e2]
    have hp : 0 ≤ x ^ (2 * n + 1) * (x ^ 2) ^ k := by positivity
    have hd : (2 : ℝ) * n + 1 ≤ 2 * ((k + n : ℕ) : ℝ) + 1 := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have : 1 / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * n + 1) :=
      one_div_le_one_div_of_le (by positivity) hd
    calc 2 * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * (x ^ (2 * n + 1) * (x ^ 2) ^ k)
        ≤ 2 * (1 / (2 * n + 1)) * (x ^ (2 * n + 1) * (x ^ 2) ^ k) := by gcongr
      _ = 2 / (2 * n + 1) * x ^ (2 * n + 1) * (x ^ 2) ^ k := by ring
  have htail := hasSum_le hle hsplit hgsum
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  have hfin : ∑ i ∈ range n, f i = 2 * ∑ i ∈ range n, x ^ (2 * i + 1) / (2 * i + 1) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; simp only [hf]; ring
  rw [← hfin]
  have : 2 / (2 * n + 1) * x ^ (2 * n + 1) * (1 - x ^ 2)⁻¹ =
      2 * x ^ (2 * n + 1) / ((2 * n + 1) * (1 - x ^ 2)) := by
    field_simp
  linarith

/-! ### The Python replica -/

/-- `2 ∑_{j<20} u^{2j+1}/(2j+1)`. -/
def atanhSum (u : ℚ) : ℚ :=
  2 * ((List.range 20).foldl (fun (acc : ℚ) (j : ℕ) => acc + u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ)) 0)

/-- `log_bounds` on `[1, 2]` (no reduction), rounded to `10^-18`. -/
def logCore (x : ℚ) : ℚ × ℚ :=
  let u := (x - 1) / (x + 1)
  let lo := atanhSum u
  let hi := lo + 2 * u ^ 41 / (41 * (1 - u ^ 2))
  (((lo * 10 ^ 18).floor : ℚ) / 10 ^ 18, ((hi * 10 ^ 18).floor + 1 : ℚ) / 10 ^ 18)

/-- `log_bounds`: invert below `1`, halve above `2`. -/
def logBounds : ℕ → ℚ → Option (ℚ × ℚ)
  | 0, _ => none
  | fuel + 1, x =>
    if x ≤ 0 then none
    else if x < 1 then (logBounds fuel (1 / x)).map fun p => (-p.2, -p.1)
    else if 2 < x then
      (logBounds fuel (x / 2)).map fun p => (p.1 + (logCore 2).1, p.2 + (logCore 2).2)
    else some (logCore x)

/-- One rounded squaring of `log_moment_hi`. -/
def sqUp (r : ℚ) : ℚ := ((r * r * 10 ^ 22).floor + 1 : ℚ) / 10 ^ 22

def iterSq : ℕ → ℚ → ℚ
  | 0, r => r
  | n + 1, r => iterSq n (sqUp r)

/-- The rational tilt for target `t`: `r ≈ exp t` by `32` squarings. -/
def tilt (t : ℚ) : ℚ := iterSq 32 (1 / (1 - t / 2 ^ 32))

/-- `log_moment_hi`: an upper bound for `ln((1+2r)/3)` at a tilt `r` with `ln r ≥ t`. -/
def lmh (t : ℚ) : Option ℚ :=
  let r := tilt t
  match logBounds 64 r, logBounds 64 ((1 + 2 * r) / 3) with
  | some p, some p' => if t ≤ p.1 then some p'.2 else none
  | _, _ => none

/-- The tilt weight `b = 1/2 + 0.128 p + 0.043 p^3`. -/
def tiltWeight (p : ℚ) : ℚ := 1 / 2 + 128 / 1000 * p + 43 / 1000 * p ^ 3

/-- The knot tariff of `check_entropy.py`. -/
def tariff (p γ : ℚ) : Option ℚ :=
  let u := p / γ
  let b := tiltWeight p
  if 0 < b ∧ b < 1 then
    match lmh (-2 * u / b), lmh (2 * u / (1 - b)) with
    | some A, some B => some (u - b * A - (1 - b) * B)
    | _, _ => none
  else none

/-! ### Soundness -/

theorem atanhSum_eq (u : ℚ) :
    (atanhSum u : ℝ) = 2 * ∑ i ∈ range 20, (u : ℝ) ^ (2 * i + 1) / (2 * i + 1) := by
  have key : ∀ (m : ℕ) (c : ℚ), (List.range m).foldl
      (fun (acc : ℚ) (j : ℕ) => acc + u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ)) c =
      c + ∑ i ∈ range m, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ) := by
    intro m
    induction m with
    | zero => intro c; simp
    | succ m ih =>
      intro c
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ,
        ih]
      ring
  unfold atanhSum
  rw [key]
  push_cast
  simp

theorem logCore_sound {x : ℚ} (hx : 1 ≤ x) :
    ((logCore x).1 : ℝ) ≤ Real.log x ∧ Real.log x ≤ (logCore x).2 := by
  set u : ℚ := (x - 1) / (x + 1) with hu
  have hx1 : (0 : ℚ) < x + 1 := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hx1.le
  have hu1 : u < 1 := by rw [hu, div_lt_one hx1]; linarith
  have hu0r : (0 : ℝ) ≤ u := by exact_mod_cast hu0
  have hu1r : (u : ℝ) < 1 := by exact_mod_cast hu1
  have hxu : ((1 + (u : ℝ)) / (1 - u)) = x := by
    have : (1 + u) / (1 - u) = x := by
      rw [hu]; field_simp; ring
    exact_mod_cast this
  have hlo := Real.sum_range_le_log_div hu0r hu1r 20
  have hhi := log_le_series_add_tail hu0r hu1r 20
  rw [hxu] at hlo hhi
  have hS := atanhSum_eq u
  constructor
  · -- `floor(lo·10^18)/10^18 ≤ lo ≤ log x`
    have h1 : (((atanhSum u * 10 ^ 18).floor : ℚ) / 10 ^ 18) ≤ atanhSum u := by
      rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
    have h1r : ((((atanhSum u * 10 ^ 18).floor : ℚ) / 10 ^ 18 : ℚ) : ℝ) ≤ (atanhSum u : ℝ) := by
      exact_mod_cast h1
    simp only [logCore]
    rw [← hu]
    refine h1r.trans ?_
    rw [hS]; linarith
  · set hi : ℚ := atanhSum u + 2 * u ^ 41 / (41 * (1 - u ^ 2)) with hhid
    have h1 : hi ≤ (((hi * 10 ^ 18).floor + 1 : ℚ) / 10 ^ 18) := by
      rw [le_div_iff₀ (by positivity)]; exact (Int.lt_floor_add_one _).le
    have h1r : (hi : ℝ) ≤ (((((hi * 10 ^ 18).floor + 1 : ℚ) / 10 ^ 18) : ℚ) : ℝ) := by
      exact_mod_cast h1
    simp only [logCore]
    rw [← hu, ← hhid]
    refine le_trans ?_ h1r
    rw [hhid]; push_cast; rw [hS]
    have e : (2 : ℝ) * (u : ℝ) ^ (2 * 20 + 1) / ((2 * (20 : ℕ) + 1) * (1 - (u : ℝ) ^ 2)) =
        2 * (u : ℝ) ^ 41 / (41 * (1 - (u : ℝ) ^ 2)) := by norm_num
    linarith

theorem logBounds_sound : ∀ (fuel : ℕ) (x : ℚ) (p : ℚ × ℚ), logBounds fuel x = some p →
    0 < x ∧ (p.1 : ℝ) ≤ Real.log x ∧ Real.log x ≤ p.2
  | 0, x, p, h => by simp [logBounds] at h
  | fuel + 1, x, p, h => by
    unfold logBounds at h
    by_cases h0 : x ≤ 0
    · simp [h0] at h
    rw [ite_eq_right h0] at h
    push Not at h0
    by_cases h1 : x < 1
    · rw [ite_eq_left h1] at h
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, hl, hu⟩ := logBounds_sound fuel (1 / x) p' hp'
      have e : Real.log ((1 / x : ℚ) : ℝ) = -Real.log x := by
        push_cast; rw [one_div, Real.log_inv]
      rw [e] at hl hu
      refine ⟨h0, ?_, ?_⟩ <;> push_cast <;> linarith
    rw [ite_eq_right h1] at h
    by_cases h2 : 2 < x
    · rw [ite_eq_left h2] at h
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, hl, hu⟩ := logBounds_sound fuel (x / 2) p' hp'
      obtain ⟨c1, c2⟩ := logCore_sound (x := 2) (by norm_num)
      have e : Real.log ((x / 2 : ℚ) : ℝ) = Real.log x - Real.log ((2 : ℚ) : ℝ) := by
        push_cast; rw [Real.log_div (by positivity) (by norm_num)]
      rw [e] at hl hu
      refine ⟨h0, ?_, ?_⟩ <;> push_cast <;> linarith
    · rw [ite_eq_right h2] at h
      cases h
      exact ⟨h0, logCore_sound (by linarith)⟩

theorem lmh_sound {t A : ℚ} (h : lmh t = some A) :
    ∃ r : ℝ, 0 < r ∧ (t : ℝ) ≤ Real.log r ∧ Real.log ((1 + 2 * r) / 3) ≤ A := by
  unfold lmh at h
  simp only at h
  rcases h1 : logBounds 64 (tilt t) with _ | p
  · rw [h1] at h; simp at h
  rcases h2 : logBounds 64 ((1 + 2 * tilt t) / 3) with _ | p'
  · rw [h1, h2] at h; simp at h
  rw [h1, h2] at h
  simp only at h
  by_cases ht : t ≤ p.1
  · rw [ite_eq_left ht] at h
    cases h
    obtain ⟨hr0, hl, -⟩ := logBounds_sound 64 _ p h1
    obtain ⟨-, -, hu⟩ := logBounds_sound 64 _ p' h2
    refine ⟨(tilt t : ℝ), by exact_mod_cast hr0, ?_, ?_⟩
    · have : (t : ℝ) ≤ p.1 := by exact_mod_cast ht
      linarith
    · push_cast at hu; exact hu
  · rw [ite_eq_right ht] at h; simp at h

/-- **Tariff soundness**: a computed tariff bounds `e_k + (1 - 2k/n) p/γ` from below. -/
theorem tariff_sound {p γ t : ℚ} (h : tariff p γ = some t) {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hk : k ≤ n) : (t : ℝ) ≤ orderEntropy n k + (1 - 2 * (k : ℝ) / n) * ((p : ℝ) / γ) := by
  unfold tariff at h
  simp only at h
  by_cases hb : 0 < tiltWeight p ∧ tiltWeight p < 1
  · rw [ite_eq_left hb] at h
    rcases h1 : lmh (-2 * (p / γ) / tiltWeight p) with _ | A
    · rw [h1] at h; simp at h
    rcases h2 : lmh (2 * (p / γ) / (1 - tiltWeight p)) with _ | B
    · rw [h1, h2] at h; simp at h
    rw [h1, h2] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨rm, hrm, hlm, hAm⟩ := lmh_sound h1
    obtain ⟨rp, hrp, hlp, hAp⟩ := lmh_sound h2
    set b : ℚ := tiltWeight p
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.1
    have hb1 : (b : ℝ) < 1 := by exact_mod_cast hb.2
    have key := orderEntropy_tilt_pair hn hk (u := (p : ℝ) / γ) hb0 hb1 hrm hrp
      (by push_cast at hlm; exact hlm) (by push_cast at hlp; exact hlp)
    have m1 := mul_le_mul_of_nonneg_left hAm hb0.le
    have m2 := mul_le_mul_of_nonneg_left hAp (show (0 : ℝ) ≤ 1 - b by linarith)
    push_cast
    linarith
  · rw [ite_eq_right hb] at h; simp at h

end Selector
