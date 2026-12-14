import Submission.Selector.PriceAssembly

/-!
# The binomial tilt bound for `e_k`

entropy.md, "Reading the finite certificate" ("the entire mass estimate at a knot"): for any
rational `r > 0` and any count `h` in the first `k + 1` positions of the decreasing-mass order,
\[ π_k r^h ≤ π(h) r^h ≤ ((1+2r)/3)^n,\qquad e_k ≥ (h/n)\ln r - A(r),\quad A(r) = \ln((1+2r)/3). \]
Applied at the two ends `l, l + k` of the prefix interval with `r_-`, `r_+` and weights
`b, 1 - b`, and `ln r_- ≥ -2u/b`, `ln r_+ ≥ 2u/(1-b)`, it gives
\[ e_k + (1 - 2k/n) u ≥ u - b A(r_-) - (1-b) A(r_+). \]
This is the only place where the row certificate touches `orderEntropy` (item E5 of
`notes/selector-price-plan.md`); the rational log enclosures for given `r_±` remain to be
checked per row.
-/

namespace Selector

open Finset

variable {n : ℕ}

theorem mass_mul_pow_le (h : ℕ) {r : ℝ} (hr : 0 < r) :
    (mass n h : ℝ) * r ^ h ≤ (1 + 2 * r) ^ n := by
  by_cases hh : h ≤ n
  · have e := add_pow (2 * r) 1 n
    simp only [one_pow, mul_one] at e
    rw [add_comm (1 : ℝ), e]
    have := Finset.single_le_sum (f := fun m => (2 * r) ^ m * (n.choose m : ℝ))
      (fun m _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))
    refine le_of_eq_of_le ?_ this
    simp only [mass, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    ring
  · push Not at hh
    simp only [mass, Nat.choose_eq_zero_of_lt hh, mul_zero, Nat.cast_zero, zero_mul]
    positivity

/-- **Tilt bound** at one count of the prefix interval. -/
theorem orderEntropy_ge_tilt (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) {h : ℕ}
    (hh1 : massStart n k ≤ h) (hh2 : h ≤ massStart n k + k) {r : ℝ} (hr : 0 < r) :
    (h : ℝ) / n * Real.log r - Real.log ((1 + 2 * r) / 3) ≤ orderEntropy n k := by
  obtain ⟨k', hk', hk'h⟩ := massOrd_prefix k h hh1 hh2
  have hle : mass n (massOrd n k) ≤ mass n h := by
    rw [← hk'h]; exact mass_massOrd_anti hn hk' hk
  have hpos : 0 < mass n (massOrd n k) := mass_pos _ (massOrd_le hn k hk)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [orderEntropy_eq hn k hk]
  set π := (mass n (massOrd n k) : ℝ) / 3 ^ n with hπ
  have hπpos : 0 < π := by positivity
  -- `π r^h ≤ ((1+2r)/3)^n`
  have hkey : π * r ^ h ≤ ((1 + 2 * r) / 3) ^ n := by
    rw [hπ, div_pow, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine le_trans ?_ (mass_mul_pow_le h hr)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  have hlog : Real.log π + h * Real.log r ≤ n * Real.log ((1 + 2 * r) / 3) := by
    rw [← Real.log_pow, ← Real.log_pow, ← Real.log_mul hπpos.ne' (by positivity)]
    exact Real.log_le_log (by positivity) hkey
  rw [le_div_iff₀ hnr]
  have : (h : ℝ) / n * Real.log r * n = h * Real.log r := by field_simp
  rw [sub_mul, this]
  have : Real.log ((1 + 2 * r) / 3) * n = n * Real.log ((1 + 2 * r) / 3) := by ring
  rw [this]
  linarith

/-- **Two-point tilt bound** (entropy.md: "Apply the bound to the endpoints `l, l+k` of that
prefix with `r_-, r_+`, respectively, and take weights `b, 1-b`"). -/
theorem orderEntropy_tilt_pair (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) {u b rm rp : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hrm : 0 < rm) (hrp : 0 < rp)
    (hlm : -2 * u / b ≤ Real.log rm) (hlp : 2 * u / (1 - b) ≤ Real.log rp) :
    u - b * Real.log ((1 + 2 * rm) / 3) - (1 - b) * Real.log ((1 + 2 * rp) / 3) ≤
      orderEntropy n k + (1 - 2 * (k : ℝ) / n) * u := by
  set l := massStart n k
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 := orderEntropy_ge_tilt hn hk (h := l) le_rfl (by omega) hrm
  have e2 := orderEntropy_ge_tilt hn hk (h := l + k) (by omega) le_rfl hrp
  have hl0 : (0 : ℝ) ≤ (l : ℝ) / n := by positivity
  have hlk0 : (0 : ℝ) ≤ ((l + k : ℕ) : ℝ) / n := by positivity
  have m1 : (l : ℝ) / n * (-2 * u / b) ≤ (l : ℝ) / n * Real.log rm :=
    mul_le_mul_of_nonneg_left hlm hl0
  have m2 : ((l + k : ℕ) : ℝ) / n * (2 * u / (1 - b)) ≤ ((l + k : ℕ) : ℝ) / n * Real.log rp :=
    mul_le_mul_of_nonneg_left hlp hlk0
  have hb1' : 0 < 1 - b := by linarith
  have q1 : b * ((l : ℝ) / n * (-2 * u / b)) = -2 * u * l / n := by field_simp
  have q2 : (1 - b) * (((l + k : ℕ) : ℝ) / n * (2 * u / (1 - b))) =
      2 * u * l / n + 2 * u * k / n := by
    push_cast; field_simp
  have m1' := mul_le_mul_of_nonneg_left m1 hb0.le
  have m2' := mul_le_mul_of_nonneg_left m2 hb1'.le
  have f1 := mul_le_mul_of_nonneg_left e1 hb0.le
  have f2 := mul_le_mul_of_nonneg_left e2 hb1'.le
  rw [q1] at m1'
  rw [q2] at m2'
  rw [mul_sub] at f1 f2
  have E : b * orderEntropy n k + (1 - b) * orderEntropy n k = orderEntropy n k := by ring
  have G : (1 - 2 * (k : ℝ) / n) * u = u - 2 * u * k / n := by ring
  rw [G]
  linear_combination f1 + f2 + m1' + m2' + E

end Selector
