import Submission.Selector.PriceLog

/-!
# Certificate rows and the per-site knot check (E6/E7)

boost.md, "How to verify a row". Prices are measured in knot units `x = 144 p`. A row is a list
of weighted terms (`RT`); each term expands into a constant and a list of *indicators*
`(c, A, B)`, standing for `c · F(((1-v) A + v B)/144)` averaged over `v ∈ [0, 1]`. Substituting
`1[p < ·]` for `F` and averaging gives the function `ind A B x` (a step for `A = B`, a linear
ramp otherwise), and the row function
\[ S(x) = c_0 + \sum c\, \mathrm{ind}(A, B, x). \]

`checkRow` is the Bool check of `check_boost.verify_row` written as direct substitution (as in
`check_knots.py`): at every knot `κ ∈ [lo, hi]` it tests `tariff(κ) - S(κ) ≥ R`, and for
`κ > lo` also the left limit `tariff(κ) - S(κ⁻) ≥ R`. `checkRow_sound`: if the tariff table is
certified, then `e_k + (1 - 2k/n) (x/144)/γ - S(x) ≥ R` for every real `x ∈ [lo, hi]`, because
both sides are affine between consecutive knots.
-/

namespace Selector

/-- One term of a certificate row; `w` is the weight in units of `10⁻¹⁰`. -/
inductive RT where
  | g (i j : ℕ) (l : ℤ) (w : ℕ)
  | n (i w : ℕ)
  | n2 (i w : ℕ)
  | p (i w : ℕ)
  | p2 (i w : ℕ)
  | z (i w : ℕ)
  | b (i w : ℕ)
  | c (i w : ℕ)

/-- Indicators `(c, A, B)`. -/
abbrev Inds := List (ℚ × ℤ × ℤ)

/-- The geometry constants of one (case, sector): `z` reads `g + zB h + zL - zC f`, `p2` reads
`h + pJ - f`, `n2` reads `h - n2f f`, and `aP = a_+` is the upper end of the grid start. -/
structure CaseConsts where
  zB : ℚ
  zC : ℚ
  zL : ℚ
  pJ : ℚ
  n2f : ℚ
  aP : ℚ

namespace RT

def w : RT → ℕ
  | g _ _ _ w => w
  | n _ w => w
  | n2 _ w => w
  | p _ w => w
  | p2 _ w => w
  | z _ w => w
  | b _ w => w
  | c _ w => w

/-- The weight `w / 10^10`. -/
def wt (t : RT) : ℚ := (t.w : ℚ) / 10 ^ 10

/-- The term per unit weight: constant and indicators (`check_boost.verify_row`). -/
def expand (k : CaseConsts) : RT → ℚ × Inds
  | g i j l _ => (0, [(1, 2 * i + j, 2 * i + j + l - 2), (-1, i, (i : ℤ) - 1), (-1, j, j + l)])
  | n i _ => (1, [(-1 / 2, i, (i : ℤ) - 1), (-1, 72 - (i : ℤ), 73 - (i : ℤ))])
  | n2 i _ => (1, [(-k.n2f, i, (i : ℤ) - 1), (-1, 72 - (i : ℤ), 73 - (i : ℤ))])
  | p i _ => (1 + k.aP, [(-1, i, (i : ℤ) - 1), (-1, 72 - (i : ℤ), 73 - (i : ℤ))])
  | p2 i _ => (1 + k.pJ, [(-1, i, (i : ℤ) - 1), (-1, 72 - (i : ℤ), 73 - (i : ℤ))])
  | z i _ => (1 + k.zB + k.zL, [(-k.zC, i, (i : ℤ) - 1), (-k.zB, 72 - (i : ℤ), 73 - (i : ℤ)),
      (-1, 72 - 2 * (i : ℤ), 74 - 2 * (i : ℤ))])
  | b i _ => (1 + k.aP, [(-2, i, i)])
  | c i _ => (k.aP, [(-2, (i / 2 : ℕ), (i / 2 : ℕ))])

end RT

/-- Scale indicators by a weight. -/
def scaleInds (w : ℚ) (l : Inds) : Inds := l.map fun e => (w * e.1, e.2)

/-- The constant and indicators of a whole row, plus extra indicators (the high-row link). -/
def rowExpand (k : CaseConsts) (row : List RT) (extra : Inds) : ℚ × Inds :=
  row.foldr (fun t acc => (t.wt * (t.expand k).1 + acc.1, scaleInds t.wt (t.expand k).2 ++ acc.2))
    (0, extra)

/-! ### Indicator values -/

/-- `max 0 (min 1 y)`. -/
def clampQ (y : ℚ) : ℚ := max 0 (min 1 y)

/-- The `v`-average of `1[x < (1-v) A + v B]` at a knot `x = κ`. -/
def indK (A B κ : ℤ) : ℚ :=
  if A = B then (if κ < A then 1 else 0) else clampQ (((max A B - κ : ℤ) : ℚ) / |A - B|)

/-- Its left limit at `κ`. -/
def indL (A B κ : ℤ) : ℚ :=
  if A = B then (if κ ≤ A then 1 else 0) else clampQ (((max A B - κ : ℤ) : ℚ) / |A - B|)

/-- The `v`-average of `1[x < (1-v) A + v B]` at a real `x` (knot units). -/
noncomputable def ind (A B : ℤ) (x : ℝ) : ℝ :=
  if A = B then (if x < A then 1 else 0) else max 0 (min 1 (((max A B : ℤ) - x) / |(A : ℝ) - B|))

def sumK (l : Inds) (κ : ℤ) : ℚ := (l.map fun e => e.1 * indK e.2.1 e.2.2 κ).sum
def sumL (l : Inds) (κ : ℤ) : ℚ := (l.map fun e => e.1 * indL e.2.1 e.2.2 κ).sum
noncomputable def sumR (l : Inds) (x : ℝ) : ℝ := (l.map fun e => (e.1 : ℝ) * ind e.2.1 e.2.2 x).sum

/-- The row function `S(x) = c₀ + ∑ c ind(A, B, x)`. -/
noncomputable def Sreal (e : ℚ × Inds) (x : ℝ) : ℝ := e.1 + sumR e.2 x

/-! ### Interpolation between knots -/

theorem clamp_interp {M d κ : ℤ} (hd : 0 < d) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    max 0 (min 1 (((M : ℝ) - (κ + θ)) / d)) =
      (1 - θ) * max 0 (min 1 (((M - κ : ℤ) : ℝ) / d)) +
        θ * max 0 (min 1 (((M - (κ + 1) : ℤ) : ℝ) / d)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  push_cast
  rcases le_or_gt (M - d) κ with h | h
  · rcases le_or_gt M κ with h' | h'
    · -- all values are `0`
      have hM : (M : ℝ) ≤ κ := by exact_mod_cast h'
      have a1 : ((M : ℝ) - (κ + θ)) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hdr.le
      have a2 : ((M : ℝ) - κ) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hdr.le
      have a3 : ((M : ℝ) - (κ + 1)) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hdr.le
      rw [max_eq_left (min_le_of_right_le a1), max_eq_left (min_le_of_right_le a2),
        max_eq_left (min_le_of_right_le a3)]
      ring
    · -- the linear part: `M - d ≤ κ` and `κ + 1 ≤ M`
      have hk1 : κ + 1 ≤ M := h'
      have hk2 : M - d ≤ κ := h
      have r1 : ((M : ℝ) - κ) / d ≤ 1 := by
        rw [div_le_one hdr]; have : ((M - d : ℤ) : ℝ) ≤ κ := by exact_mod_cast hk2
        push_cast at this; linarith
      have r2 : 0 ≤ ((M : ℝ) - (κ + 1)) / d := by
        apply div_nonneg _ hdr.le; have : ((κ + 1 : ℤ) : ℝ) ≤ M := by exact_mod_cast hk1
        push_cast at this; linarith
      have r3 : ((M : ℝ) - (κ + θ)) / d ≤ 1 := by
        rw [div_le_one hdr]; have : ((M - d : ℤ) : ℝ) ≤ κ := by exact_mod_cast hk2
        push_cast at this; linarith
      have r4 : 0 ≤ ((M : ℝ) - (κ + θ)) / d := by
        apply div_nonneg _ hdr.le; have : ((κ + 1 : ℤ) : ℝ) ≤ M := by exact_mod_cast hk1
        push_cast at this; linarith
      have r5 : ((M : ℝ) - (κ + 1)) / d ≤ 1 := by
        rw [div_le_one hdr]; have : ((M - d : ℤ) : ℝ) ≤ κ := by exact_mod_cast hk2
        push_cast at this; linarith
      have r6 : 0 ≤ ((M : ℝ) - κ) / d := by
        apply div_nonneg _ hdr.le; have : ((κ + 1 : ℤ) : ℝ) ≤ M := by exact_mod_cast hk1
        push_cast at this; linarith
      rw [min_eq_right r1, min_eq_right r3, min_eq_right r5, max_eq_right r2, max_eq_right r4,
        max_eq_right r6]
      field_simp
      ring
  · -- all values are `1`: `κ + 1 ≤ M - d`
    have hk : ((κ + 1 : ℤ) : ℝ) ≤ ((M - d : ℤ) : ℝ) := by exact_mod_cast (show κ + 1 ≤ M - d by omega)
    push_cast at hk
    have a1 : 1 ≤ ((M : ℝ) - (κ + θ)) / d := by rw [le_div_iff₀ hdr]; linarith
    have a2 : 1 ≤ ((M : ℝ) - κ) / d := by rw [le_div_iff₀ hdr]; linarith
    have a3 : 1 ≤ ((M : ℝ) - (κ + 1)) / d := by rw [le_div_iff₀ hdr]; linarith
    rw [min_eq_left a1, min_eq_left a2, min_eq_left a3, max_eq_right zero_le_one]
    ring

/-- **Interpolation**: on `[κ, κ + 1)` each indicator is affine, from its value at `κ` to its
left limit at `κ + 1`. -/
theorem ind_interp (A B κ : ℤ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ind A B (κ + θ) = (1 - θ) * indK A B κ + θ * indL A B (κ + 1) := by
  unfold ind indK indL
  by_cases hAB : A = B
  · simp only [hAB, ite_true]
    by_cases hk : κ < B
    · have : (κ : ℝ) + θ < B := by
        have : ((κ + 1 : ℤ) : ℝ) ≤ B := by exact_mod_cast hk
        push_cast at this; linarith
      rw [ite_eq_left this, ite_eq_left hk, ite_eq_left (show κ + 1 ≤ B by omega)]
      push_cast; ring
    · push Not at hk
      have : ¬ ((κ : ℝ) + θ < B) := by
        push Not; have : (B : ℝ) ≤ κ := by exact_mod_cast hk
        linarith
      rw [ite_eq_right this, ite_eq_right (show ¬ κ < B by omega),
        ite_eq_right (show ¬ κ + 1 ≤ B by omega)]
      push_cast; ring
  · simp only [hAB, ite_false]
    have hd : 0 < |A - B| := abs_pos.mpr (sub_ne_zero.mpr hAB)
    have e : |(A : ℝ) - B| = ((|A - B| : ℤ) : ℝ) := by push_cast; rfl
    rw [e]
    have := clamp_interp (M := max A B) (κ := κ) hd h0 h1
    unfold clampQ
    push_cast at this ⊢
    exact this

theorem sumR_interp (l : Inds) (κ : ℤ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    sumR l (κ + θ) = (1 - θ) * sumK l κ + θ * sumL l (κ + 1) := by
  induction l with
  | nil => simp [sumR, sumK, sumL]
  | cons e l ih =>
    simp only [sumR, sumK, sumL, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ind_interp _ _ _ h0 h1]
    push_cast
    ring

theorem sumR_knot (l : Inds) (κ : ℤ) : sumR l κ = sumK l κ := by
  have := sumR_interp l κ (θ := 0) le_rfl zero_lt_one
  simpa using this

/-! ### The per-site check -/

/-- The knot check of one row with tariff table `tar` (indexed by the knot) on `[lo, hi]`. -/
def checkRow (tar : List ℚ) (lo hi : ℕ) (e : ℚ × Inds) (R : ℚ) : Bool :=
  (List.range (hi + 1 - lo)).all fun i =>
    let κ := lo + i
    decide (R ≤ tar.getD κ 0 - e.1 - sumK e.2 κ) &&
      (i == 0 || decide (R ≤ tar.getD κ 0 - e.1 - sumL e.2 κ))

/-- A certified tariff table for the multiplier `γ`. -/
def TariffTable (γ : ℚ) (tar : List ℚ) : Prop :=
  ∀ κ : ℕ, κ ≤ 144 → tariff ((κ : ℚ) / 144) γ = some (tar.getD κ 0)

/-- The Bool certificate of a tariff table. -/
def checkTariffs (γ : ℚ) (tar : List ℚ) : Bool :=
  (List.range 145).all fun κ => tariff ((κ : ℚ) / 144) γ == some (tar.getD κ 0)

theorem tariffTable_of_check {γ : ℚ} {tar : List ℚ} (h : checkTariffs γ tar = true) :
    TariffTable γ tar := by
  intro κ hκ
  unfold checkTariffs at h
  rw [List.all_eq_true] at h
  have := h κ (List.mem_range.mpr (by omega))
  simpa using this

/-- **Soundness of the knot check.** -/
theorem checkRow_sound {γ : ℚ} {tar : List ℚ} (htar : TariffTable γ tar) {lo hi : ℕ}
    (hhi : hi ≤ 144) {e : ℚ × Inds} {R : ℚ} (hc : checkRow tar lo hi e R = true) {n : ℕ}
    (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) {x : ℝ} (hx1 : (lo : ℝ) ≤ x) (hx2 : x ≤ hi) :
    (R : ℝ) ≤ orderEntropy n k + (1 - 2 * (k : ℝ) / n) * (x / 144 / γ) - Sreal e x := by
  unfold checkRow at hc
  rw [List.all_eq_true] at hc
  -- the tariff side at a knot
  have tarK : ∀ κ : ℕ, κ ≤ 144 → ((tar.getD κ 0 : ℚ) : ℝ) ≤
      orderEntropy n k + (1 - 2 * (k : ℝ) / n) * ((κ : ℝ) / 144 / γ) := by
    intro κ hκ
    have := tariff_sound (htar κ hκ) hn hk
    push_cast at this
    exact this
  have chkK : ∀ κ : ℕ, lo ≤ κ → κ ≤ hi → R ≤ tar.getD κ 0 - e.1 - sumK e.2 κ := by
    intro κ h1 h2
    have := hc (κ - lo) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [show lo + (κ - lo) = κ by omega] at this
    exact_mod_cast this.1
  have chkL : ∀ κ : ℕ, lo < κ → κ ≤ hi → R ≤ tar.getD κ 0 - e.1 - sumL e.2 κ := by
    intro κ h1 h2
    have := hc (κ - lo) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at this
    rw [show lo + (κ - lo) = κ by omega] at this
    rcases this.2 with h | h
    · omega
    · exact_mod_cast h
  set E : ℝ → ℝ := fun y => orderEntropy n k + (1 - 2 * (k : ℝ) / n) * (y / 144 / γ) with hE
  have hEaff : ∀ (y : ℝ) (θ : ℝ), E (y + θ) = (1 - θ) * E y + θ * E (y + 1) := by
    intro y θ; simp only [hE]; ring
  unfold Sreal
  -- locate `x`
  rcases eq_or_lt_of_le hx2 with hxe | hxl
  · -- the top knot
    subst hxe
    have h1 := tarK hi hhi
    have h2 := chkK hi (by exact_mod_cast hx1) le_rfl
    have h3 := sumR_knot e.2 hi
    push_cast at h3
    rw [h3]
    have h2' : (R : ℝ) ≤ (tar.getD hi 0 : ℝ) - e.1 - sumK e.2 hi := by exact_mod_cast h2
    linarith
  · set κ : ℕ := ⌊x⌋₊ with hκ
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg lo) hx1
    have hκ1 : (κ : ℝ) ≤ x := Nat.floor_le hx0
    have hκ2 : x < κ + 1 := Nat.lt_floor_add_one x
    have hlo : lo ≤ κ := Nat.le_floor hx1
    have hhik : κ < hi := by
      have : (κ : ℝ) < hi := lt_of_le_of_lt hκ1 hxl
      exact_mod_cast this
    set θ := x - κ with hθ
    have hθ0 : 0 ≤ θ := by linarith
    have hθ1 : θ < 1 := by linarith
    have hxθ : x = ((κ : ℤ) : ℝ) + θ := by push_cast; ring
    have hS := sumR_interp e.2 κ hθ0 hθ1
    rw [← hxθ] at hS
    have hEx := hEaff κ θ
    rw [show (κ : ℝ) + θ = x by ring] at hEx
    simp only [hE] at hEx
    rw [hS]
    have t1 := tarK κ (by omega)
    have t2 := tarK (κ + 1) (by omega)
    have c1 : (R : ℝ) ≤ (tar.getD κ 0 : ℝ) - e.1 - sumK e.2 κ := by
      exact_mod_cast chkK κ hlo hhik.le
    have c2 : (R : ℝ) ≤ (tar.getD (κ + 1) 0 : ℝ) - e.1 - sumL e.2 ((κ : ℤ) + 1) := by
      have := chkL (κ + 1) (by omega) (by omega)
      push_cast at this
      exact_mod_cast this
    push_cast at t2
    have : (1 - θ) * ((R : ℝ) - ((tar.getD κ 0 : ℚ) : ℝ) + e.1 + sumK e.2 κ) +
        θ * ((R : ℝ) - ((tar.getD (κ + 1) 0 : ℚ) : ℝ) + e.1 + sumL e.2 ((κ : ℤ) + 1)) ≤ 0 := by
      have a : (R : ℝ) - ((tar.getD κ 0 : ℚ) : ℝ) + e.1 + sumK e.2 κ ≤ 0 := by linarith
      have b : (R : ℝ) - ((tar.getD (κ + 1) 0 : ℚ) : ℝ) + e.1 + sumL e.2 ((κ : ℤ) + 1) ≤ 0 := by
        linarith
      nlinarith
    have hT : orderEntropy n k + (1 - 2 * (k : ℝ) / n) * (x / 144 / γ) ≥
        (1 - θ) * ((tar.getD κ 0 : ℚ) : ℝ) + θ * ((tar.getD (κ + 1) 0 : ℚ) : ℝ) := by
      rw [hEx]; nlinarith
    nlinarith

end Selector
