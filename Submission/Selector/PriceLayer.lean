import Submission.Selector.PriceGrowth
import Submission.Selector.PriceGeometry

/-!
# One layer of the price certificate: sublevel sets, shift geometry, last-layer comparisons

Absolute lattice coordinates: the grid point `a + j/N` (`0 ≤ j < N`) is `X / N` with
`X = α + j`, `α = aN`. For a price function `Q` put
`absLevel N α Q s = {X ∈ [α, α+N) : Q(X/N) < s}` (so `F(s) = |absLevel s| / N`) and
`absUpper N α Q s = {X ∈ [α, α+N) : s ≤ Q(X/N)}`.

* `shiftGeom_of_price` (E3, price side): for an even subadditive `Q` with `Q(T) ≥ 1/2` and
  `s ≥ 0`, the sets `L = {Q < s}`, `H1 = {Q ≥ 1/2-s}`, `H2 = {Q ≥ 1/2-2s}` satisfy
  `ShiftGeom`, so all bounds of `PriceGeometry.lean` apply to
  `f = F(s)`, `h = 1 - F(1/2-s)`, `g = 1 - F(1/2-2s)`.
* `lastLayer_one`, `lastLayer_two` (E4, boost.md (1)): with `b = 1 + a`,
  `2F_r(s) ≤ (1+a) + F_K(2s)` and `2F_r(s) ≤ a + F_K(2s) + F_K(4s)`, in counts.
-/

namespace Selector

open Finset

/-- The strict sublevel `{X ∈ [α, α+N) : Q(X/N) < s}` in absolute coordinates. -/
noncomputable def absLevel (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (s : ℝ) : Finset ℤ :=
  (Ico α (α + N)).filter fun X => Q ((X : ℝ) / N) < s

/-- The superlevel `{X ∈ [α, α+N) : s ≤ Q(X/N)}`. -/
noncomputable def absUpper (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (s : ℝ) : Finset ℤ :=
  (Ico α (α + N)).filter fun X => s ≤ Q ((X : ℝ) / N)

theorem mem_absLevel {N : ℕ} {α : ℤ} {Q : ℝ → ℝ} {s : ℝ} {X : ℤ} :
    X ∈ absLevel N α Q s ↔ (α ≤ X ∧ X < α + N) ∧ Q ((X : ℝ) / N) < s := by
  simp [absLevel]

theorem mem_absUpper {N : ℕ} {α : ℤ} {Q : ℝ → ℝ} {s : ℝ} {X : ℤ} :
    X ∈ absUpper N α Q s ↔ (α ≤ X ∧ X < α + N) ∧ s ≤ Q ((X : ℝ) / N) := by
  simp [absUpper]

theorem card_absLevel_add_absUpper (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (s : ℝ) :
    (absLevel N α Q s).card + (absUpper N α Q s).card = N := by
  have := Finset.card_filter_add_card_filter_not (s := Ico α (α + N))
    (fun X : ℤ => Q ((X : ℝ) / N) < s)
  rw [Int.card_Ico, show α + (N : ℤ) - α = N by ring, Int.toNat_natCast] at this
  have e : absUpper N α Q s = (Ico α (α + N)).filter (fun X : ℤ => ¬ Q ((X : ℝ) / N) < s) := by
    unfold absUpper; congr 1; ext X; simp [not_lt]
  rw [e]
  exact this

theorem card_absLevel_le (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (s : ℝ) : (absLevel N α Q s).card ≤ N := by
  have := card_absLevel_add_absUpper N α Q s; omega

theorem absLevel_mono (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) {s s' : ℝ} (h : s ≤ s') :
    absLevel N α Q s ⊆ absLevel N α Q s' := by
  intro X hX
  rw [mem_absLevel] at hX ⊢
  exact ⟨hX.1, lt_of_lt_of_le hX.2 h⟩

/-- Monotonicity in the price: a pointwise smaller price has larger sublevels. -/
theorem absLevel_anti (N : ℕ) (α : ℤ) {Q Q' : ℝ → ℝ} (h : ∀ y, Q y ≤ Q' y) (s : ℝ) :
    absLevel N α Q' s ⊆ absLevel N α Q s := by
  intro X hX
  rw [mem_absLevel] at hX ⊢
  exact ⟨hX.1, lt_of_le_of_lt (h _) hX.2⟩

/-- The absolute sublevel has the size of the relative one (`gridSublevel`). -/
theorem card_absLevel_eq_gridSublevel {N : ℕ} {α : ℤ} {a : ℝ} (hN : 0 < N)
    (ha : a * N = α) (Q : ℝ → ℝ) (s : ℝ) :
    (absLevel N α Q s).card = (gridSublevel N a Q s).card := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine card_bij (fun X _ => X - α) ?_ ?_ ?_
  · intro X hX
    rw [mem_absLevel] at hX
    rw [mem_gridSublevel]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : a + ((X - α : ℤ) : ℝ) / N = (X : ℝ) / N := by
      push_cast; rw [← ha]; field_simp; ring
    rw [this]; exact hX.2
  · intro X _ Y _ h; simpa using h
  · intro j hj
    rw [mem_gridSublevel] at hj
    refine ⟨j + α, ?_, by ring⟩
    rw [mem_absLevel]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : ((j + α : ℤ) : ℝ) / N = a + (j : ℝ) / N := by
      push_cast; rw [← ha]; field_simp; ring
    rw [this]; exact hj.2

/-! ### The modified prices -/

section Modified

variable {K : ℕ} {lam ε : ℝ} {q : ℕ → ℝ → ℝ}

theorem modPrice_even (hax : PriceAxioms K lam q) (r : ℕ) (y : ℝ) :
    modPrice ε (q r) (-y) = modPrice ε (q r) y := by
  simp only [modPrice, hax.even]

theorem modPrice_subadd (hax : PriceAxioms K lam q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (r : ℕ)
    (y z : ℝ) : modPrice ε (q r) (y + z) ≤ modPrice ε (q r) y + modPrice ε (q r) z := by
  simp only [modPrice]
  have := hax.subadd r y z
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 - ε by linarith)
  nlinarith

theorem modPrice_mono (hax : PriceAxioms K lam q) (hε1 : ε ≤ 1) {r r' : ℕ} (h : r ≤ r')
    (y : ℝ) : modPrice ε (q r) y ≤ modPrice ε (q r') y := by
  simp only [modPrice]
  have := mul_le_mul_of_nonneg_left (hax.mono r r' h y) (show 0 ≤ 1 - ε by linarith)
  linarith

/-- **The doubling comparison** (boost.md, "Two comparisons"): for `v ∈ {0, 1}`,
`Q_K(2u + v/N) ≤ 2Q_r(u) - ε + (1-ε)λ/N ≤ 2 Q_r(u)`. -/
theorem modPrice_double (hax : PriceAxioms K lam q) (hε1 : ε ≤ 1) {N : ℕ}
    (hN : 0 < N) (hlip : (1 - ε) * lam / N ≤ ε) (r : ℕ) (u : ℝ) {v : ℝ} (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    modPrice ε (q K) (2 * u + v / N) ≤ 2 * modPrice ε (q r) u := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlam0 : 0 ≤ lam := by
    have h1 := hax.le_abs 0 1; have h2 := hax.nonneg 0 1; simp at h1; linarith
  have hl := hax.lipschitz K (2 * u + v / N) (2 * u)
  rw [add_sub_cancel_left, abs_of_nonneg (div_nonneg hv0 hNr.le)] at hl
  have hl' : q K (2 * u + v / N) ≤ q K (2 * u) + lam / N := by
    have h1 := (abs_le.mp hl).2
    have h2 : lam * (v / N) ≤ lam / N := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith) hNr.le
    linarith
  have hd := hax.double u
  have hm := hax.mono 0 r (Nat.zero_le r) u
  simp only [modPrice]
  have h1ε : 0 ≤ 1 - ε := by linarith
  have := mul_le_mul_of_nonneg_left hl' h1ε
  have := mul_le_mul_of_nonneg_left hd h1ε
  have := mul_le_mul_of_nonneg_left hm h1ε
  have e : (1 - ε) * (lam / N) = (1 - ε) * lam / N := by ring
  nlinarith

end Modified

/-! ### E3, price side: the shift geometry of one layer -/

/-- For an even subadditive price `Q` with `Q(τ/N) ≥ 1/2` and a level `s ≥ 0`, the low set and
the two high sets satisfy `ShiftGeom`. -/
theorem shiftGeom_of_price {N : ℕ} {α τ : ℤ} {Q : ℝ → ℝ} (heven : ∀ y, Q (-y) = Q y)
    (hsub : ∀ y z, Q (y + z) ≤ Q y + Q z) (hT : 1 / 2 ≤ Q ((τ : ℝ) / N)) {s : ℝ}
    (hs : 0 ≤ s) :
    ShiftGeom N α τ (absLevel N α Q s) (absUpper N α Q (1 / 2 - s))
      (absUpper N α Q (1 / 2 - 2 * s)) where
  L_sub x hx := (mem_absLevel.mp hx).1
  H2_sub x hx := (mem_absUpper.mp hx).1
  H12 x hx := by
    rw [mem_absUpper] at hx ⊢
    exact ⟨hx.1, by linarith [hx.2]⟩
  up x hx h1 h2 := by
    rw [mem_absLevel] at hx
    rw [mem_absUpper]
    refine ⟨⟨h2, h1⟩, ?_⟩
    have e : (τ : ℝ) / N = ((x + τ : ℤ) : ℝ) / N + -((x : ℝ) / N) := by push_cast; ring
    have := hsub (((x + τ : ℤ) : ℝ) / N) (-((x : ℝ) / N))
    rw [← e, heven] at this
    linarith [hx.2]
  down x hx h1 h2 := by
    rw [mem_absLevel] at hx
    rw [mem_absUpper]
    refine ⟨⟨h1, h2⟩, ?_⟩
    have e : (τ : ℝ) / N = -(((x - τ : ℤ) : ℝ) / N) + (x : ℝ) / N := by push_cast; ring
    have := hsub (-(((x - τ : ℤ) : ℝ) / N)) ((x : ℝ) / N)
    rw [← e, heven] at this
    linarith [hx.2]
  diff x hx y hy h1 h2 := by
    rw [mem_absLevel] at hx hy
    rw [mem_absUpper]
    refine ⟨⟨h1, h2⟩, ?_⟩
    have e : (τ : ℝ) / N = ((τ + x - y : ℤ) : ℝ) / N + (-((x : ℝ) / N) + (y : ℝ) / N) := by
      push_cast; ring
    have k1 := hsub (((τ + x - y : ℤ) : ℝ) / N) (-((x : ℝ) / N) + (y : ℝ) / N)
    have k2 := hsub (-((x : ℝ) / N)) ((y : ℝ) / N)
    rw [← e] at k1
    rw [heven] at k2
    linarith [hx.2, hy.2]
  sum x hx y hy h1 h2 := by
    rw [mem_absLevel] at hx hy
    rw [mem_absUpper]
    refine ⟨⟨h1, h2⟩, ?_⟩
    have e : (τ : ℝ) / N = -(((x + y - τ : ℤ) : ℝ) / N) + ((x : ℝ) / N + (y : ℝ) / N) := by
      push_cast; ring
    have k1 := hsub (-(((x + y - τ : ℤ) : ℝ) / N)) ((x : ℝ) / N + (y : ℝ) / N)
    have k2 := hsub ((x : ℝ) / N) ((y : ℝ) / N)
    rw [← e, heven] at k1
    linarith [hx.2, hy.2]

/-! ### E4: the two comparisons with the last layer (boost.md (1)) -/

section LastLayer

variable {N : ℕ} {α : ℤ} {Qr QK : ℝ → ℝ}

/-- Doubling of the left part `[a, b/2)`, `b = 1 + a`: every low site `X` there gives the two
layer-`K` sites `2X, 2X+1` below twice the level. -/
theorem card_left_le (hα0 : 0 ≤ α) (hβ : ∃ β : ℤ, 2 * β = N + α)
    (hdouble : ∀ u : ℝ, ∀ v : ℝ, 0 ≤ v → v ≤ 1 → QK (2 * u + v / N) ≤ 2 * Qr u)
    {s : ℝ} (B : ℤ) (hB : 2 * B = N + α) :
    2 * (absLevel N α Qr s ∩ Ico α B).card ≤ (absLevel N α QK (2 * s)).card := by
  set S := absLevel N α Qr s ∩ Ico α B
  have hS : ∀ X ∈ S, α ≤ X ∧ X < B ∧ Qr ((X : ℝ) / N) < s := by
    intro X hX
    simp only [S, mem_inter, mem_absLevel, mem_Ico] at hX
    exact ⟨hX.2.1, hX.2.2, hX.1.2⟩
  have c1 : (S.image (fun X => 2 * X)).card = S.card :=
    card_image_of_injective _ (fun x y h => by simpa using h)
  have c2 : (S.image (fun X => 2 * X + 1)).card = S.card :=
    card_image_of_injective _ (fun x y h => by simpa using h)
  have hd : Disjoint (S.image (fun X => 2 * X)) (S.image (fun X => 2 * X + 1)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨y, _, hy⟩ := mem_image.mp hz'
    omega
  have hsub : S.image (fun X => 2 * X) ∪ S.image (fun X => 2 * X + 1) ⊆
      absLevel N α QK (2 * s) := by
    intro z hz
    rw [mem_absLevel]
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨h1, h2, h3⟩ := hS x hx
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have := hdouble ((x : ℝ) / N) 0 le_rfl zero_le_one
      rw [zero_div, add_zero] at this
      have e : ((2 * x : ℤ) : ℝ) / N = 2 * ((x : ℝ) / N) := by push_cast; ring
      rw [e]; linarith
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨h1, h2, h3⟩ := hS x hx
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have := hdouble ((x : ℝ) / N) 1 zero_le_one le_rfl
      have e : ((2 * x + 1 : ℤ) : ℝ) / N = 2 * ((x : ℝ) / N) + 1 / N := by push_cast; ring
      rw [e]; linarith
  have := card_le_card hsub
  rw [card_union_of_disjoint hd, c1, c2] at this
  omega

/-- **boost.md (1), first comparison**: `2 F_r(s) ≤ (1 + a) + F_K(2s)`, in counts. -/
theorem lastLayer_one (hα0 : 0 ≤ α) (hαN : α ≤ N) (B : ℤ) (hB : 2 * B = N + α)
    (hdouble : ∀ u : ℝ, ∀ v : ℝ, 0 ≤ v → v ≤ 1 → QK (2 * u + v / N) ≤ 2 * Qr u) (s : ℝ) :
    2 * ((absLevel N α Qr s).card : ℤ) ≤ N + α + (absLevel N α QK (2 * s)).card := by
  have hl := card_left_le hα0 ⟨B, hB⟩ hdouble B hB (s := s)
  have hsplit := card_inter_Ico_split (absLevel N α Qr s) (u := α) (v := B) (w := α + N)
    (by omega) (by omega)
  have hall := card_eq_inter_Ico (S := absLevel N α Qr s) (u := α) (w := α + N)
    (fun X hX => (mem_absLevel.mp hX).1)
  have hr := card_inter_Ico_le (absLevel N α Qr s) B (α + N)
  have e : max 0 (α + N - B) = α + N - B := max_eq_right (by omega)
  omega

/-- **boost.md (1), second comparison**: `2 F_r(s) ≤ a + F_K(2s) + F_K(4s)`, in counts. In the
right part `[b/2, b)` let `y` be the largest low site. Every other low site `x` with
`y - x ≥ a/2` gives the two layer-`K` sites `2(y-x), 2(y-x)+1` below `4s`, since
`Q_r(y - x) ≤ Q_r(y) + Q_r(x) < 2s`; at most `aN/2` sites have `y - x < a/2`. -/
theorem lastLayer_two (hα0 : 0 ≤ α) (hαN : α ≤ N) (B : ℤ) (hB : 2 * B = N + α)
    (hA : ∃ A : ℤ, 2 * A = α)
    (hdouble : ∀ u : ℝ, ∀ v : ℝ, 0 ≤ v → v ≤ 1 → QK (2 * u + v / N) ≤ 2 * Qr u)
    (heven : ∀ y, Qr (-y) = Qr y) (hsub : ∀ y z, Qr (y + z) ≤ Qr y + Qr z) (s : ℝ) :
    2 * ((absLevel N α Qr s).card : ℤ) ≤
      α + (absLevel N α QK (2 * s)).card + (absLevel N α QK (4 * s)).card := by
  obtain ⟨A, hA⟩ := hA
  have hl := card_left_le hα0 ⟨B, hB⟩ hdouble B hB (s := s)
  have hsplit := card_inter_Ico_split (absLevel N α Qr s) (u := α) (v := B) (w := α + N)
    (by omega) (by omega)
  have hall := card_eq_inter_Ico (S := absLevel N α Qr s) (u := α) (w := α + N)
    (fun X hX => (mem_absLevel.mp hX).1)
  set R := absLevel N α Qr s ∩ Ico B (α + N) with hRdef
  suffices hR : 2 * (R.card : ℤ) ≤ α + (absLevel N α QK (4 * s)).card by omega
  have hRm : ∀ X ∈ R, B ≤ X ∧ X < α + N ∧ Qr ((X : ℝ) / N) < s := by
    intro X hX
    simp only [R, mem_inter, mem_absLevel, mem_Ico] at hX
    exact ⟨hX.2.1, hX.2.2, hX.1.2⟩
  rcases R.eq_empty_or_nonempty with hRe | hRne
  · rw [hRe, card_empty]; push_cast; positivity
  set y := R.max' hRne
  have hy := hRm y (R.max'_mem hRne)
  -- the near sites `y - x < a/2`
  have hnear : ((R ∩ Ico (y - A + 1) (y + 1)).card : ℤ) ≤ A := by
    have := card_inter_Ico_le R (y - A + 1) (y + 1)
    have e : max 0 (y + 1 - (y - A + 1)) = A := by rw [max_eq_right (by omega)]; ring
    omega
  -- the far sites
  set S := R ∩ Ico B (y - A + 1) with hSdef
  have hRall := card_le_card_inter_Ico_add_card_inter_Ico R (u := B) (v := y - A + 1)
    (w := y + 1) (fun X hX => by
      have h1 := hRm X hX; have h2 := R.le_max' X hX; exact ⟨h1.1, by omega⟩)
  rw [← hSdef] at hRall
  have hS : ∀ X ∈ S, B ≤ X ∧ X ≤ y - A ∧ Qr ((X : ℝ) / N) < s := by
    intro X hX
    simp only [S, mem_inter, mem_Ico] at hX
    exact ⟨hX.2.1, by omega, (hRm X hX.1).2.2⟩
  have c1 : (S.image (fun X => 2 * (y - X))).card = S.card :=
    card_image_of_injective _ (fun x x' (h : 2 * (y - x) = 2 * (y - x')) => by omega)
  have c2 : (S.image (fun X => 2 * (y - X) + 1)).card = S.card :=
    card_image_of_injective _ (fun x x' (h : 2 * (y - x) + 1 = 2 * (y - x') + 1) => by omega)
  have hd : Disjoint (S.image (fun X => 2 * (y - X))) (S.image (fun X => 2 * (y - X) + 1)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨x', _, hx'⟩ := mem_image.mp hz'
    omega
  have hdiff : ∀ X ∈ S, Qr (((y - X : ℤ) : ℝ) / N) < 2 * s := by
    intro X hX
    have e : ((y - X : ℤ) : ℝ) / N = (y : ℝ) / N + -((X : ℝ) / N) := by push_cast; ring
    rw [e]
    have := hsub ((y : ℝ) / N) (-((X : ℝ) / N))
    rw [heven] at this
    linarith [(hS X hX).2.2, hy.2.2]
  have hsub' : S.image (fun X => 2 * (y - X)) ∪ S.image (fun X => 2 * (y - X) + 1) ⊆
      absLevel N α QK (4 * s) := by
    intro z hz
    rw [mem_absLevel]
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨h1, h2, _⟩ := hS x hx
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have := hdouble (((y - x : ℤ) : ℝ) / N) 0 le_rfl zero_le_one
      rw [zero_div, add_zero] at this
      have e : ((2 * (y - x) : ℤ) : ℝ) / N = 2 * (((y - x : ℤ) : ℝ) / N) := by push_cast; ring
      rw [e]; linarith [hdiff x hx]
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨h1, h2, _⟩ := hS x hx
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have := hdouble (((y - x : ℤ) : ℝ) / N) 1 zero_le_one le_rfl
      have e : ((2 * (y - x) + 1 : ℤ) : ℝ) / N = 2 * (((y - x : ℤ) : ℝ) / N) + 1 / N := by
        push_cast; ring
      rw [e]; linarith [hdiff x hx]
  have := card_le_card hsub'
  rw [card_union_of_disjoint hd, c1, c2] at this
  omega

end LastLayer

end Selector
