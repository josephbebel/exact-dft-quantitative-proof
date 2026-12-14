import Submission.Selector.PriceCase
import Submission.Selector.PriceShift

/-!
# The layer facts from the price axioms (E5)

For the modified prices `Q_r = (1-ε) q_r + ε` on the grid `[α, α+N)` and a common shift `τ`
with `Q_r(τ/N) ≥ 1/2`, every layer `1 ≤ r ≤ K` satisfies `LayerFacts` in its sector
`secOf = min 7 ⌊8 P_r⌋`, `P_r = max_G Q_r` (boost.md, "Shift cases" and "A chain of
multipliers"): `P ≥ 1/4`; `T ≥ a ⇒ P ≥ 1/2`; for `2T ≤ 1` every price is at least `1/2 - P`;
`Q ≤ 1` on `G`.
-/

namespace Selector

open Finset

/-- `P = max_G Q`. -/
noncomputable def gridMax (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) : ℝ :=
  if h : (Ico α (α + N)).Nonempty then (Ico α (α + N)).sup' h (fun X => Q ((X : ℝ) / N)) else 0

/-- The price sector `min 7 ⌊8P⌋`. -/
noncomputable def secOf (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) : ℕ := min 7 ⌊8 * gridMax N α Q⌋₊

theorem grid_nonempty {N : ℕ} (hN : 0 < N) (α : ℤ) : (Ico α (α + N)).Nonempty :=
  ⟨α, by simp; omega⟩

theorem le_gridMax {N : ℕ} {α : ℤ} {Q : ℝ → ℝ} {X : ℤ} (hX : X ∈ Ico α (α + N)) :
    Q ((X : ℝ) / N) ≤ gridMax N α Q := by
  unfold gridMax
  rw [dif_pos ⟨X, hX⟩]
  exact le_sup' (fun X : ℤ => Q ((X : ℝ) / N)) hX

theorem exists_gridMax {N : ℕ} (hN : 0 < N) (α : ℤ) (Q : ℝ → ℝ) :
    ∃ X ∈ Ico α (α + N), Q ((X : ℝ) / N) = gridMax N α Q := by
  unfold gridMax
  rw [dif_pos (grid_nonempty hN α)]
  obtain ⟨X, hX, he⟩ := exists_mem_eq_sup' (grid_nonempty hN α) (fun X : ℤ => Q ((X : ℝ) / N))
  exact ⟨X, hX, he.symm⟩

/-- The shift cases cover `(0, (1 + a₊)/2]`. -/
theorem exists_case {T : ℝ} (h0 : 0 < T) (h1 : T ≤ (1 + (aPlus : ℝ)) / 2) :
    ∃ c ≤ 7, (cutL c : ℝ) < T ∧ T ≤ (cutR c : ℝ) := by
  have hP : (aPlus : ℝ) = 341787 / 1000000 := by norm_num [aPlus]
  rw [hP] at h1
  by_cases c0 : T ≤ 1 / 4
  · exact ⟨0, by norm_num, by norm_num [cutL]; linarith, by norm_num [cutR]; linarith⟩
  by_cases c1 : T ≤ 1439 / 5000
  · exact ⟨1, by norm_num, by norm_num [cutL]; linarith, by norm_num [cutR]; linarith⟩
  by_cases c2 : T ≤ 147 / 500
  · exact ⟨2, by norm_num, by norm_num [cutL]; linarith, by norm_num [cutR]; linarith⟩
  by_cases c3 : T ≤ 1 / 3
  · exact ⟨3, by norm_num, by norm_num [cutL]; linarith, by norm_num [cutR]; linarith⟩
  by_cases c4 : T ≤ 1759 / 5000
  · exact ⟨4, by norm_num, by norm_num [cutL]; linarith, by norm_num [cutR]; linarith⟩
  by_cases c5 : T ≤ 43489 / 100000
  · exact ⟨5, by norm_num, by norm_num [cutL]; linarith, by norm_num [cutR]; linarith⟩
  by_cases c6 : T ≤ 1 / 2
  · exact ⟨6, by norm_num, by norm_num [cutL]; linarith, by norm_num [cutR]; linarith⟩
  · refine ⟨7, le_rfl, by norm_num [cutL]; linarith, ?_⟩
    simp only [cutR, aPlus]; push_cast; linarith

section Facts

variable {K N : ℕ} {lam ε : ℝ} {q : ℕ → ℝ → ℝ} {α τ : ℤ} {a : ℝ} {c : ℕ}

/-- Every price is at least `1/2 - P` when `2T ≤ 1` (boost.md, "For `P < 1/2` ... every price
at least `1/2 - P`"). -/
theorem price_ge_half_sub {Q : ℝ → ℝ} (heven : ∀ y, Q (-y) = Q y)
    (hsub : ∀ y z, Q (y + z) ≤ Q y + Q z) (hT : 1 / 2 ≤ Q ((τ : ℝ) / N)) (hN : 0 < N)
    (h2 : 2 * τ ≤ (N : ℤ)) (hτ0 : 0 ≤ τ) {X : ℤ} (hX : X ∈ Ico α (α + N)) :
    1 / 2 - gridMax N α Q ≤ Q ((X : ℝ) / N) := by
  have hNr : (N : ℝ) ≠ 0 := by have : (0 : ℝ) < N := by exact_mod_cast hN
                               exact this.ne'
  rw [mem_Ico] at hX
  by_cases hp : X + τ < α + N
  · have hm := le_gridMax (Q := Q) (show X + τ ∈ Ico α (α + N) by rw [mem_Ico]; omega)
    have := hsub (((X + τ : ℤ) : ℝ) / N) (-((X : ℝ) / N))
    rw [heven] at this
    have e : ((X + τ : ℤ) : ℝ) / N + -((X : ℝ) / N) = (τ : ℝ) / N := by push_cast; field_simp; ring
    rw [e] at this
    linarith
  · have hm := le_gridMax (Q := Q) (show X - τ ∈ Ico α (α + N) by rw [mem_Ico]; omega)
    have := hsub ((X : ℝ) / N) (-(((X - τ : ℤ) : ℝ) / N))
    rw [heven] at this
    have e : (X : ℝ) / N + -(((X - τ : ℤ) : ℝ) / N) = (τ : ℝ) / N := by push_cast; field_simp; ring
    rw [e] at this
    linarith

/-- `T ≥ a` forces `P ≥ 1/2`. -/
theorem half_le_gridMax {Q : ℝ → ℝ} (hT : 1 / 2 ≤ Q ((τ : ℝ) / N)) (hτα : α ≤ τ)
    (hτ1 : 2 * τ ≤ N + α) (hN : 0 < N) (hα0 : 0 ≤ α) : 1 / 2 ≤ gridMax N α Q := by
  have := le_gridMax (Q := Q) (show τ ∈ Ico α (α + N) by rw [mem_Ico]; omega)
  linarith

/-- **The layer facts.** -/
theorem layerFacts_of (hax : PriceAxioms K lam q) (hN : 0 < N) (hNe : ∃ M : ℤ, (N : ℤ) = 2 * M)
    (hα : a * N = α) (hαe : ∃ A : ℤ, α = 2 * A) (haM : (aMinus : ℝ) ≤ a) (haP : a ≤ (aPlus : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlip : (1 - ε) * lam / N ≤ ε)
    (hK1 : ∀ X ∈ Ico α (α + N), q K ((X : ℝ) / N) ≤ 1)
    (hT : ∀ r, 1 / 2 ≤ modPrice ε (q r) ((τ : ℝ) / N)) (hτ0 : 0 < τ) (hτ1 : 2 * τ ≤ N + α)
    (hc7 : c ≤ 7) (hcL : (cutL c : ℝ) * N < τ) (hcR : (τ : ℝ) ≤ (cutR c : ℝ) * N)
    {r : ℕ} (hrK : r ≤ K) :
    LayerFacts N α τ (modPrice ε (q r)) (modPrice ε (q K)) c (secOf N α (modPrice ε (q r))) := by
  set Q := modPrice ε (q r) with hQ
  set s := secOf N α Q with hs
  set P := gridMax N α Q with hPdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlam0 : 0 ≤ lam := by
    have h1 := hax.le_abs 0 1; have h2 := hax.nonneg 0 1; simp at h1; linarith
  have hαr : (α : ℝ) = a * N := hα.symm
  have hα0 : 0 ≤ α := by
    have : (0 : ℝ) ≤ α := by
      rw [hαr]; apply mul_nonneg _ hNr.le
      have : (0 : ℝ) < aMinus := by norm_num [aMinus]
      linarith
    exact_mod_cast this
  have hα2 : 2 * α ≤ (N : ℤ) := by
    have : (2 : ℝ) * α ≤ N := by
      rw [hαr]
      have : (aPlus : ℝ) ≤ 1 / 2 := by norm_num [aPlus]
      nlinarith
    exact_mod_cast this
  have heven : ∀ y, Q (-y) = Q y := modPrice_even hax r
  have hsub : ∀ y z, Q (y + z) ≤ Q y + Q z := modPrice_subadd hax hε0.le hε1 r
  have hQ0 : ∀ y, 0 ≤ Q y := by
    intro y; simp only [hQ, modPrice]
    have := hax.nonneg r y
    have : 0 ≤ (1 - ε) * q r y := mul_nonneg (by linarith) this
    linarith
  have hQK : ∀ y, Q y ≤ modPrice ε (q K) y := modPrice_mono hax hε1 hrK
  have hQ1 : ∀ X ∈ Ico α (α + N), Q ((X : ℝ) / N) ≤ 1 := by
    intro X hX
    have := hQK ((X : ℝ) / N)
    have h1 := hK1 X hX
    simp only [modPrice] at this ⊢
    nlinarith
  have hP0 : 0 ≤ P := by
    obtain ⟨X, -, hX⟩ := exists_gridMax hN α Q
    rw [hPdef, ← hX]; exact hQ0 _
  have hP1 : P ≤ 1 := by
    obtain ⟨X, hXm, hX⟩ := exists_gridMax hN α Q
    rw [hPdef, ← hX]; exact hQ1 X hXm
  -- sector arithmetic
  have hs7 : s ≤ 7 := min_le_left _ _
  have hsP : (s : ℝ) ≤ 8 * P := by
    have : s ≤ ⌊8 * P⌋₊ := min_le_right _ _
    calc (s : ℝ) ≤ (⌊8 * P⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ 8 * P := Nat.floor_le (by linarith)
  have hsP' : s < 7 → 8 * P < s + 1 := by
    intro h
    have : s = ⌊8 * P⌋₊ := by
      rw [hs, secOf]; rw [← hPdef]
      apply min_eq_right
      by_contra hc
      push Not at hc
      simp only [secOf, ← hPdef] at hs
      omega
    rw [this]; exact Nat.lt_floor_add_one _
  have hs_ge : ∀ m : ℕ, m ≤ 7 → (m : ℝ) ≤ 8 * P → m ≤ s := by
    intro m hm h
    simp only [hs, secOf, ← hPdef]
    exact le_min hm (Nat.le_floor h)
  -- the shift facts
  have hTr := hT r
  have hhalf : α ≤ τ → 1 / 2 ≤ P := fun h => half_le_gridMax hTr h hτ1 hN hα0
  have hlowT : s < 4 → τ < α := by
    intro h4
    by_contra hc
    push Not at hc
    have := hs_ge 4 (by norm_num) (by have := hhalf hc; push_cast; linarith)
    omega
  have hPquarter : 1 / 4 ≤ P := by
    by_cases h2 : 2 * τ ≤ (N : ℤ)
    · have hX : α ∈ Ico α (α + N) := by rw [mem_Ico]; omega
      have h1 := price_ge_half_sub heven hsub hTr hN h2 hτ0.le hX
      have h2 := le_gridMax (Q := Q) hX
      linarith
    · have := hhalf (by omega); linarith
  have hs2 : 2 ≤ s := hs_ge 2 (by norm_num) (by push_cast; linarith)
  refine
    { hN := hN, hNeven := hNe, hαeven := hαe, hα0 := hα0, hα2 := hα2,
      haP := ?_, haM := ?_, heven := heven, hsub := hsub, hT := hTr, hτ0 := hτ0, hτ1 := hτ1,
      hdouble := ?_, hgrowth := ?_, hsec := ?_, hcaseL := hcL, hcaseR := hcR, hlowT := hlowT,
      hrange := ?_, hFK := ?_, hs2 := hs2, hs7 := hs7, hs5 := ?_, hc := hc7 }
  · rw [hαr]; exact mul_le_mul_of_nonneg_right haP hNr.le
  · rw [hαr]; exact mul_le_mul_of_nonneg_right haM hNr.le
  · intro u v hv0 hv1
    exact modPrice_double hax hε1 hN hlip r u hv0 hv1
  · intro x y hx hxy ⟨X, hX1, hX2, hXp⟩
    have hlip2 : (1 - ε) * lam / N ≤ 2 * ε := by linarith
    have hg := gridSublevel_growth (a := a) hax hN hε1 hlip2 r hx hxy
      ⟨X - α, by omega, by omega, by
        have e : a + ((X - α : ℤ) : ℝ) / N = (X : ℝ) / N := by
          push_cast; rw [hαr]; field_simp; ring
        rw [e]; exact hXp⟩
    unfold cntR
    rw [card_absLevel_eq_gridSublevel hN hα, card_absLevel_eq_gridSublevel hN hα,
      card_absLevel_eq_gridSublevel hN hα]
    exact_mod_cast hg
  · obtain ⟨X, hXm, hX⟩ := exists_gridMax hN α Q
    rw [mem_Ico] at hXm
    exact ⟨X, hXm.1, hXm.2, by rw [hX]; linarith⟩
  · intro X hX
    constructor
    · by_cases h3 : 3 ≤ s
      · have : secLo s = 0 := by unfold secLo; omega
        rw [this]; push_cast; have := hQ0 ((X : ℝ) / N); linarith
      · have hs2' : s = 2 := by omega
        have h2 : 2 * τ ≤ (N : ℤ) := by have := hlowT (by omega); omega
        have := price_ge_half_sub heven hsub hTr hN h2 hτ0.le hX
        have hP3 := hsP' (by omega)
        rw [hs2'] at hP3 ⊢
        simp only [secLo]; push_cast at hP3 ⊢
        linarith
    · have hm := le_gridMax (Q := Q) hX
      by_cases h7 : s < 7
      · have := hsP' h7
        simp only [secHi]; push_cast
        linarith
      · have : s = 7 := by omega
        rw [this]; simp only [secHi]; push_cast
        have := hQ1 X hX
        linarith
  · intro y
    unfold cntR
    exact_mod_cast card_le_card (fun X hX => by
      rw [mem_absLevel] at hX ⊢
      exact ⟨hX.1, lt_of_le_of_lt (hQK _) hX.2⟩)
  · intro h5
    have hcl : (cutL 5 : ℝ) ≤ cutL c := by
      interval_cases c <;> norm_num [cutL]
    have h1 : (cutL 5 : ℝ) = 1759 / 5000 := by norm_num [cutL]
    have hτα : α ≤ τ := by
      have : (α : ℝ) ≤ τ := by
        rw [hαr]
        have : (aPlus : ℝ) ≤ 1759 / 5000 := by norm_num [aPlus]
        nlinarith
      exact_mod_cast this
    exact hs_ge 4 (by norm_num) (by have := hhalf hτα; push_cast; linarith)

end Facts

end Selector
