import Submission.Selector.PriceChain

/-!
# Semantics of the row terms

For one layer with modified price `Q = Q_r` (and last-layer price `Q_K`), in a shift case `c`
and price sector `s`, every admissible term `t` of a row satisfies, for every `v ∈ [0, 1]`,
\[ \mathrm{termCnt}(t)(v) \ \ge\ -\mathrm{loss}(t) - \sum_{j \in \mathrm{chg}(t)} N F_K(j/72), \]
where `termCnt` is the count form `N c₀ + ∑ c · N F(threshold_v)` of the term per unit weight,
`loss = 1` for `g` (cyclic growth, `LayerHyp.hgrowth`), `loss = 2` for `z` (shift geometry,
`geoR`), `0` otherwise, and the charges `chg` are those of the link tags `b`, `c`.
`LayerHyp` collects the facts about the layer that are used. The bound for a whole row is
`row_ge` (`PriceLink`), and `sum_Sreal_ge` (`PriceMean`) turns it into a bound on the layer sum.
-/

namespace Selector

open Finset

/-- The left cuts of the shift cases `0..7`; case `c` is `cutL c · N < τ ≤ cutR c · N`. -/
def cutL (c : ℕ) : ℚ :=
  match c with
  | 0 => 0
  | 1 => 1 / 4
  | 2 => 1439 / 5000
  | 3 => 147 / 500
  | 4 => 1 / 3
  | 5 => 1759 / 5000
  | 6 => 43489 / 100000
  | _ => 1 / 2

def cutR (c : ℕ) : ℚ :=
  match c with
  | 0 => 1 / 4
  | 1 => 1439 / 5000
  | 2 => 147 / 500
  | 3 => 1 / 3
  | 4 => 1759 / 5000
  | 5 => 43489 / 100000
  | 6 => 1 / 2
  | _ => (1 + aPlus) / 2

/-- The facts about one layer used by the row semantics. `N F(s) = cntR N α Q s`. -/
structure LayerHyp (N : ℕ) (α τ : ℤ) (Q QK : ℝ → ℝ) (c s : ℕ) : Prop where
  hN : 0 < N
  hNeven : ∃ M : ℤ, (N : ℤ) = 2 * M
  hαeven : ∃ A : ℤ, α = 2 * A
  hα0 : 0 ≤ α
  hα2 : 2 * α ≤ N
  haP : (α : ℝ) ≤ (aPlus : ℝ) * N
  haM : (aMinus : ℝ) * N ≤ α
  heven : ∀ y, Q (-y) = Q y
  hsub : ∀ y z, Q (y + z) ≤ Q y + Q z
  hT : 1 / 2 ≤ Q ((τ : ℝ) / N)
  hτ0 : 0 < τ
  hτ1 : 2 * τ ≤ N + α
  hdouble : ∀ u v : ℝ, 0 ≤ v → v ≤ 1 → QK (2 * u + v / N) ≤ 2 * Q u
  hgrowth : ∀ a b : ℝ, 0 ≤ a → a ≤ b → (∃ X : ℤ, α ≤ X ∧ X < α + N ∧ b + 2 * a ≤ Q ((X : ℝ) / N)) →
    cntR N α Q b + cntR N α Q a ≤ cntR N α Q (b + 2 * a) + 1
  hsec : ∃ X : ℤ, α ≤ X ∧ X < α + N ∧ (s : ℝ) / 8 ≤ Q ((X : ℝ) / N)
  hcaseL : (cutL c : ℝ) * N < τ
  hcaseR : (τ : ℝ) ≤ (cutR c : ℝ) * N
  hlowT : s < 4 → τ < α

/-! ### Count forms of the terms (unit weight) -/

section Forms

variable (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (kc : CaseConsts) (i w : ℕ) (v : ℝ)

local notation "F" => cntR N α Q

theorem termCnt_n : termCnt N α Q ((RT.n i w).expand kc) v =
    N - F ((i - v) / 144) / 2 - F (1 / 2 - (i - v) / 144) := by
  simp only [termCnt_eq, cntSum, RT.expand, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rw [show ((i : ℝ) + (i - 1 - i) * v) / 144 = (i - v) / 144 by ring,
    show (72 - (i : ℝ) + (73 - i - (72 - i)) * v) / 144 = 1 / 2 - (i - v) / 144 by ring]
  ring

theorem termCnt_n2 : termCnt N α Q ((RT.n2 i w).expand kc) v =
    N - kc.n2f * F ((i - v) / 144) - F (1 / 2 - (i - v) / 144) := by
  simp only [termCnt_eq, cntSum, RT.expand, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rw [show ((i : ℝ) + (i - 1 - i) * v) / 144 = (i - v) / 144 by ring,
    show (72 - (i : ℝ) + (73 - i - (72 - i)) * v) / 144 = 1 / 2 - (i - v) / 144 by ring]
  ring

theorem termCnt_p : termCnt N α Q ((RT.p i w).expand kc) v =
    N * (1 + kc.aP) - F ((i - v) / 144) - F (1 / 2 - (i - v) / 144) := by
  simp only [termCnt_eq, cntSum, RT.expand, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rw [show ((i : ℝ) + (i - 1 - i) * v) / 144 = (i - v) / 144 by ring,
    show (72 - (i : ℝ) + (73 - i - (72 - i)) * v) / 144 = 1 / 2 - (i - v) / 144 by ring]
  ring

theorem termCnt_p2 : termCnt N α Q ((RT.p2 i w).expand kc) v =
    N * (1 + kc.pJ) - F ((i - v) / 144) - F (1 / 2 - (i - v) / 144) := by
  simp only [termCnt_eq, cntSum, RT.expand, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rw [show ((i : ℝ) + (i - 1 - i) * v) / 144 = (i - v) / 144 by ring,
    show (72 - (i : ℝ) + (73 - i - (72 - i)) * v) / 144 = 1 / 2 - (i - v) / 144 by ring]
  ring

theorem termCnt_z : termCnt N α Q ((RT.z i w).expand kc) v =
    N * (1 + kc.zB + kc.zL) - kc.zC * F ((i - v) / 144) - kc.zB * F (1 / 2 - (i - v) / 144) -
      F (1 / 2 - 2 * ((i - v) / 144)) := by
  simp only [termCnt_eq, cntSum, RT.expand, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rw [show ((i : ℝ) + (i - 1 - i) * v) / 144 = (i - v) / 144 by ring,
    show (72 - (i : ℝ) + (73 - i - (72 - i)) * v) / 144 = 1 / 2 - (i - v) / 144 by ring,
    show (72 - 2 * (i : ℝ) + (74 - 2 * i - (72 - 2 * i)) * v) / 144 = 1 / 2 - 2 * ((i - v) / 144) by
      ring]
  ring

theorem termCnt_b : termCnt N α Q ((RT.b i w).expand kc) v =
    N * (1 + kc.aP) - 2 * F (i / 144) := by
  simp only [termCnt_eq, cntSum, RT.expand, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rw [show ((i : ℝ) + (i - i) * v) / 144 = i / 144 by ring]
  ring

theorem termCnt_c : termCnt N α Q ((RT.c i w).expand kc) v =
    N * kc.aP - 2 * F ((i / 2 : ℕ) / 144) := by
  simp only [termCnt_eq, cntSum, RT.expand, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have e : ((i : ℤ) / 2) = ((i / 2 : ℕ) : ℤ) := by omega
  push_cast
  rw [e, Int.cast_natCast, sub_self, zero_mul, add_zero]
  ring

theorem termCnt_g (j : ℕ) (l : ℤ) : termCnt N α Q ((RT.g i j l w).expand kc) v =
    F ((j + l * v) / 144 + 2 * ((i - v) / 144)) - F ((i - v) / 144) - F ((j + l * v) / 144) := by
  simp only [termCnt_eq, cntSum, RT.expand, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rw [show (2 * (i : ℝ) + j + (2 * i + j + l - 2 - (2 * i + j)) * v) / 144 =
      (j + l * v) / 144 + 2 * ((i - v) / 144) by ring,
    show ((i : ℝ) + (i - 1 - i) * v) / 144 = (i - v) / 144 by ring,
    show ((j : ℝ) + (j + l - j) * v) / 144 = (j + l * v) / 144 by ring]
  ring

end Forms

/-- The loss of a term per unit weight, in counts: `1` for growth (cyclic growth lemma), `2`
for `z` (shift geometry), `0` otherwise. -/
def RT.lossN : RT → ℝ
  | RT.g .. => 1
  | RT.z .. => 2
  | _ => 0

/-- The last-layer charge of a link term per unit weight, in counts. -/
noncomputable def RT.chargeCnt (N : ℕ) (α : ℤ) (QK : ℝ → ℝ) : RT → ℝ
  | RT.b i _ => cntR N α QK ((i : ℝ) / 72)
  | RT.c i _ => cntR N α QK (((i / 2 : ℕ) : ℝ) / 72) + cntR N α QK ((i : ℝ) / 72)
  | _ => 0

namespace LayerHyp

variable {N : ℕ} {α τ : ℤ} {Q QK : ℝ → ℝ} {c s : ℕ}

theorem Nr_pos (h : LayerHyp N α τ Q QK c s) : (0 : ℝ) < N := by exact_mod_cast h.hN

theorem cnt_upper (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (x : ℝ) :
    ((absUpper N α Q x).card : ℝ) = N - cntR N α Q x := by
  have := card_absLevel_add_absUpper N α Q x
  unfold cntR
  have : ((absLevel N α Q x).card : ℝ) + (absUpper N α Q x).card = N := by exact_mod_cast this
  linarith

/-- The geometry bounds in real form, with `f = N F(x)`, `h₁ = N(1 - F(1/2 - x))`,
`h₂ = N(1 - F(1/2 - 2x))` (`N F = cntR N α Q`). -/
theorem geoR (h : LayerHyp N α τ Q QK c s) {x : ℝ} (hx : 0 ≤ x) :
    let f := cntR N α Q x
    let h1 := (N : ℝ) - cntR N α Q (1 / 2 - x)
    let h2 := (N : ℝ) - cntR N α Q (1 / 2 - 2 * x)
    (2 * τ ≤ N → f ≤ 2 * h1) ∧ (4 * τ ≤ N → 2 * f ≤ 3 * h1) ∧
    (2 * τ ≤ N → f ≤ h1 + (N - 2 * τ)) ∧ (3 * τ ≤ N → N ≤ 4 * τ → f ≤ h1 + (4 * τ - N)) ∧
    (3 * τ ≤ N → N ≤ 4 * τ → 9 * f ≤ 4 * h2 + 6 * h1 + 4 * (ShiftGeom.geoD N α τ : ℝ) + 4) ∧
    (2 * τ ≤ N → N ≤ 4 * τ → 3 * τ ≤ N ∨ True →
      4 * f ≤ 2 * h2 + 2 * h1 + 2 * (ShiftGeom.geoD N α τ : ℝ) + 2 * max 0 ((N : ℝ) - 3 * τ) + 2) ∧
    (2 * τ ≤ N → N ≤ 3 * τ → ∀ M : ℤ, (N : ℤ) = 2 * M →
      4 * f ≤ h2 + 4 * h1 + 2 * max 0 ((τ : ℝ) - α) + 2 * max 0 ((α : ℝ) + 3 * M - 5 * τ) + 2) ∧
    (N ≤ 2 * τ → 3 * f ≤ h2 + 3 * h1 + 2 * max 0 ((α : ℝ) + τ - N) + 2) := by
  intro f h1 h2
  have g := shiftGeom_of_price (N := N) (α := α) h.heven h.hsub h.hT hx
  have e1 := cnt_upper N α Q (1 / 2 - x)
  have e2 := cnt_upper N α Q (1 / 2 - 2 * x)
  have ef : ((absLevel N α Q x).card : ℝ) = f := rfl
  have hτ := h.hτ0.le
  refine ⟨fun h2' => ?_, fun h4 => ?_, fun h2' => ?_, fun h3 h4 => ?_, fun h3 h4 => ?_,
    fun h2' h4 _ => ?_, fun h2' h3 M hM => ?_, fun h2' => ?_⟩
  · have := g.half hτ h2'
    have : ((absLevel N α Q x).card : ℝ) ≤ 2 * (absUpper N α Q (1 / 2 - x)).card := by
      exact_mod_cast this
    linarith
  · have := g.twoThirds hτ h4
    have : 2 * ((absLevel N α Q x).card : ℝ) ≤ 3 * (absUpper N α Q (1 / 2 - x)).card := by
      exact_mod_cast this
    linarith
  · have := g.matching_one hτ h2'
    have : ((absLevel N α Q x).card : ℝ) ≤ (absUpper N α Q (1 / 2 - x)).card + (N - 2 * τ) := by
      exact_mod_cast this
    linarith
  · have := g.matching_two hτ h3 h4
    have : ((absLevel N α Q x).card : ℝ) ≤ (absUpper N α Q (1 / 2 - x)).card + (4 * τ - N) := by
      exact_mod_cast this
    linarith
  · have := g.eq2a hτ h3 h4
    have : 9 * ((absLevel N α Q x).card : ℝ) ≤ 4 * (absUpper N α Q (1 / 2 - 2 * x)).card +
        6 * (absUpper N α Q (1 / 2 - x)).card + 4 * (ShiftGeom.geoD N α τ : ℝ) + 4 := by
      exact_mod_cast this
    linarith
  · have := g.eq2b hτ h2' h4
    have : 4 * ((absLevel N α Q x).card : ℝ) ≤ 2 * (absUpper N α Q (1 / 2 - 2 * x)).card +
        2 * (absUpper N α Q (1 / 2 - x)).card + 2 * (ShiftGeom.geoD N α τ : ℝ) +
        2 * max 0 ((N : ℝ) - 3 * τ) + 2 := by
      exact_mod_cast this
    linarith
  · have := g.eq3 hτ hM h2' h3
    have : 4 * ((absLevel N α Q x).card : ℝ) ≤ (absUpper N α Q (1 / 2 - 2 * x)).card +
        4 * (absUpper N α Q (1 / 2 - x)).card + 2 * max 0 ((τ : ℝ) - α) +
        2 * max 0 ((α : ℝ) + 3 * M - 5 * τ) + 2 := by
      exact_mod_cast this
    linarith
  · have := g.eq4 hτ h2' h.hτ1 h.hα2
    have : 3 * ((absLevel N α Q x).card : ℝ) ≤ (absUpper N α Q (1 / 2 - 2 * x)).card +
        3 * (absUpper N α Q (1 / 2 - x)).card + 2 * max 0 ((α : ℝ) + τ - N) + 2 := by
      exact_mod_cast this
    linarith

theorem cntR_le (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (x : ℝ) : cntR N α Q x ≤ N := by
  unfold cntR; exact_mod_cast card_absLevel_le N α Q x

theorem cntR_nonneg (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (x : ℝ) : 0 ≤ cntR N α Q x := by
  unfold cntR; positivity

theorem two_tau_le (h : LayerHyp N α τ Q QK c s) (hτ : (τ : ℝ) ≤ N / 2) : 2 * τ ≤ (N : ℤ) := by
  have : (2 : ℝ) * τ ≤ N := by linarith
  exact_mod_cast this

/-- The matching bound `f ≤ h₁ + a₊ N` whenever `2τ ≤ N`. -/
theorem p_bound (h : LayerHyp N α τ Q QK c s) {x : ℝ} (hx : 0 ≤ x) (h2 : 2 * τ ≤ (N : ℤ)) :
    cntR N α Q x ≤ (N - cntR N α Q (1 / 2 - x)) + (aPlus : ℝ) * N := by
  obtain ⟨_, hB, hC, hD, -⟩ := h.geoR hx
  have hNr := h.Nr_pos
  have hf := cntR_le N α Q x
  have hP : (aPlus : ℝ) = 341787 / 1000000 := by norm_num [aPlus]
  rw [hP]
  rcases le_or_gt (4 * τ) (N : ℤ) with h4 | h4
  · have := hB h4; linarith
  · rcases le_or_gt (3 * τ) (N : ℤ) with h3 | h3
    · have := hD h3 h4.le
      have : (3 : ℝ) * τ ≤ N := by exact_mod_cast h3
      linarith
    · have := hC h2
      have : (N : ℝ) < 3 * τ := by exact_mod_cast h3
      linarith

/-- The right cuts of the cases `0..6` are at most `1/2`. -/
theorem cutR_real (c : ℕ) (hc : c ≤ 6) : (cutR c : ℝ) ≤ 1 / 2 := by
  interval_cases c <;> norm_num [cutR]

theorem cutR_le_half (h : LayerHyp N α τ Q QK c s) (hc : c ≤ 6) : 2 * τ ≤ (N : ℤ) := by
  have := h.hcaseR
  have h1 := cutR_real c hc
  have hN := h.Nr_pos
  apply h.two_tau_le
  nlinarith

/-- The loss constant `L₀` covers the geometry defect `geoD/N` (cases `1..4`). -/
theorem geoD_le (h : LayerHyp N α τ Q QK c s) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    (ShiftGeom.geoD N α τ : ℝ) ≤ (zLc c s : ℝ) * N := by
  have hL := h.hcaseL
  have hR := h.hcaseR
  have haP := h.haP
  have haM := h.haM
  have hα2 : (2 : ℝ) * α ≤ N := by exact_mod_cast h.hα2
  have hlow := h.hlowT
  simp only [aPlus, aMinus] at haP haM
  push_cast at haP haM
  unfold ShiftGeom.geoD
  push_cast
  rw [abs_eq_max_neg]
  interval_cases c
  all_goals simp only [cutL, cutR, zLc] at hL hR ⊢
  all_goals push_cast at hL hR ⊢
  · simp only [max_def]; split_ifs <;> linarith
  · simp only [max_def]; split_ifs <;> linarith
  · simp only [max_def]; split_ifs <;> linarith
  · by_cases hs : s < 4
    · have hτα : (τ : ℝ) < α := by exact_mod_cast hlow hs
      rw [ite_eq_left hs]; push_cast
      simp only [max_def]; split_ifs <;> linarith
    · rw [ite_eq_right hs]; push_cast
      simp only [max_def]; split_ifs <;> linarith

theorem eq3_loss (h : LayerHyp N α τ Q QK 5 s) {M : ℤ} (hM : (N : ℤ) = 2 * M) :
    2 * max 0 ((τ : ℝ) - α) + 2 * max 0 ((α : ℝ) + 3 * M - 5 * τ) ≤ (zLc 5 s : ℝ) * N := by
  have hL := h.hcaseL
  have hR := h.hcaseR
  have haP := h.haP
  have haM := h.haM
  have hMr : (N : ℝ) = 2 * M := by exact_mod_cast hM
  simp only [aPlus, aMinus, cutL, cutR, zLc] at haP haM hL hR ⊢
  push_cast at haP haM hL hR ⊢
  simp only [max_def]; split_ifs <;> linarith

theorem eq4_loss (h : LayerHyp N α τ Q QK 7 s) :
    2 * max 0 ((α : ℝ) + τ - N) ≤ (zLc 7 s : ℝ) * N := by
  have hR := h.hcaseR
  have haP := h.haP
  have haM := h.haM
  simp only [aPlus, aMinus, cutR, zLc] at haP haM hR ⊢
  push_cast at haP haM hR ⊢
  simp only [max_def]; split_ifs <;> linarith

/-- **Semantics of one admissible term**: for every `v ∈ [0, 1]` its count form is at
least `-(loss) - (last-layer charge)`. -/
theorem term_ge (h : LayerHyp N α τ Q QK c s) (hc : c ≤ 7) {low : Bool} {t : RT}
    (ht : RT.adm c s low t = true) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    -t.lossN - t.chargeCnt N α QK ≤ termCnt N α Q (t.expand (caseConsts c s)) v := by
  have hNr := h.Nr_pos
  cases t with
  | g i j l w =>
    simp only [RT.adm, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨-, hi1⟩, hij⟩, hl1⟩, hs1⟩, hs2⟩ := ht
    rw [termCnt_g]
    simp only [RT.lossN, RT.chargeCnt]
    have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hl' : (i : ℝ) - 1 ≤ j + l := by exact_mod_cast hl1
    have hs1' : 2 * (i : ℝ) + j ≤ 18 * s := by exact_mod_cast hs1
    have hs2' : 2 * (i : ℝ) + j + l - 2 ≤ 18 * s := by exact_mod_cast hs2
    obtain ⟨X, hX1, hX2, hXs⟩ := h.hsec
    have := h.hgrowth ((i - v) / 144) ((j + l * v) / 144) (by
        apply div_nonneg _ (by norm_num); linarith)
      (by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        nlinarith)
      ⟨X, hX1, hX2, by
        refine le_trans ?_ hXs
        nlinarith⟩
    linarith
  | n i w =>
    simp only [RT.adm, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨-, hi1⟩, -⟩, hs⟩ := ht
    rw [termCnt_n]
    simp only [RT.lossN, RT.chargeCnt]
    have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hx : 0 ≤ ((i : ℝ) - v) / 144 := by apply div_nonneg _ (by norm_num); linarith
    have h2 : 2 * τ ≤ (N : ℤ) := by have := h.hlowT hs; have := h.hα2; omega
    have := (h.geoR hx).1 h2
    linarith
  | n2 i w =>
    simp only [RT.adm, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨-, hi1⟩, -⟩, hc7⟩ := ht
    rw [termCnt_n2]
    simp only [RT.lossN, RT.chargeCnt]
    have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hx : 0 ≤ ((i : ℝ) - v) / 144 := by apply div_nonneg _ (by norm_num); linarith
    have h2 := h.cutR_le_half (by omega)
    have hg := h.geoR hx
    by_cases hc0 : c = 0
    · subst hc0
      have hR := h.hcaseR
      simp only [cutR] at hR; push_cast at hR
      have h4 : 4 * τ ≤ (N : ℤ) := by
        have : (4 : ℝ) * τ ≤ N := by linarith
        exact_mod_cast this
      have := hg.2.1 h4
      simp only [caseConsts, if_true]
      push_cast
      linarith
    · have := hg.1 h2
      simp only [caseConsts, hc0, if_false]
      push_cast
      linarith
  | p i w =>
    simp only [RT.adm, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨-, hi1⟩, -⟩, hc7⟩ := ht
    rw [termCnt_p]
    simp only [RT.lossN, RT.chargeCnt, caseConsts]
    have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hx : 0 ≤ ((i : ℝ) - v) / 144 := by apply div_nonneg _ (by norm_num); linarith
    have := h.p_bound hx (h.cutR_le_half (by omega))
    linarith
  | p2 i w =>
    simp only [RT.adm, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨-, hi1⟩, -⟩, hc⟩ := ht
    rw [termCnt_p2]
    simp only [RT.lossN, RT.chargeCnt, caseConsts]
    have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hx : 0 ≤ ((i : ℝ) - v) / 144 := by apply div_nonneg _ (by norm_num); linarith
    have hg := h.geoR hx
    have hL := h.hcaseL
    have hR := h.hcaseR
    rcases hc with (rfl | rfl) | rfl
    · simp only [cutL, cutR, pJc] at hL hR ⊢; push_cast at hL hR ⊢
      have h3 : 3 * τ ≤ (N : ℤ) := by
        have : (3 : ℝ) * τ ≤ N := by linarith
        exact_mod_cast this
      have h4 : (N : ℤ) ≤ 4 * τ := by
        have : (N : ℝ) ≤ 4 * τ := by linarith
        exact_mod_cast this
      have := hg.2.2.2.1 h3 h4
      linarith
    · simp only [cutL, cutR, pJc] at hL hR ⊢; push_cast at hL hR ⊢
      have h3 : 3 * τ ≤ (N : ℤ) := by
        have : (3 : ℝ) * τ ≤ N := by linarith
        exact_mod_cast this
      have h4 : (N : ℤ) ≤ 4 * τ := by
        have : (N : ℝ) ≤ 4 * τ := by linarith
        exact_mod_cast this
      have := hg.2.2.2.1 h3 h4
      linarith
    · simp only [cutL, cutR, pJc] at hL hR ⊢; push_cast at hL hR ⊢
      have h2 : 2 * τ ≤ (N : ℤ) := by
        have : (2 : ℝ) * τ ≤ N := by linarith
        exact_mod_cast this
      have := hg.2.2.1 h2
      linarith
  | z i w =>
    simp only [RT.adm, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨-, hi1⟩, -⟩, hc⟩ := ht
    rw [termCnt_z]
    simp only [RT.lossN, RT.chargeCnt, caseConsts]
    have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hx : 0 ≤ ((i : ℝ) - v) / 144 := by apply div_nonneg _ (by norm_num); linarith
    have hg := h.geoR hx
    have hL := h.hcaseL
    have hR := h.hcaseR
    rcases hc with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
    · have hD := h.geoD_le le_rfl (by norm_num)
      simp only [cutL, cutR, zBc, zCc] at hL hR ⊢; push_cast at hL hR ⊢
      have h3 : 3 * τ ≤ (N : ℤ) := by
        have : (3 : ℝ) * τ ≤ N := by linarith
        exact_mod_cast this
      have h4 : (N : ℤ) ≤ 4 * τ := by
        have : (N : ℝ) ≤ 4 * τ := by linarith
        exact_mod_cast this
      have := hg.2.2.2.2.1 h3 h4
      linarith
    · have hD := h.geoD_le (by norm_num) (by norm_num)
      simp only [cutL, cutR, zBc, zCc] at hL hR ⊢; push_cast at hL hR ⊢
      have h3 : 3 * τ ≤ (N : ℤ) := by
        have : (3 : ℝ) * τ ≤ N := by linarith
        exact_mod_cast this
      have h4 : (N : ℤ) ≤ 4 * τ := by
        have : (N : ℝ) ≤ 4 * τ := by linarith
        exact_mod_cast this
      have := hg.2.2.2.2.1 h3 h4
      linarith
    · have hD := h.geoD_le (by norm_num) (by norm_num)
      simp only [cutL, cutR, zBc, zCc] at hL hR ⊢; push_cast at hL hR ⊢
      have h3 : 3 * τ ≤ (N : ℤ) := by
        have : (3 : ℝ) * τ ≤ N := by linarith
        exact_mod_cast this
      have h4 : (N : ℤ) ≤ 4 * τ := by
        have : (N : ℝ) ≤ 4 * τ := by linarith
        exact_mod_cast this
      have := hg.2.2.2.2.1 h3 h4
      linarith
    · have hD := h.geoD_le (by norm_num) (by norm_num)
      simp only [cutL, cutR, zBc, zCc] at hL hR ⊢; push_cast at hL hR ⊢
      have h2 : 2 * τ ≤ (N : ℤ) := by
        have : (2 : ℝ) * τ ≤ N := by linarith
        exact_mod_cast this
      have h4 : (N : ℤ) ≤ 4 * τ := by
        have : (N : ℝ) ≤ 4 * τ := by linarith
        exact_mod_cast this
      have h3 : max 0 ((N : ℝ) - 3 * τ) = 0 := max_eq_left (by linarith)
      have := hg.2.2.2.2.2.1 h2 h4 (Or.inr trivial)
      rw [h3] at this
      linarith
    · obtain ⟨M, hM⟩ := h.hNeven
      have hD := h.eq3_loss hM
      simp only [cutL, cutR, zBc, zCc] at hL hR ⊢; push_cast at hL hR ⊢
      have h2 : 2 * τ ≤ (N : ℤ) := by
        have : (2 : ℝ) * τ ≤ N := by linarith
        exact_mod_cast this
      have h3 : (N : ℤ) ≤ 3 * τ := by
        have : (N : ℝ) ≤ 3 * τ := by linarith
        exact_mod_cast this
      have := hg.2.2.2.2.2.2.1 h2 h3 M hM
      linarith
    · have hD := h.eq4_loss
      simp only [cutL, cutR, zBc, zCc] at hL hR ⊢; push_cast at hL hR ⊢
      have h2 : (N : ℤ) ≤ 2 * τ := by
        have : (N : ℝ) ≤ 2 * τ := by linarith
        exact_mod_cast this
      have := hg.2.2.2.2.2.2.2 h2
      linarith
  | b i w =>
    rw [termCnt_b]
    simp only [RT.lossN, RT.chargeCnt, caseConsts]
    obtain ⟨M, hM⟩ := h.hNeven
    obtain ⟨A, hA⟩ := h.hαeven
    have := lastLayer_one (Qr := Q) (QK := QK) h.hα0 (by have := h.hα2; omega) (M + A)
      (by omega) h.hdouble ((i : ℝ) / 144)
    have e : 2 * ((i : ℝ) / 144) = i / 72 := by ring
    rw [e] at this
    have hr : 2 * cntR N α Q ((i : ℝ) / 144) ≤ N + α + cntR N α QK ((i : ℝ) / 72) := by
      unfold cntR; exact_mod_cast this
    have := h.haP
    linarith
  | c i w =>
    simp only [RT.adm, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨-, -⟩, hev⟩, -⟩, -⟩ := ht
    rw [termCnt_c]
    simp only [RT.lossN, RT.chargeCnt, caseConsts]
    obtain ⟨M, hM⟩ := h.hNeven
    obtain ⟨A, hA⟩ := h.hαeven
    have := lastLayer_two (Qr := Q) (QK := QK) h.hα0 (by have := h.hα2; omega) (M + A)
      (by omega) ⟨A, by omega⟩ h.hdouble h.heven h.hsub (((i / 2 : ℕ) : ℝ) / 144)
    have hi2 : ((i / 2 : ℕ) : ℝ) * 2 = i := by
      have : (i / 2) * 2 = i := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hev)
      exact_mod_cast this
    have e1 : 2 * (((i / 2 : ℕ) : ℝ) / 144) = ((i / 2 : ℕ) : ℝ) / 72 := by ring
    have e2 : 4 * (((i / 2 : ℕ) : ℝ) / 144) = (i : ℝ) / 72 := by rw [← hi2]; ring
    rw [e1, e2] at this
    have hr : 2 * cntR N α Q (((i / 2 : ℕ) : ℝ) / 144) ≤
        α + cntR N α QK (((i / 2 : ℕ) : ℝ) / 72) + cntR N α QK ((i : ℝ) / 72) := by
      unfold cntR; exact_mod_cast this
    have := h.haP
    linarith

end LayerHyp

end Selector
