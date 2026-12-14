import Submission.Selector.PriceTerms

/-!
# Rows and links on one layer (E6/E8)

* `row_ge`: an admissible row (`rowOK`) has count form at least
  `-(rowLoss) - (rowCharge) + (extra)`, with `rowLoss ≤ 2` (`rowLoss_le`) and no charge for
  rows without link tags (`rowCharge_eq_zero`).
* `rowCharge_le`: the charge of a low link row is at most `ρ N Z_K + N · excess`, where
  `N Z_K = ∑ w_j F_K(j/72)` (in counts) and `excess` is the exact rational of `PriceCert`
  (boost.md: "Denote by `u_j` the total coefficient charged to `F_K(j/m)` ...").
* `cntSum_highExtra`: the threshold terms of a high row count `∑ w_j F_r(j/72)`.
-/

namespace Selector

open Finset

/-- Total loss of a row, in counts. -/
noncomputable def rowLoss (row : List RT) : ℝ := (row.map fun t => (t.wt : ℝ) * t.lossN).sum

/-- Total last-layer charge of a row, in counts. -/
noncomputable def rowCharge (N : ℕ) (α : ℤ) (QK : ℝ → ℝ) (row : List RT) : ℝ :=
  (row.map fun t => (t.wt : ℝ) * t.chargeCnt N α QK).sum

theorem RT.wt_nonneg (t : RT) : (0 : ℝ) ≤ t.wt := by
  unfold RT.wt; push_cast; positivity

theorem row_ge {N : ℕ} {α τ : ℤ} {Q QK : ℝ → ℝ} {c s : ℕ} (h : LayerHyp N α τ Q QK c s)
    (hc : c ≤ 7) {low : Bool} {row : List RT} (hok : rowOK c s low row = true) (extra : Inds)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    -rowLoss row - rowCharge N α QK row + cntSum N α Q extra v ≤
      termCnt N α Q (rowExpand (caseConsts c s) row extra) v := by
  rw [termCnt_rowExpand]
  unfold rowOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  have hall := hok.1
  suffices hs : -rowLoss row - rowCharge N α QK row ≤
      (row.map fun t => (t.wt : ℝ) * termCnt N α Q (t.expand (caseConsts c s)) v).sum by linarith
  clear hok
  induction row with
  | nil => simp [rowLoss, rowCharge]
  | cons t row ih =>
    simp only [rowLoss, rowCharge, List.map_cons, List.sum_cons] at ih ⊢
    have ht := h.term_ge hc (hall t List.mem_cons_self) hv0 hv1
    have := mul_le_mul_of_nonneg_left ht t.wt_nonneg
    have := ih (fun t' ht' => hall t' (List.mem_cons_of_mem _ ht'))
    nlinarith

theorem RT.lossN_le (t : RT) : t.lossN ≤ 2 := by
  cases t <;> simp [RT.lossN] <;> norm_num

theorem RT.lossN_nonneg (t : RT) : 0 ≤ t.lossN := by
  cases t <;> simp [RT.lossN]

theorem rowLoss_le {c s : ℕ} {low : Bool} {row : List RT} (hok : rowOK c s low row = true) :
    rowLoss row ≤ 2 := by
  unfold rowOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hw : ((row.map RT.w).sum : ℝ) ≤ 10 ^ 10 := by exact_mod_cast hok.2
  have key : ∀ l : List RT, rowLoss l ≤ 2 * ((l.map RT.w).sum : ℝ) / 10 ^ 10 := by
    intro l
    induction l with
    | nil => simp [rowLoss]
    | cons t l ih =>
      simp only [rowLoss, List.map_cons, List.sum_cons] at ih ⊢
      rw [Nat.cast_add]
      have h1 := RT.lossN_le t
      have h0 := RT.lossN_nonneg t
      have hwt : (t.wt : ℝ) = (t.w : ℝ) / 10 ^ 10 := by unfold RT.wt; push_cast; ring
      have hw0 : (0 : ℝ) ≤ t.w := Nat.cast_nonneg _
      rw [hwt]
      have : (t.w : ℝ) / 10 ^ 10 * t.lossN ≤ 2 * (t.w : ℝ) / 10 ^ 10 := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        nlinarith
      linarith
  have := key row
  have : 2 * ((row.map RT.w).sum : ℝ) / 10 ^ 10 ≤ 2 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  linarith

theorem rowCharge_eq_zero {N : ℕ} {α : ℤ} {QK : ℝ → ℝ} {c s : ℕ} {row : List RT}
    (hok : rowOK c s false row = true) : rowCharge N α QK row = 0 := by
  unfold rowOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  have hall := hok.1
  clear hok
  induction row with
  | nil => simp [rowCharge]
  | cons t row ih =>
    simp only [rowCharge, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih (fun t' ht' => hall t' (List.mem_cons_of_mem _ ht'))]
    have ht := hall t List.mem_cons_self
    cases t <;> simp_all [RT.adm, RT.chargeCnt]

/-! ### Regrouping the charges by index -/

theorem weightAt_cons (e : ℕ × ℚ) (l : List (ℕ × ℚ)) (j : ℕ) :
    weightAt (e :: l) j = (if e.1 = j then e.2 else 0) + weightAt l j := by
  unfold weightAt
  by_cases h : e.1 = j
  · simp [List.filter_cons, h]
  · simp [List.filter_cons, h]

theorem list_range_sum (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem regroup (l : List (ℕ × ℚ)) (g : ℕ → ℝ) (hl : ∀ e ∈ l, e.1 < 73) :
    (l.map fun e => (e.2 : ℝ) * g e.1).sum = ∑ j ∈ Finset.range 73, (weightAt l j : ℝ) * g j := by
  induction l with
  | nil => simp [weightAt]
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))]
    simp only [weightAt_cons]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    have he := hl e List.mem_cons_self
    rw [Finset.sum_eq_single e.1]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hn; exact absurd (Finset.mem_range.mpr he) hn

/-- The charge of a row, regrouped as `∑_j u_j F_K(j/72)` with `u = row.flatMap charge`. -/
theorem rowCharge_eq (N : ℕ) (α : ℤ) (QK : ℝ → ℝ) (row : List RT) :
    rowCharge N α QK row =
      ((row.flatMap RT.charge).map fun e => (e.2 : ℝ) * cntR N α QK ((e.1 : ℝ) / 72)).sum := by
  induction row with
  | nil => simp [rowCharge]
  | cons t row ih =>
    simp only [rowCharge, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append] at ih ⊢
    rw [ih]
    congr 1
    cases t <;> simp [RT.charge, RT.chargeCnt, RT.wt, RT.w] <;> ring

theorem charge_idx {c s : ℕ} {row : List RT} (hok : rowOK c s true row = true) :
    ∀ e ∈ row.flatMap RT.charge, e.1 < 73 := by
  unfold rowOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  intro e he
  rw [List.mem_flatMap] at he
  obtain ⟨t, ht, he⟩ := he
  have hadm := hok.1 t ht
  cases t with
  | b i w =>
    simp only [RT.charge, List.mem_singleton] at he
    subst he
    simp only [RT.adm, Bool.and_eq_true, decide_eq_true_eq] at hadm
    simp only; omega
  | c i w =>
    simp only [RT.charge, List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [RT.adm, Bool.and_eq_true, decide_eq_true_eq] at hadm
    rcases he with rfl | rfl <;> simp only <;> omega
  | _ => simp [RT.charge] at he

/-- **The excess bound** for a low link row. -/
theorem rowCharge_le {N : ℕ} {α : ℤ} {QK : ℝ → ℝ} {c s : ℕ} {row : List RT}
    (hok : rowOK c s true row = true) (pairs : List (ℕ × ℕ)) (hp : ∀ e ∈ pairs, e.1 ≤ 72)
    {ρ : ℚ} (hρ : 0 ≤ ρ) :
    rowCharge N α QK row ≤
      ρ * (pairs.map fun e => ((e.2 : ℝ) / 10 ^ 10) * cntR N α QK ((e.1 : ℝ) / 72)).sum +
        N * excess row pairs ρ := by
  set g : ℕ → ℝ := fun j => cntR N α QK ((j : ℝ) / 72)
  set W : List (ℕ × ℚ) := pairs.map fun e => (e.1, (e.2 : ℚ) / 10 ^ 10)
  have hW : (pairs.map fun e => ((e.2 : ℝ) / 10 ^ 10) * cntR N α QK ((e.1 : ℝ) / 72)).sum =
      (W.map fun e => (e.2 : ℝ) * g e.1).sum := by
    simp only [W, g, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    simp
  have hWi : ∀ e ∈ W, e.1 < 73 := by
    intro e he
    simp only [W, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    have := hp e' he'
    simp; omega
  rw [rowCharge_eq, hW, regroup _ g (charge_idx hok), regroup _ g hWi]
  unfold excess
  simp only
  rw [list_range_sum]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hg0 : 0 ≤ g j := LayerHyp.cntR_nonneg N α QK _
  have hgN : g j ≤ N := LayerHyp.cntR_le N α QK _
  set u := (weightAt (row.flatMap RT.charge) j : ℝ)
  set w := (weightAt W j : ℝ)
  have hρr : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hm : u ≤ ρ * w + max 0 (u - ρ * w) := by
    have := le_max_right 0 (u - ρ * w); linarith
  have hm0 : 0 ≤ max 0 (u - ρ * w) := le_max_left _ _
  calc u * g j ≤ (ρ * w + max 0 (u - ρ * w)) * g j := mul_le_mul_of_nonneg_right hm hg0
    _ = ρ * (w * g j) + max 0 (u - ρ * w) * g j := by ring
    _ ≤ ρ * (w * g j) + N * max 0 (u - ρ * w) := by nlinarith

/-- The threshold terms of a high row count `∑ w_j F_r(j/72)`. -/
theorem cntSum_highExtra (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (pairs : List (ℕ × ℕ)) (v : ℝ) :
    cntSum N α Q (highExtra pairs) v =
      (pairs.map fun e => ((e.2 : ℝ) / 10 ^ 10) * cntR N α Q ((e.1 : ℝ) / 72)).sum := by
  induction pairs with
  | nil => simp [cntSum, highExtra]
  | cons e l ih =>
    simp only [cntSum, highExtra, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    congr 2
    congr 1
    ring

end Selector
