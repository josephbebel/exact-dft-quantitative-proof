import Submission.Selector.PriceMean
import Submission.Selector.PriceCert

/-!
# From a checked row to a layer bound, and the chain of multipliers (E8)

* `SiteBound γ lo hi e R`: the per-site inequality `R ≤ e_k + (1-2k/n)(x/144)/γ - S(x)` on the
  price range `[lo, hi]` (knot units), for all `n ≥ 1`, `k ≤ n`. It follows from a checked row
  (`siteBound_of_check`) and, by affinity in `1/γ`, from checks at two multipliers
  (`siteBound_of_two`).
* `row_mean`: a site bound plus a lower bound `M` on the count form of the term for every
  `v ∈ [0, 1]` gives `N R + M ≤ ∑_X (e_k + (1-2k/n) Q/γ)`.
* `termCnt_rowExpand`: the count form of a row is the weighted sum of its terms' count forms
  plus the extra (high-row threshold) indicators.
-/

namespace Selector

open Finset

/-- The per-site inequality of a row at multiplier `γ` on the price range `[lo, hi]`. -/
def SiteBound (γ : ℝ) (lo hi : ℕ) (e : ℚ × Inds) (R : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k ≤ n, ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ hi →
    R ≤ orderEntropy n k + (1 - 2 * (k : ℝ) / n) * (x / 144 / γ) - Sreal e x

theorem siteBound_of_check {g : ℕ} {tar : List ℚ} (htar : TariffTable ((g : ℚ) / 1000) tar)
    {lo hi : ℕ} (hhi : hi ≤ 144) {e : ℚ × Inds} {R : ℚ} (hc : checkRow tar lo hi e R = true) :
    SiteBound ((g : ℝ) / 1000) lo hi e R := by
  intro n hn k hk x h1 h2
  have := checkRow_sound htar hhi hc hn hk h1 h2
  push_cast at this
  exact this

/-- **Affinity in `1/γ`**: checks at `γ₀ ≤ γ₁` give the site bound at every `γ ∈ [γ₀, γ₁]`. -/
theorem siteBound_of_two {γ₀ γ₁ γ : ℝ} (h0 : 0 < γ₀) (hγ0 : γ₀ ≤ γ) (hγ1 : γ ≤ γ₁) {lo hi : ℕ}
    {e : ℚ × Inds} {R : ℝ} (hA : SiteBound γ₀ lo hi e R) (hB : SiteBound γ₁ lo hi e R) :
    SiteBound γ lo hi e R := by
  intro n hn k hk x h1 h2
  have hA' := hA n hn k hk x h1 h2
  have hB' := hB n hn k hk x h1 h2
  have hγ : 0 < γ := lt_of_lt_of_le h0 hγ0
  have u0 : 1 / γ ≤ 1 / γ₀ := one_div_le_one_div_of_le h0 hγ0
  have u1 : 1 / γ₁ ≤ 1 / γ := one_div_le_one_div_of_le hγ hγ1
  have e1 : ∀ g : ℝ, x / 144 / g = x / 144 * (1 / g) := fun g => by ring
  rw [e1] at hA' hB' ⊢
  set c := (1 - 2 * (k : ℝ) / n) * (x / 144)
  have r1 : (1 - 2 * (k : ℝ) / n) * (x / 144 * (1 / γ)) = c * (1 / γ) := by ring
  have r0 : (1 - 2 * (k : ℝ) / n) * (x / 144 * (1 / γ₀)) = c * (1 / γ₀) := by ring
  have r2 : (1 - 2 * (k : ℝ) / n) * (x / 144 * (1 / γ₁)) = c * (1 / γ₁) := by ring
  rw [r1]; rw [r0] at hA'; rw [r2] at hB'
  rcases le_total 0 c with hc | hc
  · nlinarith [mul_le_mul_of_nonneg_left u1 hc]
  · nlinarith [mul_le_mul_of_nonpos_left u0 hc]

/-- **Row mean.** -/
theorem row_mean {γ : ℝ} {lo hi : ℕ} {e : ℚ × Inds} {R : ℝ} (hs : SiteBound γ lo hi e R)
    {N : ℕ} {α : ℤ} {Q : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (k : ℤ → ℕ) (hk : ∀ X, k X ≤ n)
    (hrange : ∀ X ∈ Ico α (α + N), (lo : ℝ) ≤ 144 * Q ((X : ℝ) / N) ∧ 144 * Q ((X : ℝ) / N) ≤ hi)
    {M : ℝ} (hsem : ∀ v ∈ Set.Icc (0 : ℝ) 1, M ≤ termCnt N α Q e v) :
    N * R + M ≤ ∑ X ∈ Ico α (α + N),
      (orderEntropy n (k X) + (1 - 2 * (k X : ℝ) / n) * (Q ((X : ℝ) / N) / γ)) := by
  have hS := sum_Sreal_ge N α Q e hsem
  have hsite : ∀ X ∈ Ico α (α + N), R + Sreal e (144 * Q ((X : ℝ) / N)) ≤
      orderEntropy n (k X) + (1 - 2 * (k X : ℝ) / n) * (Q ((X : ℝ) / N) / γ) := by
    intro X hX
    have := hs n hn (k X) (hk X) _ (hrange X hX).1 (hrange X hX).2
    have e1 : 144 * Q ((X : ℝ) / N) / 144 / γ = Q ((X : ℝ) / N) / γ := by ring
    rw [e1] at this
    linarith
  have hsum := Finset.sum_le_sum hsite
  rw [Finset.sum_add_distrib, Finset.sum_const, Int.card_Ico, nsmul_eq_mul,
    show α + (N : ℤ) - α = N by ring, Int.toNat_natCast] at hsum
  linarith

/-! ### Linearity of the count form -/

/-- The indicator part of the count form. -/
noncomputable def cntSum (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (l : Inds) (v : ℝ) : ℝ :=
  (l.map fun f => (f.1 : ℝ) * cntR N α Q ((f.2.1 + (f.2.2 - f.2.1) * v) / 144)).sum

theorem termCnt_eq (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (e : ℚ × Inds) (v : ℝ) :
    termCnt N α Q e v = N * (e.1 : ℝ) + cntSum N α Q e.2 v := rfl

theorem cntSum_append (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (l l' : Inds) (v : ℝ) :
    cntSum N α Q (l ++ l') v = cntSum N α Q l v + cntSum N α Q l' v := by
  simp [cntSum, List.map_append, List.sum_append]

theorem cntSum_scale (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (w : ℚ) (l : Inds) (v : ℝ) :
    cntSum N α Q (scaleInds w l) v = w * cntSum N α Q l v := by
  induction l with
  | nil => simp [cntSum, scaleInds]
  | cons f l ih =>
    simp only [cntSum, scaleInds, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

/-- **The count form of a row** is the weighted sum of its terms' count forms plus the extra
indicators. -/
theorem termCnt_rowExpand (N : ℕ) (α : ℤ) (Q : ℝ → ℝ) (kc : CaseConsts) (row : List RT)
    (extra : Inds) (v : ℝ) :
    termCnt N α Q (rowExpand kc row extra) v =
      (row.map fun t => (t.wt : ℝ) * termCnt N α Q (t.expand kc) v).sum + cntSum N α Q extra v := by
  induction row with
  | nil => simp [rowExpand, termCnt_eq]
  | cons t row ih =>
    have e : rowExpand kc (t :: row) extra =
        (t.wt * (t.expand kc).1 + (rowExpand kc row extra).1,
          scaleInds t.wt (t.expand kc).2 ++ (rowExpand kc row extra).2) := by
      simp [rowExpand, List.foldr_cons]
    rw [e, List.map_cons, List.sum_cons, termCnt_eq _ _ _ (RT.expand kc t)]
    rw [termCnt_eq] at ih ⊢
    rw [cntSum_append, cntSum_scale]
    push_cast
    linarith

end Selector
