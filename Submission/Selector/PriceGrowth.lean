import Submission.Selector.PriceSublevel
import Submission.Selector.PriceAssembly

/-!
# Sublevel growth for the modified prices (entropy.md, eq. (3))

For a layer `r`, put `Q = (1-ε) q_r + ε` and let `cnt(s)` be the number of grid points
`a + j/N` (`0 ≤ j < N`) with `Q < s`, so `F(s) = cnt(s)/N`. If `0 ≤ s ≤ t`, some grid point
has `Q ≥ t + 2s` (i.e. `t + 2s ≤ P`), and `(1-ε)λ/N ≤ 2ε`, then
\[ \mathrm{cnt}(t) + \mathrm{cnt}(s) \le \mathrm{cnt}(t+2s) + 1, \]
i.e. `F(t+2s) ≥ F(t) + F(s) - 1/N`. The three prices pay two excess offsets `ε`, which cover one
lattice step of cost `λ/N` (entropy.md: "the three prices together pay two excess offsets
`ε` and shifting by one lattice step costs at most `λ/N`").
-/

namespace Selector

open Finset

/-- The modified price `Q = (1-ε) q + ε`. -/
def modPrice (ε : ℝ) (q : ℝ → ℝ) (y : ℝ) : ℝ := (1 - ε) * q y + ε

/-- The strict sublevel `{0 ≤ j < N : Q(a + j/N) < s}` as a set of integer indices. -/
noncomputable def gridSublevel (N : ℕ) (a : ℝ) (Q : ℝ → ℝ) (s : ℝ) : Finset ℤ :=
  (Ico (0 : ℤ) N).filter fun j => Q (a + (j : ℝ) / N) < s

theorem mem_gridSublevel {N : ℕ} {a : ℝ} {Q : ℝ → ℝ} {s : ℝ} {j : ℤ} :
    j ∈ gridSublevel N a Q s ↔ (0 ≤ j ∧ j < N) ∧ Q (a + (j : ℝ) / N) < s := by
  simp [gridSublevel]

/-- **Eq. (3) of entropy.md** in counting form. -/
theorem gridSublevel_growth {K N : ℕ} {a lam ε : ℝ} {q : ℕ → ℝ → ℝ} (hax : PriceAxioms K lam q)
    (hN : 0 < N) (hε1 : ε ≤ 1) (hlip : (1 - ε) * lam / N ≤ 2 * ε) (r : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hP : ∃ j : ℤ, 0 ≤ j ∧ j < N ∧ t + 2 * s ≤ modPrice ε (q r) (a + (j : ℝ) / N)) :
    (gridSublevel N a (modPrice ε (q r)) t).card + (gridSublevel N a (modPrice ε (q r)) s).card
      ≤ (gridSublevel N a (modPrice ε (q r)) (t + 2 * s)).card + 1 := by
  set Q := modPrice ε (q r)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  apply sublevel_growth (N := N)
  · intro j hj
    rw [mem_gridSublevel] at hj ⊢
    exact ⟨hj.1, lt_of_lt_of_le hj.2 hst⟩
  · intro j hj
    rw [mem_gridSublevel] at hj ⊢
    exact ⟨hj.1, by linarith [hj.2]⟩
  · intro j hj; exact (mem_gridSublevel.mp hj).1
  · obtain ⟨j, h0, h1, h2⟩ := hP
    exact ⟨j, h0, h1, fun h => by have := (mem_gridSublevel.mp h).2; linarith⟩
  · intro b hb x hx x' hx' e he0 he1 h0 h1
    rw [mem_gridSublevel] at hb hx hx' ⊢
    refine ⟨⟨h0, h1⟩, ?_⟩
    set gb := a + (b : ℝ) / N
    set gx := a + (x : ℝ) / N
    set gx' := a + (x' : ℝ) / N
    have hpt : a + ((b + x - x' + e : ℤ) : ℝ) / N = (gb + (gx + -gx')) + (e : ℝ) / N := by
      simp only [gb, gx, gx']; push_cast; field_simp; ring
    rw [hpt]
    have hl := hax.lipschitz r ((gb + (gx + -gx')) + (e : ℝ) / N) (gb + (gx + -gx'))
    rw [add_sub_cancel_left, abs_div, Nat.abs_cast] at hl
    have he : |(e : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> [linarith [show (0 : ℝ) ≤ e by exact_mod_cast he0];
        exact_mod_cast he1]
    have hl' : lam * (|(e : ℝ)| / N) ≤ lam / N := by
      have := hax.lipschitz r 1 0
      have hlam0 : 0 ≤ lam := by
        have h1 := hax.le_abs r 1; have h2 := hax.nonneg r 1; simp at h1; linarith
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith) hNr.le
    have hsub1 := hax.subadd r gb (gx + -gx')
    have hsub2 := hax.subadd r gx (-gx')
    rw [hax.even] at hsub2
    have hq : q r ((gb + (gx + -gx')) + (e : ℝ) / N) ≤ q r gb + q r gx + q r gx' + lam / N := by
      have := (abs_le.mp hl).2
      linarith
    have hb' := hb.2; have hx'' := hx.2; have hx''' := hx'.2
    simp only [Q, modPrice] at hb' hx'' hx''' ⊢
    have h1ε : 0 ≤ 1 - ε := by linarith
    have := mul_le_mul_of_nonneg_left hq h1ε
    have e2 : (1 - ε) * (lam / N) = (1 - ε) * lam / N := by ring
    nlinarith

end Selector
