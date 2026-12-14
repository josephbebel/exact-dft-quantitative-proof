import Submission.Selector.PriceAssembly

/-!
# The common lattice shift

entropy.md ("Dual problem and lattice"): "For a maximizing point `t_* ∈ G` of `q_K`, take
`T = ⌊N t_*/2⌋/N`. The rounding distance to `t_*/2` is at most `1/(2N)`, so
`Q_r(T) ≥ (1-ε)(1/2 - λ/(2N)) + ε ≥ 1/2`." The shift is the same in every layer.

Here, for any price family satisfying `PriceAxioms` normalized by `q_K(t_*) = 1` at a grid
point `t_* = a + j/N`, we produce a lattice point `T` (`TN ∈ ℤ`) with `0 < T`, `2T ≤ t_*`,
`t_* - 2T ≤ 1/N` and `q_r(T) ≥ 1/2 - λ/(2N)` in every layer `r` (item E1 of
`notes/selector-price-plan.md`). The passage to `Q = (1-ε)q + ε` is immediate once `λ/N ≤ ε`.
-/

namespace Selector

theorem exists_common_shift {K N : ℕ} {a lam : ℝ} {q : ℕ → ℝ → ℝ} (hax : PriceAxioms K lam q)
    (hlam : 0 ≤ lam) (hN : 0 < N) (hm : ∃ m : ℤ, a * N = m) (ha : 2 ≤ a * N) {j : ℕ}
    (h1 : q K (a + (j : ℝ) / N) = 1) :
    ∃ T : ℝ, (∃ z : ℤ, T * N = z) ∧ 0 < T ∧ 2 * T ≤ a + (j : ℝ) / N ∧
      a + (j : ℝ) / N - 2 * T ≤ 1 / N ∧ ∀ r, 1 / 2 - lam / (2 * N) ≤ q r T := by
  obtain ⟨m, hm⟩ := hm
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set zs : ℤ := m + j with hzs
  have hts : (a + (j : ℝ) / N) * N = zs := by
    rw [hzs, add_mul, hm, div_mul_cancel₀ _ hNr.ne']; push_cast; ring
  set T : ℝ := ((zs / 2 : ℤ) : ℝ) / N with hT
  have hzs2 : (2 : ℤ) ≤ zs := by
    have : (2 : ℝ) ≤ zs := by
      rw [← hts, add_mul, div_mul_cancel₀ _ hNr.ne']; have : (0 : ℝ) ≤ j := by positivity
      linarith
    exact_mod_cast this
  have hTN : T * N = ((zs / 2 : ℤ) : ℝ) := by rw [hT, div_mul_cancel₀ _ hNr.ne']
  -- `2 T N ∈ {zs - 1, zs}`
  have hlo : (zs : ℝ) - 1 ≤ 2 * (T * N) := by
    rw [hTN]
    have : zs - 1 ≤ 2 * (zs / 2) := by omega
    exact_mod_cast this
  have hhi : 2 * (T * N) ≤ zs := by
    rw [hTN]
    have : 2 * (zs / 2) ≤ zs := by omega
    exact_mod_cast this
  have hpos : (1 : ℝ) ≤ T * N := by
    rw [hTN]
    have : 1 ≤ zs / 2 := by omega
    exact_mod_cast this
  have hT0 : 0 < T := by
    by_contra h; push Not at h
    have : T * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hNr.le
    linarith
  have h2T : 2 * T ≤ a + (j : ℝ) / N := by
    have : 2 * T * N ≤ (a + (j : ℝ) / N) * N := by rw [hts]; linarith
    exact le_of_mul_le_mul_right this hNr
  have hdist : a + (j : ℝ) / N - 2 * T ≤ 1 / N := by
    rw [le_div_iff₀ hNr, sub_mul, hts]; linarith
  refine ⟨T, ⟨zs / 2, hTN⟩, hT0, h2T, hdist, fun r => ?_⟩
  -- `q_r(T) ≥ q_0(T) ≥ q_K(2T)/2 ≥ (q_K(t_*) - λ/N)/2`
  have hlip := hax.lipschitz K (a + (j : ℝ) / N) (2 * T)
  rw [h1, abs_of_nonneg (show (0 : ℝ) ≤ a + (j : ℝ) / N - 2 * T by linarith)] at hlip
  have hd := hax.double T
  have hmono := hax.mono 0 r (Nat.zero_le r) T
  have h3 : lam * (a + (j : ℝ) / N - 2 * T) ≤ lam * (1 / N) :=
    mul_le_mul_of_nonneg_left hdist hlam
  have h4 := (abs_le.mp hlip).2
  have e : lam / (2 * N) = lam * (1 / N) / 2 := by field_simp
  rw [e]
  linarith

end Selector
