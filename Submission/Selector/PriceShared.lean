import Submission.Selector.PriceAssembly

/-!
# The shared 150-row parameters

`research/dft_path_review/shared.md` (second column of its table, and section 4):
`K = 10^10`, `D = 10^35 + 1`, `a* = 0.341786317079`, cutoff `θ = 0.125819741`,
`δ = 10^{-10}`, `ε = 10^{-12}`, rate `R = 0.0872116` (the checker asserts every row minimum
exceeds it), multipliers in `[1.653, 1.764]` (we only use `γ ≥ 1.6`), grid start
`.341786 < a < .341787`, `N ≥ 10^25`.

The per-site rate handed to `LayerBound` is
`ρ = R - 10⁻⁹ - 3/10²⁵ - ε/1.6`:
the notes prove `(1/N)∑ (e + (1-2x)Q/γ) > R - 10⁻⁹ - 3/N` for the modified prices
`Q = (1-ε)q + ε`, and `(1-2x)(Q - q)/γ ≥ -ε/γ ≥ -ε/1.6` on the grid.

`entropyStatement_shared` reduces `EntropyStatement` at these values to the single remaining
obligation `LayerBoundShared`. The final arithmetic
`θ ln 2 ≤ (1 - 2K/D)(ρ - 1/(1.6 K))` is checked here with `ln 2 < 0.6931471808`
(margin about `1.7·10⁻¹⁰`).
-/

namespace Selector

/-- The per-site rate `ρ = 0.0872116 - 10⁻⁹ - 3·10⁻²⁵ - 10⁻¹²/1.6` of the shared certificate. -/
noncomputable def sharedRate : ℝ := 0.0872116 - 1 / 10 ^ 9 - 3 / 10 ^ 25 - (1 / 10 ^ 12) / 1.6

/-- **The remaining obligation at the shared parameters**: boost.md eq. (2) with a common
multiplier `γ ≥ 1.6`, grid size `N ≥ 10^25`, start `a ∈ [.341786, .341787]`, Lipschitz
constant `λ < 10^10 = 1/δ`, rate `sharedRate`. This is what the 150 rows of
`check_shared.py` (with the cyclic growth lemma, the shift geometry and the link chain)
are meant to prove. -/
def LayerBoundShared : Prop :=
  LayerBound (10 ^ 10) (10 ^ 25) 0.341786 0.341787 (10 ^ 10) 1.6 sharedRate

theorem gridSize_shared : gridSize (10 ^ 10) (10 ^ 35 + 1) = 10 ^ 25 := by
  unfold gridSize; norm_num

/-- The final arithmetic of shared.md section 4. -/
theorem shared_final :
    (0.125819741 : ℝ) * Real.log 2 ≤
      (1 - 2 * ((10 ^ 10 : ℕ) : ℝ) / ((10 ^ 35 + 1 : ℕ) : ℝ)) *
        (sharedRate - 1 / (((10 ^ 10 : ℕ) : ℝ) * 1.6)) := by
  have h := Real.log_two_lt_d9
  have h0 : (0 : ℝ) < 0.125819741 := by norm_num
  calc (0.125819741 : ℝ) * Real.log 2 ≤ 0.125819741 * 0.6931471808 :=
        mul_le_mul_of_nonneg_left h.le h0.le
    _ ≤ _ := by unfold sharedRate; norm_num

/-- **`EntropyStatement` at the shared 150-row parameters**, from `LayerBoundShared`. -/
theorem entropyStatement_shared (h : LayerBoundShared) :
    EntropyStatement (10 ^ 10) (10 ^ 35 + 1) 0.341786317079 0.125819741 (1 / 10 ^ 10) := by
  have hlam : (1 : ℝ) / (1 / 10 ^ 10) = 10 ^ 10 := by norm_num
  refine entropyStatement_of_layerBound (Nmin := 10 ^ 25) (aLo := 0.341786) (aHi := 0.341787)
    (γmin := 1.6) (ρ := sharedRate) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [gridSize_shared]) (by norm_num)
    (by norm_num) (by norm_num) shared_final ?_
  rw [hlam]
  exact h

/-! ### The exact row minimum

The repository's own checker logic (`check_shared.py`, run with `python3 -I` through a driver
that only collects the minimum) gives the exact smallest row estimate
`R* = 1514736778535144157651743944163 / 17368507392000000000000000000000 ≈ 0.0872116840179852`,
larger than the rounded `RATE = 0.0872116`. With `R*` the same assembly supports the cutoff
`θ = 0.12581986` (the supremum is `≈ 0.1258198625`). This changes the obligation only through
the rate `ρ*`. -/

/-- The exact row minimum of the 150 shared rows. -/
noncomputable def sharedRowMin : ℝ :=
  1514736778535144157651743944163 / 17368507392000000000000000000000

/-- `ρ* = R* - 10⁻⁹ - 3·10⁻²⁵ - 10⁻¹²/1.6`. -/
noncomputable def sharedRateExact : ℝ :=
  sharedRowMin - 1 / 10 ^ 9 - 3 / 10 ^ 25 - (1 / 10 ^ 12) / 1.6

/-- The obligation at the exact row minimum. -/
def LayerBoundSharedExact : Prop :=
  LayerBound (10 ^ 10) (10 ^ 25) 0.341786 0.341787 (10 ^ 10) 1.6 sharedRateExact

theorem shared_final_exact :
    (0.12581986 : ℝ) * Real.log 2 ≤
      (1 - 2 * ((10 ^ 10 : ℕ) : ℝ) / ((10 ^ 35 + 1 : ℕ) : ℝ)) *
        (sharedRateExact - 1 / (((10 ^ 10 : ℕ) : ℝ) * 1.6)) := by
  have h := Real.log_two_lt_d9
  calc (0.12581986 : ℝ) * Real.log 2 ≤ 0.12581986 * 0.6931471808 :=
        mul_le_mul_of_nonneg_left h.le (by norm_num)
    _ ≤ _ := by unfold sharedRateExact sharedRowMin; norm_num

/-- **`EntropyStatement` with the larger cutoff `0.12581986`**, from the obligation at the
exact row minimum. -/
theorem entropyStatement_shared_exact (h : LayerBoundSharedExact) :
    EntropyStatement (10 ^ 10) (10 ^ 35 + 1) 0.341786317079 0.12581986 (1 / 10 ^ 10) := by
  have hlam : (1 : ℝ) / (1 / 10 ^ 10) = 10 ^ 10 := by norm_num
  refine entropyStatement_of_layerBound (Nmin := 10 ^ 25) (aLo := 0.341786) (aHi := 0.341787)
    (γmin := 1.6) (ρ := sharedRateExact) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [gridSize_shared])
    (by norm_num) (by norm_num) (by norm_num) shared_final_exact ?_
  rw [hlam]
  exact h

end Selector
