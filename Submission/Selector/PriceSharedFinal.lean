import Submission.Selector.PriceShared
import Submission.Selector.PriceFinal
import Submission.Selector.PriceData.All

/-!
# `LayerBoundSharedExact` and `EntropyStatement` at the cutoff `0.12581986`

The 150-row certificate (data in `PriceData/`, every row and tariff knot checked by
`decide +kernel`) has the exact rate `certRate = R**`, the row minimum with each link's excess
paid exactly
(`R** = 1514736777582677623251743944163 / 17368507392000000000000000000000`, about
`R* - 5.5·10⁻¹¹`, so above the `R* - 10⁻⁹` allowed by `sharedRateExact`).
`layerBound_of_cert` with `ε = 10⁻¹⁵ = λmax/Nmin` gives `layerBoundSharedExact`, and
`entropyStatement_shared_final` is the resulting `EntropyStatement`.
-/

namespace Selector

/-- The checked shift cases. -/
def caseDOf : ℕ → CaseD
  | 0 => caseD0
  | 1 => caseD1
  | 2 => caseD2
  | 3 => caseD3
  | 4 => caseD4
  | 5 => caseD5
  | 6 => caseD6
  | _ => caseD7

theorem certCases : ∀ c ≤ 7, ∃ d, checkCase tarOf c d certRate = true := by
  intro c hc
  interval_cases c
  exacts [⟨_, caseD0_ok⟩, ⟨_, caseD1_ok⟩, ⟨_, caseD2_ok⟩, ⟨_, caseD3_ok⟩, ⟨_, caseD4_ok⟩,
    ⟨_, caseD5_ok⟩, ⟨_, caseD6_ok⟩, ⟨_, caseD7_ok⟩]

theorem certCommon : ∃ r5 r6 r7, checkCommon tarOf r5 r6 r7 certRate = true :=
  ⟨_, _, _, common_ok⟩

/-- The certificate at the shared parameters, for any rate below `certRate - 10⁻¹⁵`. -/
theorem layerBound_shared_of_lt {ρ : ℝ} (hρ : ρ ≤ (certRate : ℝ) - 1 / 10 ^ 15) :
    LayerBound (10 ^ 10) (10 ^ 25) 0.341786 0.341787 (10 ^ 10) 1.6 ρ := by
  have h := layerBound_of_cert (K := 10 ^ 10) (Nmin := 10 ^ 25) (lamMax := 10 ^ 10)
    (γmin := 1.6) (ρ := ρ) (ε := 1 / 10 ^ 15) tarOf tarOf_cases certRate certCases certCommon
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have : (1 / 10 ^ 15 : ℝ) / (1653 / 1000) + 2 / ((10 ^ 25 : ℕ) : ℝ) < 1 / 10 ^ 15 := by
          norm_num
        linarith)
  have e1 : ((aMinus : ℚ) : ℝ) = 0.341786 := by norm_num [aMinus]
  have e2 : ((aPlus : ℚ) : ℝ) = 0.341787 := by norm_num [aPlus]
  rw [e1, e2] at h
  exact h

/-- **The layer bound at the exact row minimum** (`LayerBoundSharedExact`). -/
theorem layerBoundSharedExact : LayerBoundSharedExact := by
  apply layerBound_shared_of_lt
  unfold sharedRateExact sharedRowMin certRate
  norm_num

/-- **`EntropyStatement` with the cutoff `0.12581986`.** -/
theorem entropyStatement_shared_final :
    EntropyStatement (10 ^ 10) (10 ^ 35 + 1) 0.341786317079 0.12581986 (1 / 10 ^ 10) :=
  entropyStatement_shared_exact layerBoundSharedExact

end Selector
