import Submission.Cube.SelectorTarget
import Submission.Selector.PriceSharedFinal

set_option autoImplicit false

/-! # The selector DFT bound, unconditional

`Cube.SelectorTarget.race_bound_of_gt` and `race_bound_q` take the price certificate data
`PriceCertData` as a hypothesis. The kernel-checked 150-row certificate
(`Selector.PriceData`, `Selector.certCases`, `Selector.certCommon`, `Selector.tarOf_cases`)
discharges it, at the exact rate `certRate = rateR`. -/

namespace Cube.SelectorTarget

theorem rateR_eq_certRate : rateR = Selector.certRate := rfl

/-- The price certificate data hold. -/
theorem priceCertData : PriceCertData :=
  ⟨Selector.tarOf, Selector.tarOf_cases, by
    rw [rateR_eq_certRate]; exact Selector.certCases, by
    rw [rateR_eq_certRate]; exact Selector.certCommon⟩

/-- **The DFT bound at every coefficient above the certified limit**
`C_lim = (1 + 1/√2)/√F_lim ≈ 2.1675196895988649`. -/
theorem race_bound_above (C : ℝ) (hC : C_lim < C) :
    ∃ order solve W, OAI.PowerSaving.DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log n) *
          Real.exp (C * Real.sqrt (Real.log (Real.log n)))) :=
  race_bound_of_gt priceCertData C hC

/-- The bound at `qLim`, the closest rational above `C_lim` with numerator and denominator below
`10^40` (both have 39 digits). -/
theorem race_bound_final :
    ∃ order solve W, OAI.PowerSaving.DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log n) *
          Real.exp ((519740048615551151960180308031282455145 /
            239785618146674173253254217135855210226 : ℝ) *
            Real.sqrt (Real.log (Real.log n)))) :=
  race_bound_q priceCertData

end Cube.SelectorTarget
