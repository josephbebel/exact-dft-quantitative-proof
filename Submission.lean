import Submission.AdaptiveEnvelopeLocalKernel
import Submission.AdaptiveNative.OptimalCoefficientNumerics

/-! Specialization of the quantitative proof at the closest upper rational
to the limit coefficient under the verifier's 40-digit cap. Retains the
credited original RAM body and compiler. -/

/-!
# Uniform quantitative exact DFT

The adaptive construction is developed in Joseph Bebel's Fourier repository
with OpenAI Codex. It uses OpenAI's binary normalized Walsh template
(openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6, family 379)
and the RAM and all-length reduction by OpenAI.

Vladislav Kuznetsov (AnanasClassic), with OpenAI Codex, implemented the
template in the challenge RAM in bigospeedrun/verifier PR 223. The generic
compiler comes from PR 222 (c989bb57b9b141e80353e22df3e75709206b22e9).
The rate-to-DFT wrapper comes from Gigabyte0x1337's PR 220. Historical
notices and Apache-2.0 license text are in Submission/LegacyCredits.lean.
-/

open OAI.PowerSaving Filter Asymptotics
open AdaptiveDFT.OptimalCoefficientNumerics

open AdaptiveDFT.AdaptiveRootFreeKernelRAM (limitingCoefficient setup_lt_limitingCoefficient gap_of_lt)

/-- Every coefficient above the strict limit transfers to an all-length,
uniform exact DFT with the original repair-free Walsh native. -/
theorem dft_of_strict_limit {D : ℝ} (hD : limitingCoefficient < D) :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop] AdaptiveEnvelope.coverTime D ∧
      ∀ n : ℕ, 0 < n → (RAM.run planner n).val = AdaptiveEnvelope.order n := by
  obtain ⟨C, hC, hCD⟩ := exists_between hD
  have hSetup := setup_lt_limitingCoefficient.trans hC
  have hNonneg : 0 ≤ C := by linarith
  obtain ⟨planner, solve, W, hprogram, hwork, hroot⟩ :=
    AdaptiveEnvelope.dft_of_root_free_walsh_margins hNonneg
      (AdaptiveDFT.AdaptiveRootFreeKernelRAM.can_for C hSetup (gap_of_lt hC))
  exact ⟨planner, solve, W, hprogram, hwork D hCD, hroot⟩

theorem rootFreeKernel_optimal :
    AdaptiveEnvelope.RootFreeKernel
      (AdaptiveEnvelope.coverRate localCoefficient (by linarith [setup_lt])) :=
  AdaptiveDFT.AdaptiveRootFreeKernelRAM.can_for localCoefficient setup_lt gap

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((5210722708630210502952804499851418771201 : ℝ) /
            790042634436801239517618397987980435415) *
              Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  obtain ⟨planner, solve, W, hprogram, hwork, _⟩ :=
    AdaptiveEnvelope.dft_of_root_free_walsh_margins
      (C := localCoefficient) (by linarith [setup_lt]) rootFreeKernel_optimal
  exact ⟨planner, solve, W, hprogram, hwork upperCoefficient local_lt_upper⟩

#print axioms dft_of_strict_limit
#print axioms rootFreeKernel_optimal
#print axioms Race.bound
