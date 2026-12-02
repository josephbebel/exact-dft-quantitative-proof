import Submission.AdaptiveEnvelopeLocalKernel
import Submission.AdaptiveNative.AdaptiveRootFreeKernelRAM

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

theorem rootFreeKernel_tight :
    AdaptiveEnvelope.RootFreeKernel (AdaptiveEnvelope.coverRate (6717/1000 : ℝ) (by norm_num)) :=
  AdaptiveDFT.AdaptiveRootFreeKernelRAM.can

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((168 : ℝ) / 25) * Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  obtain ⟨planner, solve, W, hprogram, hwork, _⟩ :=
    AdaptiveEnvelope.dft_of_root_free_walsh_tight rootFreeKernel_tight
  exact ⟨planner, solve, W, hprogram, hwork⟩

#print axioms rootFreeKernel_tight
#print axioms Race.bound
