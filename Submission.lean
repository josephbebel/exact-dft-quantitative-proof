import Submission.Cube.SelectorFinal

/-! Specialization of the quantitative proof at the closest 39-digit upper rational to the
selector cube coefficient C_lim = (1 + 1/sqrt 2)/sqrt F_lim = 2.1675196895988649..., where
F_lim = 1/N - ln(17/8)/(2N^2) and N = ln 3 - R** for the certified rate R** of the shared
150-row price certificate. `Cube.SelectorTarget.race_bound_above` proves the bound for every
coefficient above C_lim. Retains the credited original RAM body and compiler. -/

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

/-!
## The 2.2076 cube construction

The coefficient comes from the full Boolean cube of grade rows with m = k^(1/2-o(1)) queries,
three edge-ordered subset-sum passes in the prefix-height edge order (exactly one rising path in
every Boolean interval, O(sqrt m) runs per vertex on average), and Fourier endpoint transforms
shared within runs. Mathematics and Lean formalization by Joseph Bebel with OpenAI Codex and
Anthropic Claude assistance (Submission/Cube, Submission/Multiscale), on top of the credited
leader tree above.
-/

/-!
## The 2.1675 selector construction

The prefix-height cube above, with an exact-mass planner (equal blocks, length shift
sigma = R**/ln 2), an interpolated charged mask that cancels every heavy odd binomial type
(rank lemma via Lucas and Krawtchouk parity, weights computed on the RAM by exact
Gram elimination), surviving free volume grouped by type, and a 150-row price certificate
(separation, cyclic sumset growth, shift geometry; kernel-checked with `decide +kernel`).
Mathematics by Joseph Bebel with OpenAI Codex (research/dft_path_review,
research/integer_path_review); Lean formalization by Joseph Bebel with Anthropic Claude
(Submission/Selector, Submission/Cube/Selector*, Submission/Cube/*Weight*), on top of the
credited trees above.
-/

open OAI.PowerSaving Filter Asymptotics

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((519740048615551151960180308031282455145 : ℝ) /
            239785618146674173253254217135855210226) *
              Real.sqrt (Real.log (Real.log (n : ℝ))))) :=
  Cube.SelectorTarget.race_bound_final

#print axioms Race.bound
