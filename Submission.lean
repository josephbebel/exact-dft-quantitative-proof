import Submission.Cube.SelectorFinal

/-! `Race.bound` at the closest rational above the selector coefficient
C_lim = (1 + 1/sqrt 2)/sqrt F_lim = 2.1675196895988649... whose numerator and denominator have at
most 39 digits. Here F_lim = 1/N - ln(17/8)/(2N^2) and N = ln 3 - R**, where R** is the rate
certified by the 150-row shared price certificate. `Cube.SelectorTarget.race_bound_above` proves
the bound for every coefficient C > C_lim; `Cube.SelectorTarget.C_lim_lt_qLim` proves that the
rational below exceeds C_lim. -/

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

The prefix-height cube above, with an exact-mass planner (equal blocks, rational length
shifts approaching R**/ln 2 from below), an interpolated charged mask that cancels every heavy odd binomial type
(rank lemma via Lucas and Krawtchouk parity, weights computed on the RAM by exact
Gram elimination), surviving free volume grouped by type, and a 150-row price certificate
(separation, cyclic sumset growth, shift geometry; kernel-checked with `decide +kernel`).
Mathematics by Joseph Bebel with OpenAI Codex; Lean formalization by Joseph Bebel with Anthropic Claude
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
