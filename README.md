# Uniform quantitative exact DFT

[Submission.lean](Submission.lean) exports `Race.bound`. It proves that
one fixed planner and solver in the exact scalar and index RAM model
compute the exact complex DFT at every positive length with work

$$
O\!\left(n\sqrt{\log n}\exp\!\left(C\sqrt{\log\log n}\right)\right),
$$

where the exact coefficient is

```text
5210722708630210502952804499851418771201/790042634436801239517618397987980435415
```

The bound includes root selection, preparation, and execution. The
repair-free Walsh program and all-length compiler are the same as in
the earlier $168/25$ proof. The new modules are cost and arithmetic
proofs. The theorem `dft_of_strict_limit` proves the all-length bound
for every fixed $C>2\sqrt{\log 3}(\sqrt3+\sqrt2)$.

## Build and check

Use Lean 4.34.1 and the Mathlib revision in `lake-manifest.json`.

```sh
lake exe cache get
lake build +Submission
```

The build prints the axioms of `Race.bound`. The allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`.

Comparator accepted the exact coefficient against a separately generated
challenge built from `UniformFourier233.lean`, the target the verifier
generates for the bound below. Lean and nanoda both accepted the proof
locally.

The coefficient is the closest rational above the limit
$2\sqrt{\log 3}(\sqrt3+\sqrt2)\approx 6.5954955865702$ with at most 40
digits in its numerator and denominator. The manifest records the bound
`sqrtloglog:5210722708630210502952804499851418771201/790042634436801239517618397987980435415`.
The earlier $168/25$ certificate is the parent commit.
[Earlier certificate](https://github.com/josephbebel/exact-dft-quantitative-proof/tree/0be052aa3dbf6a9f23a7694354d52d4c564945e7)
· [Verifier discussion](https://github.com/bigospeedrun/verifier/issues/237)

## Credits

Joseph Bebel with OpenAI Codex assistance. The proof uses OpenAI's binary
Walsh template, scalar and index RAM, and all-length reduction. It
reuses Vladislav Kuznetsov's exact-RAM compiler and PR 223
infrastructure, the generic compiler from PR 222 and Gigabyte0x1337's
rate-to-DFT wrapper from PR 220. The source retains the notices from
those contributions. [Historical notices](Submission/LegacyCredits.lean)
