# Uniform quantitative exact DFT

[Submission.lean](Submission.lean) exports `Race.bound`. It proves that
one fixed planner and solver in the exact scalar and index RAM model
compute the exact complex DFT at every positive length with work

$$
O\!\left(n\sqrt{\log n}\exp\!\left(\frac{168}{25}\sqrt{\log\log n}\right)\right).
$$

The bound includes root selection, preparation and execution. The proof
implements the repair-free linear-cover Walsh recursion and uses the
pinned all-length compiler. The natural-valued cost bound is uniform in
input length.

## Build and check

Use Lean 4.34.1 and the Mathlib revision in `lake-manifest.json`.

```sh
lake exe cache get
lake build +Submission
```

The build prints the axioms of `Race.bound`. The local audit found
`propext`, `Classical.choice` and `Quot.sound`. Comparator matched the
theorem against a separately generated target based on
`UniformFourier233.lean`. The Lean and nanoda kernels both accepted the
proof locally.

The generated challenge SHA-256 was
`515cb34729c1eb462cb76430afb0a9ab53acc4e961f1e187f2c2fdc596f31c7c`.
The manifest records the requested coefficient. The maintainer verification
and quantitative ranking decision are tracked in the verifier discussion.
[Issue #237](https://github.com/bigospeedrun/verifier/issues/237)

## Credits

Joseph Bebel with OpenAI Codex assistance. The proof uses OpenAI's binary
Walsh template, scalar and index RAM, and all-length reduction. It
reuses Vladislav Kuznetsov's exact-RAM compiler and PR 223
infrastructure, the generic compiler from PR 222 and Gigabyte0x1337's
rate-to-DFT wrapper from PR 220. The source retains the notices from
those contributions. [Historical notices](Submission/LegacyCredits.lean)
