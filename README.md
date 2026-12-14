# Uniform quantitative exact DFT

[Submission.lean](Submission.lean) exports `Race.bound`. It proves that
one fixed planner and solver in the exact scalar and index RAM model
compute the exact complex DFT at every positive length with work

$$
O\!\left(n\sqrt{\log n}\exp\!\left(C\sqrt{\log\log n}\right)\right),
$$

where the exact coefficient is

```text
519740048615551151960180308031282455145/239785618146674173253254217135855210226
```

The bound includes root selection, preparation, and execution. It is the
closest rational with at most 39 digits in numerator and denominator above
$C_\infty = (1+1/\sqrt2)/\sqrt{F_\infty}\approx 2.1675196895988649$, where
$F_\infty = 1/N - \log(17/8)/(2N^2)$ and $N = \log 3 - R$, with the certified
shared rate

```text
R = 1514736777582677623251743944163/17368507392000000000000000000000
```

`Cube.SelectorTarget.race_bound_above` proves the bound for every
coefficient $C > C_\infty$.

## Construction

The prefix-height cube of the previous certificate (three edge-ordered
subset-sum passes over the full Boolean cube of grade rows, with Fourier
endpoint transforms shared within runs) runs with an exact-mass selector:

- **Planner** (`Submission/Selector/Planner.lean`). Equal blocks with rational
  length shifts approaching $R/\log 2$ from below, so the capacity rises from
  $1/\log 3 - \log(17/8)/(2\log^2 3)$ to $F_\infty$.
- **Charged mask.** Interpolated weights cancel every heavy odd binomial type.
  The rank lemma comes from Lucas and Krawtchouk parity (`Selector/Rank`,
  `Lucas`, `Krawtchouk`). The RAM computes the weights by exact Gram
  elimination (`Selector/Solve*`, `Cube/Weight*`).
- **Surviving free volume,** grouped by binomial type (`Selector/Survivors`,
  `Cube/SurvivorWord`).
- **A 150-row price certificate** for the entropy statement: separation,
  cyclic sumset growth and shift geometry (`Selector/Price*`). It is checked
  in the kernel by `decide +kernel` (`Selector/PriceData`).

D, K, δ and ε are chosen from the gap $C - C_\infty$
(`Cube/SelectorTarget.lean`).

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
locally, each inside a 14 GiB, no-swap, 4-CPU limit: Lean in 28 minutes,
nanoda in 14 minutes, with peak memory 7.5 GB.

The manifest records the bound
`sqrtloglog:519740048615551151960180308031282455145/239785618146674173253254217135855210226`.
The 2.2076 certificate (verifier#241) is the parent commit.
[Earlier certificate](https://github.com/josephbebel/exact-dft-quantitative-proof/tree/0278c3536b4539ef4b26e63a371c6041b5479c61)
· [Verifier discussion](https://github.com/bigospeedrun/verifier/issues/237)

## Credits

Joseph Bebel with OpenAI Codex and Anthropic Claude assistance.

The proof uses OpenAI's binary Walsh template, scalar and index RAM, and
all-length reduction. It reuses Vladislav Kuznetsov's exact-RAM compiler and
PR 223 infrastructure, the generic compiler from PR 222 and Gigabyte0x1337's
rate-to-DFT wrapper from PR 220. The source retains the notices from those
contributions. [Historical notices](Submission/LegacyCredits.lean)
