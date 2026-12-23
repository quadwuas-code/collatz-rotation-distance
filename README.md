# Rotation distance of Collatz cycles

**Lean 4 proof of Theorem 1.1** in [*An Explicit Lower Bound for the Rotation Distance of Collatz Cycles*](https://hexagonmath.org/2612.06731v1) by [Sami Gashi](https://orcid.org/0009-0001-8811-0399), Independent Researcher.

[Paper PDF](https://hexagonmath.org/pdf/2612.06731v1) · [Proof archive · Zenodo](https://doi.org/10.5281/zenodo.25580691) · [GitHub release v1.0](https://github.com/quadwuas-code/collatz-rotation-distance/releases/tag/v1.0)

## The result

In a positive Collatz cycle, record how many divisions by two follow each odd input before the next odd input. Read this list around the cycle. Write $a$ for the number of odd inputs in its least period and $d(j)$ for the number of positions that change when the list is rotated by $j$ places.

For every integer $s \ge 1$ and every $0 < j < a$,

$$
d(j) \le s \quad\Longrightarrow\quad a \le 2^{2^{2^{92s}}}.
$$

The [formal statement](lean/proof/Rotation92.lean#L11-L19) allows any rotation order and any sizes of the changes. The existence of nontrivial positive cycles remains open.

## Connection to Armstrong’s questions

Santiago Armstrong’s notebook writes $m$ for the least odd-only period and $\rho(w)$ for the minimum rotation distance of the valuation word. These correspond to $a$ and $d_{\min}$ in the paper. On [page 2](https://hexagonmath.org/pdf/2612.06731v1#page=2), the paper derives two consequences in prose.

- **[Rotation-distance growth](https://github.com/stgoa/collatz/blob/07a0b5f833b023ce847e7eae05e54e1b0eabada7/areas/cycles/questions/rotation-distance-growth.md).** For $a>2$, Corollary 1.2 gives $d_{\min}\ge \log_2(\log_2(\log_2 a))/92$.
- **[Finite exceptions](https://github.com/stgoa/collatz/blob/07a0b5f833b023ce847e7eae05e54e1b0eabada7/areas/cycles/questions/rotation-distance-finite-exceptions.md).** For each fixed nonnegative integer $s$, Corollary 1.3 shows that only finitely many positive cycles up to rotation admit a proper shift with at most $s$ mismatches. It gives an algorithm to enumerate them.

[Section 1.2](https://hexagonmath.org/pdf/2612.06731v1#page=3) discusses the substantial overlap with the [earlier qualitative proposal by `ph4segl3dak`](https://github.com/stgoa/collatz/pull/317) and explains how the bound becomes explicit. The [earlier paper on exactly five or six mismatches](https://hexagonmath.org/2612.05621v1) gives smaller bounds for those two cases and has a [separate proof release](https://github.com/quadwuas-code/collatz-rotation-bounds/releases/tag/v1.0).

## Check the download

Choose **Rotation92-Lean.zip** on the [v1.0 release page](https://github.com/quadwuas-code/collatz-rotation-distance/releases/tag/v1.0) or in the [Zenodo archive](https://doi.org/10.5281/zenodo.25580691). Page 18 of the paper identifies this specific ZIP. GitHub also offers snapshots of the entire repository, which have different checksums.

```text
SHA-256  cf50174320901cef4cf40146e0986802b1c8fd129e1ce8a1e701497438d6da3d
```

Extract the ZIP into an empty folder. From that folder, check the file inventory and import graph using Python 3.14 or later.

```sh
python -I -B -X utf8 verify.py
```

In a Git checkout, run the same command from `lean/`. Keep all generated files outside that folder. To rebuild the proof and replay its dependencies with Nanoda and Con-leche, follow the [toolchain and library instructions](lean/README.md#offline-use). The full check requires separately installed dependencies.

## Where to start

| Question | File |
| --- | --- |
| What is the ordinary Collatz step? | [Statement.lean](lean/proof/Collatz/Statement.lean) |
| How are odd inputs, halving counts and rotations defined? | [Target92.lean](lean/proof/Target92.lean) |
| What are the three exported declarations? | [Rotation92.lean](lean/proof/Rotation92.lean) |
| Which arithmetic theorem is used? | [Subspace.lean](lean/abc-lean/src/Theorems/Subspace.lean) |
| What were the checker results? | [Verification record](verification/README.md) |

## How to cite

**Preprint.** Sami Gashi (2026). [*An Explicit Lower Bound for the Rotation Distance of Collatz Cycles*](https://hexagonmath.org/2612.06731v1). Hexagon 2612.06731v1.

**Software.** Gashi, S. (2026). *An Explicit Lower Bound for the Rotation Distance of Collatz Cycles — Lean proof supplement* (Version 1.0) [Computer software]. Zenodo. [10.5281/zenodo.25580691](https://doi.org/10.5281/zenodo.25580691)

## Attribution

Sami Gashi directed the work, contributed mathematical ideas, chose proof strategies, challenged arguments, revised the proof and manuscript, and checked the full argument. OpenAI tools were used extensively in the mathematical development, Lean code, testing, literature review and writing. The kernel checks are computational evidence. No external human peer review is claimed.

See [CITATION.cff](CITATION.cff) for software citation details. The original proof code, scripts and software documentation are offered under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) and the [upstream attribution](lean/abc-lean/ATTRIBUTION.md) for third-party materials. The manuscript is separate.
