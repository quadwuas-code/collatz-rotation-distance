# Rotation distance of Collatz cycles

**Lean 4 proof of Theorem 1.1** in *An Explicit Lower Bound for the Rotation Distance of Collatz Cycles* by [Sami Gashi](https://orcid.org/0009-0001-8811-0399), Independent Researcher.

[Download v1.0](https://github.com/quadwuas-code/collatz-rotation-distance/releases/tag/v1.0) · [Read the theorem](lean/proof/Rotation92.lean) · [Reproduce the checks](lean/README.md) · [Inspect the verification record](verification/README.md)

## The result

In a positive Collatz cycle, record how many divisions by two follow each odd input before the next odd input. Read this list around the cycle. Write $a$ for the number of odd inputs in its least period and $d(j)$ for the number of positions that change when the list is rotated by $j$ places.

For every integer $s \ge 1$ and every $0 < j < a$,

$$
d(j) \le s \quad\Longrightarrow\quad a \le 2^{2^{2^{92s}}}.
$$

There is no restriction on the order of the rotation, the positions of the changes or their sizes. The theorem leaves open whether any nontrivial positive cycle exists. The paper separately derives a lower bound for the minimum rotation distance and effective finiteness for each fixed cap.

## Check the download

Choose **Rotation92-Lean.zip** on the [v1.0 release page](https://github.com/quadwuas-code/collatz-rotation-distance/releases/tag/v1.0). Page 18 of the paper identifies this specific ZIP. GitHub also offers snapshots of the entire repository, which have different checksums.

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

## Attribution

Sami Gashi directed the work, contributed mathematical ideas, chose proof strategies, challenged arguments, revised the proof and manuscript, and checked the full argument. OpenAI tools were used extensively in the mathematical development, Lean code, testing, literature review and writing. The kernel checks are computational evidence. No external human peer review is claimed.

The paper discusses Armstrong's [rotation-distance question](https://github.com/stgoa/collatz/blob/07a0b5f833b023ce847e7eae05e54e1b0eabada7/areas/cycles/questions/rotation-distance-growth.md) and the [related qualitative finiteness proposal](https://github.com/stgoa/collatz/pull/317). The [earlier five- and six-mismatch paper](https://hexagonmath.org/2612.05621v1) has a [separate proof release](https://github.com/quadwuas-code/collatz-rotation-bounds/releases/tag/v1.0).

See [CITATION.cff](CITATION.cff) for software citation details. The original proof code, scripts and software documentation are offered under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) and the [upstream attribution](lean/abc-lean/ATTRIBUTION.md) for third-party materials. The manuscript is separate.
