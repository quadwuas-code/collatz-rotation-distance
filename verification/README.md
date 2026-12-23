# Verification record for Theorem 1.1

The reference run on 23 December 2026 used the sources in `Rotation92-Lean.zip`. Its SHA-256 was `cf50174320901cef4cf40146e0986802b1c8fd129e1ce8a1e701497438d6da3d`. The [receipt checksums](SHA256SUMS.txt) cover eight outputs and configuration files from that run. The [reproduction guide](../lean/README.md) explains how to prepare the toolchain, rebuild and replay the proof.

## Statement

[Lean's statement and axiom report](Rotation92.txt) records the main bound on the number of odd inputs of an ordinary positive cycle with least period. The three [exported declarations](../lean/proof/Rotation92.lean) are

* `End92.ordinary_rotation92`, the explicit inequality.
* `End92.certified_target92`, a check against a separately defined target.
* `End92.ordinary_first_hits92`, an equivalent formulation in terms of ordinary first odd times.

The main proof applies `End92.rotation92_of_effective` to the imported `Theorems.schmidt_subspace_effective`. A [separate test](../lean/VerifyST.lean) checks the number field statement against an independently written type. Its [output](VerifyST.txt) and the three exported roots report only `propext`, `Classical.choice` and `Quot.sound`.

## Recorded checks

| Stage | Result |
| --- | --- |
| [Lean 4.36.0 build](modules.txt) | 604 arithmetic modules and 67 application or test modules, followed by the separate type check |
| [Lean4export 3.1.0](export.json) | Three roots and their dependencies in one uncompressed stream of 1,187,648,275 bytes |
| [Nanoda](nanoda.txt) | 112,180 declarations checked with no errors under the [three-axiom configuration](strict.json) |
| [Con-leche](con-leche.txt) | 108,905 declarations accepted in verified mode |

Both checkers processed the same uncompressed stream. Its SHA-256 was `57694134e9c38f1eb38701e3383023583e5716f646444769c3af861a793b439c`. The totals overlap and reflect different counting conventions. Nanoda's displayed underscores suppress proof bodies in the printed report. The checker received the full export.

The run used [pinned Windows binaries and an installed Mathlib cache](run.json). Mathlib-only imports used a fresh header snapshot. After a disk-space interruption at module 220, the driver verified the checkpoint digests and resumed on a different drive. All 67 application or test modules used ordinary compilation. The proof export, compiled objects and external caches can be regenerated with the [driver](../lean/verify.py) and [replay script](../lean/replay.py). The ZIP distributes source only.

## Limits

The build trusts the installed dependencies and environment. The separately compiled boundary examples in [V12Edges.lean](../lean/proof/V12Edges.lean) are outside the three export roots. The logarithmic inversion and enumeration in Corollaries 1.2 and 1.3 are prose deductions. The checks do not evaluate the exposition, historical priority or the interpretation of the definitions.
