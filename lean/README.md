# An Explicit Lower Bound for the Rotation Distance of Collatz Cycles

**Lean proof supplement** · Sami Gashi

## Statement and scope

Use the ordinary step on positive integers, dividing even inputs by two and
sending odd inputs to three times the input plus one. Suppose the orbit of
`n` has least positive period `k`. Count the odd inputs at times 0 through
`k−1` to obtain `a`. Starting at the first odd input, record the number
`e[i]` of halvings between each odd step and the next odd input. For every
integer shift `0 < j < a` and cap `s ≥ 1`, the theorem gives

```text
#{0 ≤ i < a | e[i] ≠ e[(i+j) mod a]} ≤ s   ⇒   a ≤ 2^(2^(2^(92*s))).
```

[Rotation92.lean](proof/Rotation92.lean) supplies three export roots.

* `End92.ordinary_rotation92` states the bound literally. See the original
  [ordinary step](proof/Collatz/Statement.lean) and the
  [odd count and halving counts](proof/Target92.lean).
* `End92.certified_target92` checks this proof against `End92.Target92`.
* `End92.ordinary_first_hits92` uses the equivalent
  [first-hit definition](proof/V12Target.lean) in terms of ordinary iterates.

The proof uses the actual
[effective Subspace Theorem](abc-lean/src/Theorems/Subspace.lean).
[Integration92](proof/Integration92.lean) proves the implication from its
type. The final application discharges that premise. [V12Edges](proof/V12Edges.lean)
checks all three starting phases of the standard orbit and the failure of a
bound if repeated periods are allowed. These extra checks are built separately
from the three exported roots. The logarithmic reformulation and effective
finiteness corollary are deductions in the paper. The theorem does not assert
the existence of a shift of small distance or the Collatz conjecture.

## Offline use

Extract into an empty directory. Run from the directory containing this file
with Python 3.14 or later, using the standard library. Inspect the code before
running it. Lean can execute code during elaboration. Use an isolated,
trusted environment. Keep generated files, including redirected console
output, **outside** the extracted tree.

```text
python -I -B -X utf8 verify.py
```

This checks all 681 payload files against [SHA256SUMS.txt](SHA256SUMS.txt)
and walks the source imports. A checksum internal to the package establishes
consistency only. Compare the whole archive against an independently obtained
digest when available.

The remaining commands use Git and an existing compiler and library cache.
They run locally without downloading anything. Use absolute paths in place
of `BASE` and `STAGE`. Choose a fresh, empty `STAGE` outside both the
extraction and `BASE`. Keep paths short on Windows. Allow several hours,
a few GB of stage space, and substantial memory for Mathlib. A machine with
32 GB RAM and ample virtual memory is advisable. The expected layout is

```text
BASE/
  lean-4.36.0/bin/               lean, leanexport, nanoda_bin, con-leche
  mathlib4/                      Git checkout
    .lake/build/lib/lean/        compiled Mathlib
    .lake/packages/              eight Git checkouts, with compiled libraries as needed
```

Use the ordinary executable suffix for the platform. For the reference
Windows x86-64 profile, check the installation, then rebuild and replay.

```text
python -I -B -X utf8 verify.py --base BASE --windows-pins
python -I -B -X utf8 -u verify.py --base BASE --windows-pins --stage STAGE --headers
```

The first command checks the hashes of four executables and the aggregate
Mathlib object, the compiler commit and all nine pinned package revisions,
including tracked changes. The driver trusts the installed toolchain,
untracked files and library cache. The individual library objects are not
authenticated by the aggregate object hash. The second command repeats
these checks before building. It processes one module at a time, with
warnings treated as errors. On Windows the driver waits for memory headroom
between jobs and may stop a checker or exporter under sustained pressure.

* For another system, omit `--windows-pins` from both commands. This keeps
  compiler and package revision checks and prints binary hashes. The reader
  must establish trust in those binaries separately. Export inspection
  expects the specified toolchain's NDJSON format 3.1.0 and proof layout.
* Omit `--headers` to perform ordinary compilation throughout. This option
  reuses only a locally generated Lean header snapshot for arithmetic
  modules whose sole import is Mathlib.
* Add `--lean-only` to both commands to omit export and independent checking.
  Only the Lean executable is then required from the four tools above.
* To recover from an interruption in a trusted, unchanged stage, repeat the
  build command with `--resume`. This rechecks recorded digests and may reuse
  previous objects and an existing export. Use a new stage for a clean run.

## Acquiring public dependencies

1. Use the official [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0),
   commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Extract the full
   distribution as `BASE/lean-4.36.0`. Select its `bin` first on the
   executable search path. The reference Windows distribution includes
   the exporter and both checkers. The [driver](verify.py) lists their
   reference SHA-256 values.
2. Clone [Mathlib](https://github.com/leanprover-community/mathlib4)
   into `BASE/mathlib4` and check out commit
   `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use the exact repository
   URLs, package names and Git commit hashes in
   [lake-manifest.json](abc-lean/lake-manifest.json). Each companion
   package goes under `BASE/mathlib4/.lake/packages/NAME`.
3. From the pinned Mathlib checkout, with the pinned compiler and Lake,
   obtain the matching compiled libraries with `lake exe cache get` or
   build with `lake build Mathlib`. Keep the existing manifest pins. Check
   that every required library is present. The Cli revision is checked even when
   its optional build directory is absent. An independently built
   aggregate object can differ from the Windows reference binary. The
   revision check without `--windows-pins` remains available.
4. For disconnected use, prepare this directory tree in advance on a
   compatible machine and retain Git metadata for the nine public packages.
   No other repository or build cache is required.

## Reading the results

Every command should exit with code zero. The full run builds 604 modules
of the arithmetic library and 67 application and test modules, then checks
the number field theorem against a separate [type annotation](VerifyST.lean).
Look for the build success line and read `STAGE/logs/Rotation92.txt`.
The recorded axiom list for each root and the effective theorem must be
`[propext, Classical.choice, Quot.sound]`.

[replay.py](replay.py) exports only the three roots, requires the effective
theorem and the two intermediate implications or equivalences as actual
dependencies, and checks the direct application in the main proof. Nanoda
checks the decompressed export under the three-axiom allowlist.
Con-leche checks the same bytes in verified mode. Look for both success
reports and the final `PASS both independent kernels` line. Checker totals
use different counting conventions. The separate outputs, SHA-256 records,
module inventory and compressed proof remain in the stage. The verification
depends on the definitions, exporter, checkers, foundations and hardware.
It does not establish historical attribution or validate prose arguments.

## Credits and notices

This research and the preparation of the proof and verification software
were AI-assisted with OpenAI tools. This is a computational check, with
no implication of human or journal review.

The [abc-lean](abc-lean/) directory contains an unmodified source subset
and notices from [lsernau/abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16),
revision `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, as preserved in the
[earlier software supplement](https://doi.org/10.5281/zenodo.25505449).
Copyright 2026 Anthropic, PBC. The development draws on the release of
Alpöge and collaborators. [Spec92](proof/Spec92.lean) and
[VerifyST](VerifyST.lean) restate the effective theorem with changes of
notation and packaging for the application and the independent type test.
See the upstream [NOTICE](abc-lean/NOTICE),
[ATTRIBUTION](abc-lean/ATTRIBUTION.md),
[Apache 2.0 license](abc-lean/LICENSE) and
[Mathlib license](abc-lean/third_party/mathlib/LICENSE).
Those licenses apply to their respective materials. The external tools
and prebuilt libraries are obtained separately.
