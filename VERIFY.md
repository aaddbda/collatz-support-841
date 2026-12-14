# Verification

Use a fresh checkout on Linux x86-64. Run one stage at a time from the repository root. Commands require Bash, Python 3.11+, coreutils, util-linux, GNU time and GNU xargs. Every stage checks the versioned SHA-256 manifest first.

## Certificate and source

```bash
bash check.sh quick
bash check.sh generate
```

The second command is optional. It requires g++ with OpenMP and Python with NumPy. It regenerates the table in a temporary directory, compares the binary, and checks the search and verification logs. The search uses six threads and a 2 GiB address space limit.

For a source build, install elan and the [pinned Lean toolchain](R113/lean-toolchain). With the checked-in Lake manifest, fetch the dependencies and Mathlib cache before compiling. Do not update the pins.

```bash
(cd R113 && lake exe cache get)
JOBS=3 bash check.sh build
bash check.sh export
bash check.sh audit
bash check.sh dual
```

The build script runs Lean directly on each module. The default is three certificate workers, configurable from one through five. Each worker has two threads, a 300 second timeout and an 8 GiB virtual address ceiling. The launch check requires 12 GiB available. Prefer one worker on smaller systems. Five workers were tested on a 30 GiB host. To reuse an existing dependency cache, set R113_PROJECT to an absolute Lake project path with identical lean-toolchain and lake-manifest.json. This directory is only used for dependencies. All proof modules and the certificate are local.

The export command needs leanexport and refuses to overwrite an existing R114/proof.ndjson. It exports checked, support841, project841 and launch841 with the required primitives. The recorded hash is in [proof.sha256](R114/proof.sha256). A mismatch requires investigation before claiming byte identity. The audit decodes all 692 table branches, checks the interval types and inventories the axioms.

## Replay from a separate proof asset

In a fresh checkout, decompress the matching release asset to bypass the source build. Keep the compressed file outside version control.

```bash
gzip -dc proof.ndjson.gz > R114/proof.ndjson
bash check.sh audit
bash check.sh dual
```

For direct replay, put the matching leanchecker and nanoda_bin on PATH. The wrapper also checks the pinned toolchain bin directory when Lean is installed. The binaries are not bundled. See [export](evidence/export.log) and [replay](evidence/replay.log) for binary hashes. The proof asset and the freshly generated export are alternative inputs to the same checks.

The replay uses two concurrent processes capped at 8 GiB each. It requires 16 GiB available at startup and stops below 6 GiB. Nanoda uses 14 threads. Stock leanchecker replays an export serially. Run the provided command with an explicit export path, as a bare invocation may trigger unrelated module checks.

| Recorded check | Wall time | Maximum RSS | Exit code |
|---|---:|---:|---:|
| Lean kernel | 1701.48 s | 398308 KiB | 0 |
| Nanoda | 456.18 s | 2568416 KiB | 0 |

The two kernels accepted the same export. [Per-declaration axiom reports](evidence/Final113.log) list only propext, Classical.choice and Quot.sound, with the table proof requiring only propext and Quot.sound. Logs reflect the original recorded runs. Absolute workspace paths in the replay log have been shortened. No kernel check establishes the accuracy of a prose interpretation or the novelty of the theorem.
