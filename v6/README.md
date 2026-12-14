# WU V6 · Classical deterministic online bin packing

Public research release for problem 94a. See [WU_C94_V6.md](WU_C94_V6.md) for the Chinese report and [NOTICE.md](NOTICE.md) for authorship, AI assistance, revisions and licensing. External or project-maintainer review is pending.

**Unconditional result**. For every finite sequence of real item sizes in $(0,1]$, V6-C uses at most $1.569206000001\,OPT+7919$ bins. V6-G and V6-H have the same multiplicative guarantee with additive constants 7964 and 7965. Each fixed machine has asymptotic ratio strictly above 1.569205600335347181. A smaller conditional coefficient requires the subsequence hypotheses in the report.

## Entry points

| File | Contents |
|---|---|
| [formal/C94/Defs.lean](formal/C94/Defs.lean) | Item type, no relocation, feasibility, offline optimum, worst ratio and infimum |
| [formal/WUCheck.lean](formal/WUCheck.lean) | V6-C global bound and numerical comparison to the previous obstruction |
| [formal/Results6.lean](formal/Results6.lean) | `WU6.proved6`, `improvements`, `both_leaders`, `huge_leaders`, `four_orders` and `obstruction` |
| [formal/Complete.lean](formal/Complete.lean) | Final import of the full project, including the necessary mixing inequalities |
| [formal/Frontier.lean](formal/Frontier.lean) and [formal/Necessary.lean](formal/Necessary.lean) | Universal packing constraint and a separate result with the explicit `Linked` hypothesis |
| [results/Results6.txt](results/Results6.txt) | Printed theorem types, proof terms and axiom reports |
| [results/graph.log](results/graph.log) and [results/graph.csv](results/graph.csv) | Source hashes, local dependencies, build log size and development object hashes |
| [results/demo.csv](results/demo.csv) | Exact reference runs for twelve family/order combinations at OPT 9000 |

## Reproduction on Linux

Run commands at the root of the extracted package. Use Bash, Python 3.12 with assertions enabled and GNU coreutils. The proof uses Lean 4.36.0 and the Mathlib revision in `formal/lake-manifest.json`. The default Lake library target covers only part of the project. Use the full driver.

```bash
sha256sum --quiet -c SHA256SUMS
python3 -B check_evidence.py
python3 -B build.py --plan
```

The first three commands check integrity, recorded evidence and the module graph. To compile every project module from source with the pinned toolchain and dependencies, install elan, Git and Lake, then run

```bash
JOBS=2 CONTROL=1 REPLAY=1 bash check_lean.sh --fetch
```

The driver uses a new build directory, checks all 317 modules, reads the five declaration audits and rejects unapproved axioms. `CONTROL=1` verifies the good first row and rejects its corrupted counterpart. `REPLAY=1` also replays 36 modules one by one against their imports. For an existing prepared toolchain and an absolute `LEAN_PATH` containing Mathlib and its dependencies, use `--env`. An optional `FRESH=1` requests the more expensive Lean kernel replay of the final module and all imports from an empty environment. This last option was not run here.

For exact numeric reproduction, run

```bash
JOBS=2 bash check_numeric.sh
bash check_gmp.sh
```

The second command needs GCC and GMP development headers. It compares a C/GMP implementation and a Python rational verifier with the shipped trace. It also checks two deliberately corrupted configurations. The branch search starts with the claimed threshold as an incumbent. A clipped value equal to the threshold certifies no violation, without proving attainment.

Optional research code uses g++, NumPy, SciPy and highspy. The recorded discovery run used NumPy 2.3.5, SciPy 1.17.0 and highspy 1.16.1.

```bash
bash search/research.sh
python3 -B search/cycles.py
python3 -B obstruction.py
python3 -B verify/demo.py 9000
```

The floating-point discovery script compares the two final data files with the supplied ones. Floating-point reproducibility across solver versions and hardware is not assumed. Only the exact data in the Lean proof fix the formal result. The last three commands use the Python standard library. `search/start` holds the V5-C.1 comparator. `search/seed` is the older V4.1 comparator used by `check_data.py`. Different comparison counts in the logs reflect these two different starting tables.

## Evidence and limits

The recorded run used a prepared Mathlib. It compiled 288 project modules from source in `results/first.log`. The final 29 modules were compiled against these unchanged imports in `results/end.log`. Two builds of the 29 modules produced the same object hashes. `results/replay.log` records 36 individual replays with the same Lean kernel. No third-party verifier was used. `local.py` and `validate_graph.py` are for inspecting a development build. The release excludes compiled libraries and intermediate build directories.

The proof quantifies over finite lists of real inputs. The choice of a valid one-step realization of the virtual packing uses classical choice over the current state and arriving item. The formal state determines its output with no future input or repacking. `verify/demo.py` implements a concrete tie-breaking convention with exact rational loads. No machine-checked equivalence between that executable and the Lean transition is claimed. Conditional results cover the specified subsequences. The lower bounds on C, G and H do not bound the infimum over other algorithms.
