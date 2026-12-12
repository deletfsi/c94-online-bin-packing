# v1 · Reproducing the certificate

[Statement and comparisons](../README.md) · [Method](METHOD.md) · [中文说明](PROOF.zh-CN.md) · [Source credits](NOTICE.md)

These commands assume the current directory is `v1`. The core replay uses no GPU, floating-point solver or authentication. The two certificate directories, their traces and the formal source files are part of this snapshot. Indices in the traces start at zero.

## 1. Inspect and rebuild

```bash
sha256sum -c SHA256SUMS
diff -u baseline/proportions certificate/proportions
python3 experiments/peaks.py
python3 formal/scripts/verify_data.py
bash regenerate.sh
```

The expected nonzero exit status of `diff` means the files differ. The 4 modified entries represent transfers in 2 classes. `peaks.py` checks the exact binding patterns and compares the stored traces. `verify_data.py` compares the embedded Lean arrays with the files. `regenerate.sh` recomputes seven G2 modules in a temporary directory and checks them byte for byte. The generated data is checked inside Lean.

## 2. Exact arithmetic

On Linux, install a C11 compiler, GMP development headers, Bash and Python 3.10 or newer. Keep Python assertions enabled.

```bash
bash replay.sh --both
```

This reconstructs the revised table from the pinned baseline, compares every table file, compiles the C/GMP verifier and runs both exact programs on both tables. Each must reproduce all 3,000 exact row maxima, the exact overall maximum and additive term 8,778. Omit `--both` to run only the revised table. The traces contain three space-separated fields per line, the open interval's left endpoint, its right endpoint and the maximum rational bound.

To compare to [Feng's six-class table](https://github.com/kelvinfkr/tao-94a-certificate-20261207/tree/93732c617e810fe988b2ea64f05034a0b3e72a02/multi) as well, use these optional commands. Only two pinned revisions are read. This comparison reconstructs the table using data from the two checkouts and runs this snapshot's verifiers.

```bash
d=$(mktemp -d)
git clone --quiet https://github.com/willk30/optimization-certificates.git "$d/upstream"
git clone --quiet https://github.com/kelvinfkr/tao-94a-certificate-20261207.git "$d/comparison"
bash compare_feng.sh "$d/upstream" "$d/comparison"
```

## 3. Lean 4 and Mathlib

Install elan and the version in `formal/lean-toolchain`. The first build needs access to the pinned dependencies in `formal/lake-manifest.json`. Use the cache fetch option for the first run.

```bash
bash lean-check.sh --fetch
```

Once the dependencies are available, `bash lean-check.sh` runs the checks without the explicit cache fetch. The shell script builds the five computational modules one at a time to limit peak memory. Expect a cold build to take tens of minutes. To inspect the last step directly, run the following in `formal/`.

```bash
lake build C94.ProofAudit
lake env lean C94/ProofAudit.lean
```

| Lean declaration | Meaning |
| --- | --- |
| `Constant94a.exists_alg_additive_exact` | A feasible deterministic online state machine obeys the all-input bound. |
| `Constant94a.c94_le_exact` | The asymptotic constant is at most the exact fraction in [maximum.txt](results/maximum.txt). |
| `Constant94a.c94_le_1570399602350` | It is also at most the displayed upward rounding. |
| `Constant94a.c94_lt_song` | Strict inequality against the December 8 exact rational. |
| `Constant94a.c94_lt_feng621` | Strict inequality against the six-class rational. |
| `C94.Cert.hG2_all` | The row certificate bounds every feasible offline bin for each admissible threshold. |

The comparison theorems compare exact numbers. They do not assume a proof of either prior result. [ProofAudit.lean](formal/C94/ProofAudit.lean) prints the dependencies of these theorems and several intermediate ones.

## 4. Stream a small example

```bash
printf '3/5 2/5 1/3 1/240 1/2 1/2\n' | python3 verify/pack.py
python3 verify/pack_test.py
```

The four columns are the arrival number, size, class and bin number. The bin sequence is `1, 1, 2, 3, 4, 4`. The executable accepts fractions and decimal inputs. The proof applies to the Lean state machine on real sizes. No formal equivalence claim is made about the separate Python demonstration.

## 5. Audit record

[verification.json](results/verification.json) records UTC times, step outcomes and hashes of the published evidence. The scripts were run in an empty project build directory with preinstalled, pinned Mathlib dependencies. Independent kernel-check modules were built concurrently in this run. The replay script above gives the same obligations sequentially. The logs have temporary working paths removed. [SHA256SUMS](SHA256SUMS) covers every file in this version except the manifest itself. GitHub release timestamps refer to publication of the source snapshot.
