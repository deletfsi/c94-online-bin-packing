# Reproduce v2

[Mathematical argument](METHOD.md) · [中文证明](PROOF.zh-CN.md) · [Algorithm](formal/C94/Algorithm.lean) · [Theorems](formal/Solution.lean) · [Credits and licenses](NOTICE.md)

The certificate describes a deterministic, irrevocable online algorithm for all finite streams of real sizes in $(0,1]$. Its bound is $A(I)\le 1.57039494\,\mathrm{OPT}(I)+8779$. This directory is a versioned snapshot. The unseeded checks also use the unchanged v1 programs, so keep the repository layout when reproducing the results.

## Exact verification

Run these commands from `v2/`, using Linux, Bash, a C11 compiler, GMP headers, Python 3.10 or newer and enabled Python assertions.

```bash
sha256sum -c SHA256SUMS
python3 experiments/peaks.py
bash replay.sh --both
bash experiments/negative.sh
python3 experiments/unseeded.py
python3 verify/pack_test.py
```

- `rebuild.py` applies the exact changes in `experiments/` to the v1 certificate in `baseline/`. Its input is the output of v1. Integer ratios follow increasing type order. Class 511 uses types 1, 2 and 4. The two price files use zero-based indices in the new partition. Reconstruction checks every byte.
- `replay.sh` compiles the C/GMP verifier and runs it and the Python Fraction checker. Both independently validate the row 1639 and 1640 pattern before using it as an incumbent. The replay compares the 3,000 rational upper bounds and the summaries. Pass `--both` to check the v1 baseline as well.
- `experiments/negative.sh` checks that both programs reject a false witness and a target strictly below the witness.
- `experiments/unseeded.py` recomputes the 27 entries that used the incumbent with the original v1 Python pricing routine, and checks that the other 2,973 agree with the plain trace. The full original C/GMP check can be repeated with `bash experiments/plain-c.sh`. It takes longer than the accelerated replay.
- `results/maximum.trace` contains the original individual maxima. `results/upper.trace` contains the accelerated bounds. Each line holds two interval endpoints followed by one exact rational. Only 25 entries differ, with identical global maxima. The fast summary names the first attaining row, while the plain C summary names the last one.

## Lean 4 and Mathlib

Install elan and use the project toolchain and manifest. The first build may require downloads. The generation scripts require only Python.

```bash
bash regenerate.sh
bash lean-check.sh --fetch
```

`regenerate.sh` regenerates the dual data, proof obligations and the small imported modules. It checks the resulting source files byte for byte. The data are verified independently by Lean. The build script uses small sequential jobs to limit memory. After dependencies are available, the `--fetch` flag can be omitted. Within `formal/` the final audit can also be repeated directly.

```bash
lake build C94.ProofAudit
lake env lean C94/ProofAudit.lean
```

| Declaration | What it establishes |
| --- | --- |
| `Constant94a.exists_alg_additive_exact` | A feasible online state machine has the stated all-input bound. |
| `Constant94a.c94_le_exact` | The ratio is at most $1570394940000/10^{12}=1.57039494$. |
| `Constant94a.c94_lt_v1` | Strict comparison with the exact v1 rational. |
| `Constant94a.c94_lt_song` and `Constant94a.c94_lt_feng621` | Strict comparisons with the cited numerical bounds. |
| `C94.Cert.hG2_all` | The certificate covers the pricing families for every admissible proof threshold. |

The term “exact” in the Lean names refers to the specified rational coefficient. The smaller [exact proxy maximum](results/maximum.txt) is computed externally. Neither external checker nor the numerical optimizer is an assumption in Lean.

## Optional search replay

This is separate from the proof. The tested Linux environment used Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, highspy 1.16.1 and g++ 14.2.0 with 128-bit integer support.

```bash
python3 -m pip install numpy==2.3.5 scipy==1.17.0 highspy==1.16.1
bash experiments/design/run.sh
```

The five parameter passes, the new support type and the two multiplier adjustments are scripted. The final directory is compared with `certificate/`. Floating-point pivot and tie choices can depend on the environment. The rational reconstruction and proof above are independent of them.

## Streaming example

```bash
printf '3/5 2/5 1/3 1/240 1/2 1/2\n' | python3 verify/pack.py
```

Each line reports arrival index, size, class and bin number. The example exercises the executable Python implementation. The theorem concerns the Lean algorithm on real inputs. An equivalence proof for this Python demonstration is outside its scope.

## Verification record

[verification.json](results/verification.json) records UTC times, results and evidence hashes. [SHA256SUMS](SHA256SUMS) covers all tracked files in this version except the manifest itself. The [axiom report](results/axioms.txt) records the dependencies of the exported theorems. Computational modules were subdivided after an earlier large job was terminated. The public script runs them one at a time. The GitHub release supplies a separate server-side publication timestamp.
