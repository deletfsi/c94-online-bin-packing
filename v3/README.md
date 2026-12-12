# Reproduce v3 · C₉₄ ≤ 1.5703898

[Proof in Chinese](PROOF.zh-CN.md) · [Method and proof guide](METHOD.md) · [Formal statement](formal/Solution.lean) · [Algorithm](formal/C94/Algorithm.lean) · [Credits](NOTICE.md)

For every finite sequence $I$ of real sizes in $(0,1]$, the deterministic, irrevocable online algorithm uses at most $1.5703898\,\mathrm{OPT}(I)+8779$ unit bins. The formal coefficient improves on [v2](../v2/) by exactly $0.00000514$, with the same additive constant. This is an AI-assisted, self-published result.

## Exact checks

Keep the repository layout. Rebuilding and searching use v2 as their starting point. From this directory on Linux with Bash, Python 3.10 or later, a C11 compiler and GMP headers, run

```bash
sha256sum -c SHA256SUMS
bash replay.sh
bash experiments/negative.sh
python3 verify/pack_test.py
```

The replay applies [integer quota ratios](experiments/ratios.txt), [added and removed breakpoints](experiments/add-remove.txt), [prices](experiments/prices.txt) and [tiny multipliers](experiments/factors.txt) to the v2 certificate. The reconstruction must match the eight [certificate files](certificate/) byte for byte. Types are ordered by increasing index. The price and multiplier rows use zero-based indices in the new table.

The C/GMP and Python Fraction programs independently check the row bounds and compare their complete outputs. The [exact global maximum](results/maximum.txt) is $1.570389786228361517\ldots$ at row 2999. The [larger](experiments/witness.txt) and [smaller](experiments/seed.txt) rational pattern values differ by about $1.297\times10^{-17}$. Both are attained on that row. For rows 1500 through 1799 only, the [trace](results/upper.trace) reports the maximum of the row optimum and the smaller pattern value. This bounds those rows strictly below the larger pattern. All other entries are individual maxima. The global maximum is exact. It describes the pricing problem for this certificate.

The negative tests change the pattern value, lower the target past the witness or corrupt the pruning seed. Each checker must reject all three changes. The stream tests exercise the Python demonstration. The Lean theorem is about the Lean state machine and does not assert equivalence of the Python program.

## Lean 4.36.0 and Mathlib

Install elan and the pinned toolchain. From this directory run

```bash
bash regenerate.sh
bash lean-check.sh --fetch
```

The generator recreates 46 Lean files in a temporary directory and checks byte equality. The build script checks the table, builds the computational modules sequentially and compares the final axiom report. After downloading dependencies the `--fetch` option can be omitted.

| Declaration | Conclusion |
| --- | --- |
| `Constant94a.exists_alg_additive_exact` | One feasible online algorithm satisfies the bound for all finite inputs. |
| `Constant94a.c94_le_exact` | $C_{94}\le1570389800000/10^{12}=1.5703898$. |
| `Constant94a.c94_lt_v2`, `c94_lt_v1` | Strict comparisons with the previous formal coefficients. |
| `Constant94a.c94_lt_song`, `c94_lt_feng621` | Strict comparisons with the two cited rational coefficients. |
| `C94.Cert.hG2_all` | The certificate covers the required pricing families. |

[The audit](results/axioms.txt) covers 25 declarations. The end-to-end upper bound does not take an external numerical check as an assumption. For an additional diagnostic, [the rational calculation](experiments/obstruction.py) derives necessary inequalities for a restricted v2 family. The [auxiliary Lean proof](experiments/Obstruction.lean) verifies only the incompatibility of that reduced system. Run it separately after the main build.

```bash
python3 experiments/obstruction.py
(cd formal && lake env lean ../experiments/Obstruction.lean)
```

## Optional discovery replay

Tested with Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, highspy 1.16.1 and g++ 14.2.0 with 128-bit integer support.

```bash
python3 -m pip install numpy==2.3.5 scipy==1.17.0 highspy==1.16.1
bash experiments/search.sh
```

The two numerical passes use the [v2 search code](../v2/experiments/design/) and the [new partition](experiments/refine.py). Pivot choices and floating-point ties can depend on the environment. The published proof is independent of these choices.

## Verification record

[Verification metadata](results/verification.json) includes UTC build times, evidence digests and the earlier failed witness check. [Checks](results/checks.log) contains the collected successful output. [SHA256SUMS](SHA256SUMS) covers all files in this version except the manifest itself. The release timestamp is supplied separately by GitHub.

