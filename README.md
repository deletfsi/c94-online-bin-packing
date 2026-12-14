# Online bin packing · C₉₄ ≤ 1.569206000001

**WU** · 14 December 2026 · [Release v6](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v6) · [Publication record](PUBLICATION-v6.json) · [Lean theorem](v6/formal/Results6.lean) · [Proof guide](v6/README.md) · [中文报告](v6/WU_C94_V6.md) · [Audit](v6/results/Results6.txt)

For every finite sequence $I$ of real item sizes in $(0,1]$, the deterministic online algorithm V6-C satisfies

$$
 A(I) \le \frac{1569206000001}{10^{12}}\,\mathrm{OPT}(I)+7919.
$$

Each item is packed irrevocably on arrival into a unit bin. The coefficient gives a global asymptotic upper bound for [problem 94a](https://teorth.github.io/optimizationproblems/constants/94a.html). The optimum remains open. WU self-published this AI-assisted result. Independent review of v6 is pending. See [credit and provenance](v6/NOTICE.md).

## What changed in v6

V6-C revises the quotas, dual prices and five time-dependent charges, then uses a finer analysis of the packing pools. Compared with public release v4.1, the coefficient decreases by **0.000249043496823049** and the additive constant decreases by **859**. V5-C.1 was an intermediate search baseline.

The Lean theorem `WU6.proved6` also covers V6-G and V6-H with the same coefficient and additive constants 7,964 and 7,965. Each of these three fixed algorithms has asymptotic ratio strictly above 1.569205600335347181. This lower bound applies only to these algorithms. Stronger conditional guarantees in the [report](v6/WU_C94_V6.md) depend on restrictions on the input.

## Verify v6

From the repository root on Linux, follow the [prerequisites and full build instructions](v6/README.md). Lean is pinned to 4.36.0. The full driver checks 317 modules, including both families of price bounds for 3,000 rows.

```bash
cd v6
sha256sum --quiet -c SHA256SUMS
python3 -B check_evidence.py
JOBS=2 CONTROL=1 REPLAY=1 bash check_lean.sh --fetch
JOBS=2 bash check_numeric.sh
bash check_gmp.sh
```

[Final import](v6/formal/Complete.lean) · [Verification logs](v6/results) · [Project page](https://deletfsi.github.io/c94-online-bin-packing/)

## Earlier release v4.1

[Release v4.1](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v4.1) · [Publication record](PUBLICATION-v4.1.json) · [中文证明](v4.1/PROOF.zh-CN.md)

The algorithm and all 3,000 pricing rows are identical to v4. A sharper proof reduces the additive allowance by **3,572** from 12,350 to **8,778**. The actual bin count on each input stays the same. Rechecking the integer bounds at finer precision reduces the published coefficient by $1.76951\times 10^{-13}$. At twelve decimal places, both upper bounds round upward to 1.569455043498.

For this particular algorithm, a [five-item construction](v4.1/formal/Lower41.lean) and the [new upper bound](v4.1/formal/Global41.lean) give

$$
1.569453308546379342 < R_\infty(A_{\mathrm{v4}}) \le 1.569455043497823049.
$$

The lower endpoint applies only to the fixed v4 algorithm. Achieving 1.56 would require a change in the algorithm. See the [scope and proof](v4.1/README.md) for additional restrictions on quota changes.

## Verify v4.1

Use 64-bit Linux, Bash, Python 3.10+ and elan. Lean and Mathlib are pinned to 4.36.0. Keep both the `v4` and `v4.1` directories in the checkout.

```bash
cd v4.1
ELAN_TOOLCHAIN="$(cat ../v4/formal/lean-toolchain)" bash check_lean.sh --fetch
python3 replay.py
```

The explicit toolchain setting lets elan find Lean from the temporary build directory even on machines without a default toolchain. The first command after changing directories builds the Lean proof including v4 coverage and the new finite-input bound. The Python script checks the compressed integer calculations separately. Read the [instructions](v4.1/README.md) and [credit and license notes](v4.1/NOTICE.md).

## Original v4 publication

[GitHub release v4](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v4) · [Publication record](PUBLICATION-v4.json) · [v4 verification run](https://github.com/deletfsi/c94-online-bin-packing/actions/runs/49099234839) · [WU's v4 submission to 94a](https://github.com/teorth/optimizationproblems/pull/782) · [Original source](https://github.com/deletfsi/c94-online-bin-packing/tree/4d6155322c51c257099614de60bbb3f4cad68f93/v4)

## Versions and provenance

| Release | Asymptotic upper bound | Additive term | Materials |
| --- | ---: | ---: | --- |
| [v6](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v6) | **1.569206000001** | **7,919** | [Guide](v6/README.md) · [Proof](v6/formal/Results6.lean) · [Hashes](v6/SHA256SUMS) |
| [v4.1](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v4.1) | 1.569455043497823049 | 8,778 | [Refined analysis](v4.1/README.md) · [Proof](v4.1/formal/Global41.lean) · [Hashes](v4.1/SHA256SUMS) |
| [v4](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v4) | 1.569455043498 | 12,350 | [Temporal matching](v4/README.md) · [Proof](v4/formal/endpoint/Finish.lean) · [Hashes](v4/SHA256SUMS) |
| [v3](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v3) | 1.5703898 | 8,779 | [Refined intervals](v3/README.md) · [Publication](PUBLICATION-v3.json) · [Hashes](v3/SHA256SUMS) |
| [v2](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v2) | 1.57039494 | 8,779 | [Joint share and price search](v2/README.md) · [Publication](PUBLICATION-v2.json) · [Hashes](v2/SHA256SUMS) |
| [v1](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v1) | 1.570399602350 | 8,778 | [Quota transfers](v1/README.md) · [Publication](PUBLICATION.json) · [Hashes](v1/SHA256SUMS) |

The main antecedents are [Kirschenman's algorithm](https://github.com/willk30/optimization-certificates/tree/5ce59e34645335e3b0a3c98030d94f0182ae010a/online-bin-packing-v4), [his Lean formalization](https://github.com/willk30/c94-upper-bound-lean4/tree/9ccd0394952091f138edb11ebf2bed83c7e87043) and [Song's 1/240 certificate](https://github.com/factory-yang-song/c94-online-bin-packing-certificates/tree/76b14218382542d081d7cf2c809994635f485afe/2026-12-08-1.570399837926). The version numbers in this repository are independent of upstream version numbers. Discussion of an earlier result does not imply endorsement by its authors.
