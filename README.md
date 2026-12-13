# Online bin packing · C₉₄ ≤ 1.569455043497823049

**WU** · 13 December 2026 · [Release v4.1](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v4.1) · [Publication record](PUBLICATION-v4.1.json)

[Lean theorem](v4.1/formal/Global41.lean) · [Proof guide](v4.1/README.md) · [中文证明](v4.1/PROOF.zh-CN.md) · [Interactive example](https://deletfsi.github.io/c94-online-bin-packing/) · [Audit](v4.1/results/review.log)

For every finite sequence $I$ of arbitrary real item sizes in $(0,1]$, the [v4 Temporal algorithm](v4/formal/C94/Algorithm.lean) satisfies

$$
 A(I) \le \frac{1569455043497823049}{10^{18}}\,\mathrm{OPT}(I)+8778.
$$

Each item is placed irrevocably on arrival into a unit bin. The algorithm is deterministic. The coefficient gives an upper bound for [problem 94a](https://teorth.github.io/optimizationproblems/constants/94a.html). The optimal value remains open. This is an AI-assisted, self-published result.

## What changed in v4.1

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
bash check_lean.sh --fetch
python3 replay.py
```

The first command after changing directories builds the Lean proof including v4 coverage and the new finite-input bound. The Python script checks the compressed integer calculations separately. Read the [instructions](v4.1/README.md) and [credit and license notes](v4.1/NOTICE.md).

## Original v4 publication

[GitHub release v4](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v4) · [Publication record](PUBLICATION-v4.json) · [v4 verification run](https://github.com/deletfsi/c94-online-bin-packing/actions/runs/49099234839) · [WU's v4 submission to 94a](https://github.com/teorth/optimizationproblems/pull/782) · [Original source](https://github.com/deletfsi/c94-online-bin-packing/tree/4d6155322c51c257099614de60bbb3f4cad68f93/v4)

## Versions and provenance

| Release | Asymptotic upper bound | Additive term | Materials |
| --- | ---: | ---: | --- |
| [v4.1](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v4.1) | **1.569455043497823049** | **8,778** | [Refined analysis](v4.1/README.md) · [Proof](v4.1/formal/Global41.lean) · [Hashes](v4.1/SHA256SUMS) |
| [v4](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v4) | 1.569455043498 | 12,350 | [Temporal matching](v4/README.md) · [Proof](v4/formal/endpoint/Finish.lean) · [Hashes](v4/SHA256SUMS) |
| [v3](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v3) | 1.5703898 | 8,779 | [Refined intervals](v3/README.md) · [Publication](PUBLICATION-v3.json) · [Hashes](v3/SHA256SUMS) |
| [v2](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v2) | 1.57039494 | 8,779 | [Joint share and price search](v2/README.md) · [Publication](PUBLICATION-v2.json) · [Hashes](v2/SHA256SUMS) |
| [v1](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v1) | 1.570399602350 | 8,778 | [Quota transfers](v1/README.md) · [Publication](PUBLICATION.json) · [Hashes](v1/SHA256SUMS) |

The main antecedents are [Kirschenman's algorithm](https://github.com/willk30/optimization-certificates/tree/5ce59e34645335e3b0a3c98030d94f0182ae010a/online-bin-packing-v4), [his Lean formalization](https://github.com/willk30/c94-upper-bound-lean4/tree/9ccd0394952091f138edb11ebf2bed83c7e87043) and [Song's 1/240 certificate](https://github.com/factory-yang-song/c94-online-bin-packing-certificates/tree/76b14218382542d081d7cf2c809994635f485afe/2026-12-08-1.570399837926). The version numbers in this repository are independent of upstream version numbers. Discussion of an earlier result does not imply endorsement by its authors.
