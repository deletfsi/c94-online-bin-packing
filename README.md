# Online bin packing · C₉₄ ≤ 1.57039494

[Compare the certificates](https://deletfsi.github.io/c94-online-bin-packing/) · [Lean statements](v2/formal/Solution.lean) · [Algorithm and proof](v2/METHOD.md) · [中文证明](v2/PROOF.zh-CN.md) · [Reproduce v2](v2/README.md) · [Release v2](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v2)

For every finite sequence $I$ of real item sizes in $(0,1]$, the [v2 algorithm](v2/formal/C94/Algorithm.lean) has the following guarantee.

$$
A(I) \le \frac{157039494}{100000000}\,\mathrm{OPT}(I)+8779.
$$

Bins have unit capacity. Placement is deterministic, online and irrevocable. The additive term is independent of the input, so the [asymptotic competitive ratio in problem 94a](https://teorth.github.io/optimizationproblems/constants/94a.html) is at most **1.57039494**. This is an AI-assisted, self-published upper bound. The exact optimum remains open.

**GitHub v2 release · 2026-12-12 17:18:31 UTC** · [Publication record](PUBLICATION-v2.json) · [Source commit 153b58ba8e28](https://github.com/deletfsi/c94-online-bin-packing/commit/153b58ba8e287ae2ed9d43df8b498a7729756869)

## What changed in v2

We retained [Kirschenman's v4 state machine](https://github.com/willk30/optimization-certificates/tree/5ce59e34645335e3b0a3c98030d94f0182ae010a/online-bin-packing-v4) and [Song's size classes](https://github.com/factory-yang-song/c94-online-bin-packing-certificates/tree/76b14218382542d081d7cf2c809994635f485afe/2026-12-08-1.570399837926). Starting from [v1](v1/), we added a two-item container in class 511, split the proof interval just above $1/3$, and merged two intervals at $8/21$. A [five-pass search](v2/experiments/design/run.sh) jointly adjusted container proportions and proof prices. The final table changes 85 large classes, 304 small classes and the tiny pool.

The previous peak was row 1568. The new peak occurs in rows 1639 and 1640. Both accept the same [explicit proxy pattern](v2/experiments/peaks.py). The [exact pricing maximum](v2/results/maximum.txt) is $1.57039493505753785244\ldots$. The coefficient proved in Lean rounds that value up to eight decimal places. Compared with the exact v1 coefficient, the Lean bound decreases by about $4.66235\times10^{-6}$. The additive term increases by one bin. A smaller asymptotic coefficient does not guarantee fewer bins on each finite input.

| Certificate | Upper bound | Additive term | Threshold intervals |
| --- | ---: | ---: | ---: |
| [Kirschenman v4](https://github.com/willk30/c94-upper-bound-lean4/tree/9ccd0394952091f138edb11ebf2bed83c7e87043) | 1.570479158429 | 7,015 | 2,322 |
| [Feng, six classes](https://github.com/kelvinfkr/tao-94a-certificate-20261207/tree/93732c617e810fe988b2ea64f05034a0b3e72a02/multi) | 1.570479140232 | 7,015 | 2,322 |
| [Song](v1/results/song.txt) | 1.570399837926 | 8,778 | 3,000 |
| [v1](v1/results/maximum.txt) | 1.570399602350 | 8,778 | 3,000 |
| [v2](v2/formal/Solution.lean) | **1.57039494** | **8,779** | **3,000** |

The earlier coefficients are rounded upward to 12 decimal places. The [94a tracker](https://teorth.github.io/optimizationproblems/constants/94a.html) listed Song with an asterisk when checked on December 13, 2026 in Shanghai. Inclusion above records a numerical comparison. It implies no endorsement or review by the maintainers.

## Verify

Run from the repository root with a Bash shell, Python 3, a C compiler, GMP headers and Lean via elan.

```bash
cd v2
sha256sum -c SHA256SUMS
bash replay.sh --both
python3 experiments/unseeded.py
bash regenerate.sh
bash lean-check.sh --fetch
```

[Lean 4.36.0 with Mathlib](v2/formal/) covers physical feasibility, online accounting, the numerical certificate and the limiting argument. The [axiom audit](v2/results/axioms.txt) shows only `propext`, `Classical.choice` and `Quot.sound` for the final theorems. The solver and two external checkers supply no axioms. [Verification instructions](v2/README.md) distinguish the exact pricing optimum from the coefficient proved in Lean.

## Versions and provenance

| Release | Research snapshot | Verification | Evidence |
| --- | --- | --- | --- |
| [v2](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v2) | Joint share and price search with a new container type | [UTC record](v2/results/verification.json) | [Publication](PUBLICATION-v2.json) · [Hashes](v2/SHA256SUMS) · [Credits](v2/NOTICE.md) |
| [v1](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v1) | Two large-class quota transfers | [UTC record](v1/results/verification.json) | [Publication](PUBLICATION.json) · [Hashes](v1/SHA256SUMS) · [Credits](v1/NOTICE.md) |

Publication time is supplied by GitHub Releases. Verification times are recorded independently in each snapshot. Each version retains its own certificate, formal sources, attribution and checksums.
