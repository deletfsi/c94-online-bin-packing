# Online bin packing · C₉₄ ≤ 1.5703898

[Compare the certificates](https://deletfsi.github.io/c94-online-bin-packing/) · [Lean statements](v3/formal/Solution.lean) · [Algorithm and proof](v3/METHOD.md) · [中文证明](v3/PROOF.zh-CN.md) · [Reproduce v3](v3/README.md) · [Release v3](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v3)

For every finite sequence $I$ of real item sizes in $(0,1]$, the [v3 algorithm](v3/formal/C94/Algorithm.lean) has the following guarantee.

$$
A(I) \le \frac{15703898}{10000000}\,\mathrm{OPT}(I)+8779.
$$

Bins have unit capacity. Placement is deterministic, online and irrevocable. The additive term is independent of the input, so the [asymptotic competitive ratio in problem 94a](https://teorth.github.io/optimizationproblems/constants/94a.html) is at most **1.5703898**. This is an AI-assisted, self-published upper bound. The exact optimum remains open.

**GitHub v3 release · 2026-12-12 17:44:02 UTC** · [Publication record](PUBLICATION-v3.json) · [Source commit 44349963baf4](https://github.com/deletfsi/c94-online-bin-packing/commit/44349963baf4124fa9602c781d34da3c8dc7c46d)

## What changed in v3

We retained [Kirschenman's v4 state machine](https://github.com/willk30/optimization-certificates/tree/5ce59e34645335e3b0a3c98030d94f0182ae010a/online-bin-packing-v4) and [Song's size classes](https://github.com/factory-yang-song/c94-online-bin-packing-certificates/tree/76b14218382542d081d7cf2c809994635f485afe/2026-12-08-1.570399837926). We split five intervals just above $1/3$ and removed 14 redundant breakpoints elsewhere. Two [search passes](v3/experiments/search.sh) updated 97 large classes, 298 small classes and the tiny pool. The formal coefficient improves on v2 by exactly $0.00000514$. The additive term stays at 8,779 bins.

The last row gives the [exact pricing maximum](v3/results/maximum.txt) $1.570389786228361517\ldots$. The two [patterns](v3/experiments/peaks.py) used to check it differ by only $1.297\times10^{-17}$. The Lean proof establishes the displayed rational bound independently. A separate [conditional lemma](v3/experiments/Obstruction.lean) explains one limitation of price adjustments under fixed v2 shares. The [method note](v3/METHOD.md) states the scope of this comparison.

| Certificate | Upper bound | Additive term | Threshold intervals |
| --- | ---: | ---: | ---: |
| [Kirschenman v4](https://github.com/willk30/c94-upper-bound-lean4/tree/9ccd0394952091f138edb11ebf2bed83c7e87043) | 1.570479158429 | 7,015 | 2,322 |
| [Feng, six classes](https://github.com/kelvinfkr/tao-94a-certificate-20261207/tree/93732c617e810fe988b2ea64f05034a0b3e72a02/multi) | 1.570479140232 | 7,015 | 2,322 |
| [Song](v1/results/song.txt) | 1.570399837926 | 8,778 | 3,000 |
| [v1](v1/results/maximum.txt) | 1.570399602350 | 8,778 | 3,000 |
| [v2](v2/formal/Solution.lean) | 1.57039494 | 8,779 | 3,000 |
| [v3](v3/formal/Solution.lean) | **1.5703898** | **8,779** | **3,000** |

The first four coefficients are rounded upward to 12 decimal places. The [94a tracker](https://teorth.github.io/optimizationproblems/constants/94a.html) listed Song with an asterisk when checked on December 13, 2026 in Shanghai. Inclusion above records a numerical comparison. It implies no endorsement or review by the maintainers.

## Verify

Run from the repository root with a Bash shell, Python 3, a C compiler, GMP headers and Lean via elan.

```bash
cd v3
sha256sum -c SHA256SUMS
bash replay.sh
bash experiments/negative.sh
bash regenerate.sh
bash lean-check.sh --fetch
```

[Lean 4.36.0 with Mathlib](v3/formal/) covers physical feasibility, online accounting, the numerical certificate and the limiting argument. The [axiom audit](v3/results/axioms.txt) shows only `propext`, `Classical.choice` and `Quot.sound` for the final theorems. The solver and two external checkers supply no axioms. [Verification instructions](v3/README.md) distinguish the exact pricing optimum from the coefficient proved in Lean.

## Versions and provenance

| Release | Research snapshot | Verification | Evidence |
| --- | --- | --- | --- |
| [v3](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v3) | Refined partition above one third and joint share search | [UTC record](v3/results/verification.json) | [Publication](PUBLICATION-v3.json) · [Hashes](v3/SHA256SUMS) · [Credits](v3/NOTICE.md) |
| [v2](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v2) | Joint share and price search with a new container type | [UTC record](v2/results/verification.json) | [Publication](PUBLICATION-v2.json) · [Hashes](v2/SHA256SUMS) · [Credits](v2/NOTICE.md) |
| [v1](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v1) | Two large-class quota transfers | [UTC record](v1/results/verification.json) | [Publication](PUBLICATION.json) · [Hashes](v1/SHA256SUMS) · [Credits](v1/NOTICE.md) |

Publication time is supplied by GitHub Releases. Verification times are recorded independently in each snapshot. Each version retains its own certificate, formal sources, attribution and checksums.
