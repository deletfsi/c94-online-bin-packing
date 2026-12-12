# Online bin packing · C₉₄ ≤ 1.570399602350

[Explore the 3,000 scenarios](https://deletfsi.github.io/c94-online-bin-packing/) · [Lean theorems](v1/formal/Solution.lean) · [Algorithm and proof](v1/METHOD.md) · [中文证明](v1/PROOF.zh-CN.md) · [Reproduction](v1/README.md) · [Release v1](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v1)

For every finite sequence $I$ of real sizes in $(0,1]$, the deterministic online algorithm in [v1](v1/) uses at most

$$
A(I) \le R\,\mathrm{OPT}(I) + 8778.
$$

Items arrive one at a time and cannot move between bins. Each bin has capacity one. The exact coefficient proved in Lean is

```text
215804999603163010344655795221312874335222354884581207573
/
137420436989593456794982737720539207538000000000000000000
```

This gives $C_{94}\le R=1.57039960234957949999568566703\ldots$ for the [asymptotic competitive ratio in problem 94a](https://teorth.github.io/optimizationproblems/constants/94a.html). The headline rounds **up** at 12 decimal places. The result is a self-published upper bound. It does not establish the exact optimum.

**Published on GitHub on 2026-12-12 15:48:25 UTC** · [Publication record](PUBLICATION.json) · [Source commit 51435fbe0124](https://github.com/deletfsi/c94-online-bin-packing/commit/51435fbe01249d42ea76484f963ae312faba1e76)

## What changed

We use [Kirschenman's v4 state machine](https://github.com/willk30/optimization-certificates/tree/5ce59e34645335e3b0a3c98030d94f0182ae010a/online-bin-packing-v4) with [Song's December 8 table](https://github.com/factory-yang-song/c94-online-bin-packing-certificates/tree/76b14218382542d081d7cf2c809994635f485afe/2026-12-08-1.570399837926). In each of large classes **309** and **312**, transfer exactly **1/300000** of the container quota from type 1 to type 2. Four rational entries change. Every cutoff, reserve, dual price and tiny-item factor stays fixed.

The old peak occurred in 15 rows. In each of them a binding offline pattern paid one unit per container for both types in these two classes. Increasing the pair share $d$ lowers each item's contribution $1/(1+d)$. Checking both bin families over all 3,000 rows gives **26 lower maxima, 2,974 equal and none higher**. The new peak is row 1568 on $(64/199,119/370)$, using neither adjusted class. [Recompute both patterns](v1/experiments/peaks.py).

| Certificate | Upper bound, rounded up | Additive term | Threshold rows |
| --- | ---: | ---: | ---: |
| [Kirschenman v4](https://github.com/willk30/c94-upper-bound-lean4/tree/9ccd0394952091f138edb11ebf2bed83c7e87043) | 1.570479158429 | 7,015 | 2,322 |
| [Feng, six classes](https://github.com/kelvinfkr/tao-94a-certificate-20261207/tree/93732c617e810fe988b2ea64f05034a0b3e72a02/multi) | 1.570479140232 | 7,015 | 2,322 |
| [Song](v1/results/song.txt) | 1.570399837926 | 8,778 | 3,000 |
| [This table · v1](v1/results/maximum.txt) | **1.570399602350** | **8,778** | **3,000** |

On December 12, 2026, the [problem page](https://teorth.github.io/optimizationproblems/constants/94a.html) lists Song with an asterisk for an unverified claim. We include it in the comparison. The [2,322-row comparison log](v1/results/feng.log) gives the exact differences for both Feng and Song.

The asymptotic coefficient is smaller by approximately $2.35575992153\times10^{-7}$ relative to Song. Feng's finite additive term is smaller. The asymptotic comparison concerns the coefficient, so it does not imply fewer bins on every individual input.

## Verify

From a clone of this repository, use a Bash shell with Python 3, a C11 compiler, GMP development headers and Lean via elan.

```bash
cd v1
sha256sum -c SHA256SUMS
bash replay.sh --both
bash regenerate.sh
bash lean-check.sh --fetch
```

The first replay computes both the original and modified tables with the upstream Python Fraction and C/GMP checkers. It compares their full traces byte for byte. The [formal project](v1/formal/) proves the guarantee separately in Lean 4.36.0 with Mathlib v4.36.0. Its [axiom report](v1/results/axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound` for the final theorems. External checker outputs are not assumptions of the proof.

## Versions and provenance

| Release | Research snapshot | Check records | Files |
| --- | --- | --- | --- |
| [v1](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v1) | Two large-class quota transfers | [UTC run log](v1/results/verification.json) | [Checksums](v1/SHA256SUMS) · [Sources](v1/NOTICE.md) |

Each version has its own directory and release tag. Later bounds can be added as `v2/`, `v3/` and so on while retaining previous snapshots. Verification times come from the execution clock. The GitHub release page records the publication time separately.

This work used AI assistance for parameter search, proof adaptation, computation and writing. The public materials include reproducible checks and do not claim independent review, registration or endorsement by the problem maintainers.
