# WU v4.1 · A sharper finite guarantee for online bin packing

**WU · 13 December 2026** · [中文证明](PROOF.zh-CN.md) · [Lean endpoints](formal/Global41.lean) · [Verification record](results/verification.json) · [Attribution](NOTICE.md)

For the deterministic [v4 algorithm](../v4/formal/C94/Algorithm.lean), every finite sequence $I$ of real item sizes in $(0,1]$ satisfies

$$
A(I)\le \frac{1569455043497823049}{10^{18}}\,\mathrm{OPT}(I)+8778.
$$

Bins have capacity one. Each arrival is assigned irrevocably without knowledge of future items. The algorithm and all table entries are unchanged. The improvement concerns the proof of its worst-case guarantee. On a given input, v4 and v4.1 produce the same packing.

| Published guarantee | Asymptotic upper bound | Additive constant |
| --- | ---: | ---: |
| [v3](../v3/README.md) | 1.5703898 | 8,779 |
| [v4](../v4/README.md) | 1.569455043498 | 12,350 |
| **v4.1** | **1.569455043497823049** | **8,778** |

The constant decreases by **3,572** (28.92%). The difference in the two published coefficients is $176951/10^{18}$. Finer upward rounding accounts for that difference. Both round upward to the same twelve decimal places. [Result41.lean](formal/Result41.lean) proves the exact difference between the two affine bounds.

## Why the additive constant drops

The old proof used an allowance of 8,778 for static rows, with up to 3,572 extra for the temporal rows. We retain the static argument. On every active row the following three changes pay for the full temporal correction.

1. **Ordinary large classes.** The pair-count and item-count losses are each at most 2. Their sum gives 4 in place of 6. The threshold class has a separate, unchanged charge. The improvement in the table-wide estimate is $2\cdot341=682$. See [SharpDeviation.lean](formal/SharpDeviation.lean) and [SharpPools.lean](formal/SharpPools.lean).
2. **Small classes.** For a class with $m$ allowed group sizes, the saving is at least $0.53(m-1)$. There are 641 classes and the sum of $m$ is 3,422. This saves $0.53(3422-641)=1473.93$. The argument below uses two inequalities checked on every class in [PoolGeometry.lean](formal/PoolGeometry.lean).
3. **Temporal correction.** Quota deviations sum to zero. Subtract the smallest token value before bounding the sum, so one type costs nothing. The prefix induction adds at most one more discount $d$. The correction per pool is at most $(m-1)(d+g)+d$. The active grids have $g\le 11/20$ and $d\le7686/50000$. The 641 small pools and 15 tiny bands have 3,572 types in total. Hence the sum is at most $3572(7686/50000+11/20)-656(11/20)=2152.88784$. See [SharpPenalty.lean](formal/SharpPenalty.lean).

The savings total 2,155.93 and exceed 2,152.88784. [SharpAccounting.lean](formal/SharpAccounting.lean) proves the comparison exactly. This makes **8,778** sufficient in both branches. No optimality claim is made for this additive constant.

### The small-class estimate

Let $S$ be the allowed sizes of a group, $J=\max S$, $m=|S|$, $u$ the class upper endpoint and $\alpha_i$ its quotas. Write $\mu=\sum_i i\alpha_i$, $r_i$ for a group charge, $\rho=\sum_i\alpha_i r_i$ and $z=\rho/\mu$. Then $1\le\mu\le J$ and $0\le\rho\le1$. Set

$$
X=J-1+\sum_{i\in S}(J-i),\qquad Y=\tfrac{53}{100}(m-1).
$$

The table checks give $Ju\ge 3/4$ and $X\ge YJ$. Choose $k$ minimizing $c_i=r_i-iz$. The deviations $e_i=n_i-\alpha_i\sum_j n_j$ sum to zero and satisfy $e_i\le1$. Centering at $c_k$ bounds the deviation sum by $\sum_{i\ne k}(c_i-c_k)$. The unfinished group costs at most $z(J-1)$. Keeping $K=r_k+z(J-k)$ in the resulting estimate bounds the total deficit by

$$
(m-1)(1-K)+zX.
$$

For an active threshold $t\le 349/1000$, either $ku>t$ and $r_k\ge11/20$, or $ku\le t$ and $k\le0.47J$. In both cases $K\ge0.53\rho$. Also $X\ge Y\mu$ implies $zX+Y(1-\rho)\le X/\mu$. Combining the two savings yields $(m-1)+X/\mu-Y$. This proves the claimed reduction uniformly, including $m=1$.

## How the coefficient is checked

[FinePrice.lean](formal/FinePrice.lean) keeps the original compressed integer options and checks the smaller numerator at scale $10^{18}$. [FineRows.lean](formal/FineRows.lean) combines 78 blocks into two tests for each of the 3,000 rows. [SharpTransfer.lean](formal/SharpTransfer.lean) carries the active grid restrictions from the chosen midpoints to the real separating thresholds. It reuses the original [coverage theorem](../v4/formal/endpoint/Finish.lean). All item sizes and all finite input sequences are quantified in [Statement41](formal/Result41.lean).

A [negative control](formal/BoundaryTest.lean) checks the residual-capacity test at Part36, index 15 (global row 2706, zero-based). It passes at numerator 1569455043497823049 and fails one unit lower. This diagnoses the compressed certificate only. The v4 [exact proxy witness](../v4/verify/peak.py) is approximately 1.56945504349782304637. Neither calculation gives a lower bound on online bin usage.

## What prevents 1.56 for this algorithm

A separate construction gives a lower bound on **this fixed algorithm**. Add $1/4240000$ to each of

$$
1/2,\quad 1/3,\quad 101/1000,\quad 19/320,\quad 1/159.
$$

One copy has load $847999/848000$. For $n$ copies the offline optimum is $n$, since each copy fits and has one item larger than half a bin. [Floor.lean](formal/Floor.lean) counts containers whose reservations exceed one half. [Knock.lean](formal/Knock.lean) computes a rational lower charge for the five items. [Lower41.lean](formal/Lower41.lean) shows that every permutation of the copies costs at least this charge times $n$ minus a fixed constant. Taking the limit gives

$$
1.569453308546379342<R_\infty(A_{\mathrm{v4}})\le1.569455043497823049.
$$

Only the right endpoint bounds the optimum $C_{94}$ from above. The lower endpoint does not bound the infimum over all online algorithms from below.

[GlobalCuts.lean](formal/GlobalCuts.lean) proves a separate necessary condition for **well-formed tables retaining the v4 transition rules, breakpoints and large/small class indices**. To achieve a ratio at most 1.56, at least 146 distinct classes among 2–983 must change. For 1.55 the count is at least 185. A change means a different pair quota for a large class, or a different allowed group-size set or quota for a small class. The witnesses are disjoint sets of class indices. Meeting these counts alone does not guarantee either target.

## Reproduction

Use 64-bit Linux, Bash, Python 3.10+ and elan. Keep the [v4 directory](../v4) in the same checkout. Lean and Mathlib are pinned to v4.36.0 through the [toolchain](../v4/formal/lean-toolchain) and [manifest](../v4/formal/lake-manifest.json).

```bash
git clone --branch v4.1 https://github.com/deletfsi/c94-online-bin-packing.git
cd c94-online-bin-packing/v4.1
bash check_lean.sh --fetch
python3 replay.py
```

The first build downloads dependencies. With Lake dependencies already installed, omit `--fetch`. With a matching Lean and an absolute `LEAN_PATH` for Mathlib already configured, use `--env`. The default is two parallel Lean processes with one thread each. Set `JOBS=1` for a smaller memory footprint.

[build.py](build.py) compiles all 313 project modules into a new temporary directory. It checks the [base audit](results/base.log), [v4 audit](results/v4.log) and [v4.1 audit](results/review.log). The final theorem has no external certificate assumption. The audit accepts only `propext`, `Classical.choice` and `Quot.sound`, or no axioms. [replay.py](replay.py) independently recomputes the compressed integer inequalities and arithmetic checks. Its output is never supplied to Lean. See the [original replay](../v4/verify.sh) for the Python and C/GMP comparison using the underlying v4 data.

This release is self-published. Independent review is welcome. The previous [94a submission](https://github.com/teorth/optimizationproblems/pull/782) concerns v4.
