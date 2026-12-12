# A revised container menu and threshold partition for online bin packing

[Full proof in Chinese](PROOF.zh-CN.md) · [Algorithm in Lean](formal/C94/Algorithm.lean) · [Theorem statements](formal/Solution.lean) · [Source attribution](NOTICE.md)

Write $I$ for any finite stream of real sizes in $(0,1]$ and $\mathrm{OPT}(I)$ for its minimum offline bin count. In the deterministic model with unit capacities and irrevocable placement, the algorithm below satisfies

$$
A(I)\le R\,\mathrm{OPT}(I)+8779,\qquad
R=\frac{157039494}{100000000}.
$$

The model and passage to the asymptotic ratio are in [Defs.lean](formal/C94/Defs.lean). This note explains the search and how to follow the formal proof.

## Search and structural changes

Start from the v1 certificate. An offline bin pattern gives an affine objective in the three prices for a fixed table. For this initial table the maximum of the row optima fell from about 1.570399602350 to 1.570399241343 after lowering $w$ by $1/2500000$ in rows 1564, 1568, 1623, 1625, 1628, 1643, 1657 and 1658. At that point 734 rows tied. Improving any one in isolation would leave the same maximum.

For an ordinary class put $\mu_j=\sum_i i\alpha_{ji}$ and use coordinates $z_{ji}=\alpha_{ji}/\mu_j$. They obey $\sum_i i z_{ji}=1$. At fixed prices a regular item has weight $\sum_i r_i z_{ji}$ for container charges $r_i$. For tiny items put $z_i=\alpha_i/B$. Each band then requires $\sum_i F_i z_i\ge1$, with guaranteed fills $F_i$ as below. Normalize the coordinates to recover container proportions. The search linearizes the remaining products about the current solution and minimizes weighted absolute changes subject to selected pattern inequalities and a trial maximum. A bounded C++ knapsack search returns violated patterns to the solver. Each restart projects the candidate back to rational shares and prices. The search is heuristic, including the choice of trial targets. Neither the solver status nor its estimated maximum enters a theorem.

Two changes to the design space were particularly useful.

1. Split $(1/3,6401/19200)$ at its midpoint $4267/12800$ and remove the redundant breakpoint $8/21$. This gives two local price vectors and a smaller upper bound on residual capacity in the first half. Coverage is checked again after the merge. The total stays at 3,000 scenarios.
2. Give small class 511, with interval $(1/5,401/2000]$, a new two-item container of reserve $401/1000$. Its share is $11709545007/314078987000000$. That breakpoint already occurs in the partition. Types 1 and 4 remain in use. No other support changes.

The final solution changes 85 large classes, 304 small classes and the tiny pool. The tiny fill increases to $162000000000000007/254403979469837190$. The extra type and the new proportions increase the rounded small-class allowance from 6,268 to 6,269. In selected rows a multiplier of at least one raises the tiny density used in the upper estimate. This reduces the number of positive-surplus proxies. Neither multipliers nor threshold prices are consulted at arrival time.

## What the two numbers mean

The [attained proxy value](experiments/witness.txt) is $P=1.57039493505753785244\ldots$. The whole-bin pattern uses one huge proxy, one class 250, one class 885, three class 896, four class 929, nineteen class 932 and three class 963. It leaves $43/7527643200$ for the tiny density and attains $P$ in rows 1639 and 1640. This is an extremum of a pricing relaxation. It gives no matching lower bound for the online problem.

Both checkers verify the pattern exactly. In the accelerated replay they can initialize 27 difficult rows with the value of this pattern, returning $\max(P,P_t)$ for those rows and the ordinary row maximum $P_t$ elsewhere. This is exact for the overall maximum because $P$ has an attaining witness. The [unseeded trace](results/maximum.trace) also records the individual maxima. The [fast trace](results/upper.trace) differs on 25 rows. Only the two witnessed rows attain the unseeded maximum.

Lean proves the slightly larger rational $R=1.57039494$ by covering the two pricing families for all thresholds. The formal proof does not require equality to the external maximum. With the common refinement of the two partitions, 2,482 segments receive a lower row bound and 519 receive a higher one. The maximum decreases.

[Exact reconstruction](rebuild.py) · [Search replay](experiments/design/run.sh) · [Rational comparisons](experiments/peaks.py)


## Placement rules

The [table](certificate/) cuts sizes into intervals $(b_j,b_{j-1}]$ with upper endpoint $h_j=b_{j-1}$. Class 1 is huge, 2 through 342 are large, 343 through 983 are small, and sizes at most $1/240$ enter 15 tiny bands. Each container has a reserved volume $V$. A bin holds at most one positive container ($V>1/2$) and one negative container ($V\le1/2$). Match only unpaired containers of opposite signs whose reserves sum to at most one. First means earliest bin. Break equal-volume ties by bin order.

1. **Huge.** Reserve the item's size and match the largest compatible negative. Open a new bin if needed. Pairing a temporary single makes it permanent.
2. **Small or tiny.** Fill the open container of this class or band. When one must be created, let $n_i$ and $n$ be the numbers of containers of type $i$ and of the whole pool. Choose the smallest positive-share type with $n_i\le\alpha_i n$. A small container of type $i$ reserves $ih_j$ for $i$ items. In a tiny band $(l,h]$ with reserve $T_i$, put $k_i=\lfloor T_i/h\rfloor$. Close after $k_i$ items if $lk_i>T_i-h$. Otherwise close once the load exceeds $T_i-h$.
3. **Matching these new containers.** A new negative first tries the first compatible positive. Failing that, it seeks the largest temporary large single of a class with pair quota available and $2h_j+V\le1$. Upgrade that single in place to a pending pair, reserving its actual size plus $h_j$. A new positive first tries the first compatible non-temporary negative, then the largest compatible temporary single. If no match succeeds, open a bin.
4. **Large.** Let $n$ be the class container count and $P$ the number of complete or pending pairs. Complete the most recently declared pending pair first. If none is pending and $P=\lfloor dn\rfloor$, form a single with the arriving size $s$ and match the largest compatible positive. An unmatched single becomes temporary in its own bin. When $P<\lfloor dn\rfloor$, try to place a pending pair of reserve $s+h_j$ next to the first compatible negative. Otherwise turn the largest temporary single of this class into a complete pair with the current item, reserving $s+h_j$. If neither works, start a pending pair in a new bin.

All choices use the present state and the current item. Reserve inequalities ensure capacity. Upgrades keep earlier items in place. See [Feasibility](formal/C94/Feasibility.lean) and [Invariants](formal/C94/Invariants.lean).

## Charging the online packing

An unpaired positive and an unpaired negative in the final state have total reserve strictly above one. Otherwise the later placement or upgrade would have found a match. By [Separation](formal/C94/Separation.lean), choose $t$ strictly between the largest residual of any unpaired positive and the smallest reserve of any unpaired negative, adjoining 0 and $1/2$ respectively. Avoid finitely many exceptional points. This is a proof choice after the stream ends.

For the row $x<t<y$ with prices $u,v,w$, a positive pays one if $V\ge1-t$ and $w$ otherwise. A negative pays one if $V>t$ and $1-w$ otherwise. This covers every unpaired bin and every paired bin. Pass charges to items using the quota deviations and a separate treatment of the large class containing $t$.

| Argument | Source | Uniform allowance |
| --- | --- | ---: |
| Small-class count deviations and one unfinished container per pool | [Pools](formal/C94/Pools.lean) | 6,269 |
| Tiny fill guarantee $\max(T_i-h,lk_i)$ and rounding | [Accounting](formal/C94/Accounting.lean) | $15\cdot 3\cdot 10=450$ |
| Large classes, $0\le dn-P\le 2$ and at most four pending pairs per class | [QuotaMachine](formal/C94/QuotaMachine.lean), [AnchorDiscount](formal/C94/AnchorDiscount.lean) | $341\cdot6=2046$ |
| Threshold class, with companion charges counted once | [Suffix](formal/C94/Suffix.lean), [ThresholdClass](formal/C94/ThresholdClass.lean) | 14 |

For the threshold class let $a=1-d$. The checked constraints include $(1+d)u+aw\ge1$, $du+v\ge1$ and $av+2du+d(1-w)\ge1$. The suffix argument starts at the last state with no temporary single above $t$. It bounds the final number of temporary singles by $az+2$ and the number of paired or high-item double containers by at least $dz-2$, where $z$ counts additional containers in the class. Applying the constraints on the prefix and suffix gives the final allowance. Thus total item weight $W$ satisfies $A(I)\le W+8779$.

## Bounding every offline bin

In a row with tiny weight per unit volume $\rho$, a huge item of size at least $1-t$ costs one and leaves capacity less than $y$. Use fixed charge and capacity $(e,c)=(1,y)$ and the restricted proxy list. For all other bins take $(e,c)=(0,1)$ and the full list. A discrete proxy $(s_i,h_i')$ uses a strict lower endpoint for size and an upper bound on the item's weight. The threshold split and anchor discount create additional proxies. A valid upper estimate is

$$
e+c\rho+\max_{\sum_i m_i s_i<c,\;m_i\in\mathbb{Z}_{\ge0}}
\sum_i m_i(h_i'-\rho s_i).
$$

The strict inequality follows from the open lower endpoints and also holds when the discrete part is empty. Discard nonpositive gains and dominated proxies, then branch on integer multiplicities in decreasing gain density. With remaining capacity $c'$, the largest multiplicity is $\lceil c'/s_i\rceil-1$. The best remaining gain density times $c'$ bounds every continuation.

The external exact programs compute the row maxima. Lean checks bounds with proved conservative integer arithmetic and checked subdivisions. Follow [PriceKnapsack](formal/C94/PriceKnapsack.lean), [PriceRows](formal/C94/PriceRows.lean), [PricingCert](formal/C94/PricingCert.lean) and [CertG2](formal/C94/CertG2.lean). Every eligible threshold is covered. Each offline bin therefore costs at most $R$, giving $W\le R\,\mathrm{OPT}(I)$. Divide the bound by the optimum and take the limsup as the optimum grows. The additive term vanishes. Taking the infimum over feasible algorithms gives $C_{94}\le R$.
