# Two quota changes for online bin packing

[Full proof in Chinese](PROOF.zh-CN.md) · [Algorithm in Lean](formal/C94/Algorithm.lean) · [Theorem statements](formal/Solution.lean) · [Source attribution](NOTICE.md)

Write $I$ for any finite stream of real sizes in $(0,1]$ and $\mathrm{OPT}(I)$ for its minimum offline bin count. In the deterministic model with unit capacities and irrevocable placement, the algorithm below satisfies

$$
A(I)\le R\,\mathrm{OPT}(I)+8778,\qquad
R=\frac{215804999603163010344655795221312874335222354884581207573}{137420436989593456794982737720539207538000000000000000000}.
$$

The model and passage to the asymptotic ratio are in [Defs.lean](formal/C94/Defs.lean). This note explains the search and how to follow the formal proof.

## Locating the improvement

Use the v4 algorithm and Song's December 8 table. In each of classes 309 and 312, increase the proportion $d$ of two-item containers by $\epsilon=1/300000$ and decrease the single-item proportion by the same amount. These are fractions of **containers**. Rebuild the exact table with [rebuild.py](rebuild.py).

The old maximum is attained in rows 1769 through 1783, counting from zero. A common pattern in the offline pricing relaxation has one item from each adjusted class and 2, 5 and 5 items from classes 612, 862 and 854. Their lower size endpoints leave $7/1171200$ units of capacity. In these rows both container charges are one and the anchor discount is inactive for the adjusted classes. The contribution per item in either class falls by

$$
\frac{1}{1+d}-\frac{1}{1+d+\epsilon}
=\frac{\epsilon}{(1+d)(1+d+\epsilon)}.
$$

The direction only predicts a decrease for this pattern. The full pricing run confirms that 26 of the 3,000 maxima decrease and the remaining 2,974 stay fixed. The new bottleneck, row 1568, contains a huge-item proxy of weight $w$, one item of class 228, two of class 866, twenty of class 882 and one of class 890. The residual capacity is

$$
1-\left(\frac12+\frac{407}{1200}+\frac2{131}+\frac{20}{144}+\frac1{150}\right)=\frac1{94320}.
$$

Pricing the residual at the row's tiny-item rate gives exactly $R$. [peaks.py](experiments/peaks.py) checks both witnesses. The new witness uses neither changed class. Holding every other entry fixed, no further change to just these two quotas can lower this pricing maximum. This observation concerns a relaxation of offline bin weights. It supplies no adversarial input or lower bound on the optimal online ratio.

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
| Small-class count deviations and one unfinished container per pool | [Pools](formal/C94/Pools.lean) | 6,268 |
| Tiny fill guarantee $\max(T_i-h,lk_i)$ and rounding | [Accounting](formal/C94/Accounting.lean) | $15\cdot 3\cdot 10=450$ |
| Large classes, $0\le dn-P\le 2$ and at most four pending pairs per class | [QuotaMachine](formal/C94/QuotaMachine.lean), [AnchorDiscount](formal/C94/AnchorDiscount.lean) | $341\cdot6=2046$ |
| Threshold class, with companion charges counted once | [Suffix](formal/C94/Suffix.lean), [ThresholdClass](formal/C94/ThresholdClass.lean) | 14 |

For the threshold class let $a=1-d$. The checked constraints include $(1+d)u+aw\ge1$, $du+v\ge1$ and $av+2du+d(1-w)\ge1$. The suffix argument starts at the last state with no temporary single above $t$. It bounds the final number of temporary singles by $az+2$ and the number of paired or high-item double containers by at least $dz-2$, where $z$ counts additional containers in the class. Applying the constraints on the prefix and suffix gives the final allowance. Thus total item weight $W$ satisfies $A(I)\le W+8778$.

## Bounding every offline bin

In a row with tiny weight per unit volume $\rho$, a huge item of size at least $1-t$ costs one and leaves capacity less than $y$. Use fixed charge and capacity $(e,c)=(1,y)$ and the restricted proxy list. For all other bins take $(e,c)=(0,1)$ and the full list. A discrete proxy $(s_i,h_i')$ uses a strict lower endpoint for size and an upper bound on the item's weight. The threshold split and anchor discount create additional proxies. A valid upper estimate is

$$
e+c\rho+\max_{\sum_i m_i s_i<c,\;m_i\in\mathbb{Z}_{\ge0}}
\sum_i m_i(h_i'-\rho s_i).
$$

The strict inequality follows from the open lower endpoints and also holds when the discrete part is empty. Discard nonpositive gains and dominated proxies, then branch on integer multiplicities in decreasing gain density. With remaining capacity $c'$, the largest multiplicity is $\lceil c'/s_i\rceil-1$. The best remaining gain density times $c'$ bounds every continuation.

The external exact programs compute the row maxima. Lean checks bounds with proved conservative integer arithmetic, subdivisions and exact rational fallback. Follow [PriceKnapsack](formal/C94/PriceKnapsack.lean), [PriceRows](formal/C94/PriceRows.lean), [PricingCert](formal/C94/PricingCert.lean) and [CertG2](formal/C94/CertG2.lean). Every eligible threshold is covered. Each offline bin therefore costs at most $R$, giving $W\le R\,\mathrm{OPT}(I)$. Divide the bound by the optimum and take the limsup as the optimum grows. The additive term vanishes. Taking the infimum over feasible algorithms gives $C_{94}\le R$.
