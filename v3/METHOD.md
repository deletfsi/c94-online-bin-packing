# Refining the pricing intervals near one third for online bin packing

[Full proof in Chinese](PROOF.zh-CN.md) · [Algorithm in Lean](formal/C94/Algorithm.lean) · [Theorem statements](formal/Solution.lean) · [Source attribution](NOTICE.md)

Write $I$ for any finite stream of real sizes in $(0,1]$ and $\mathrm{OPT}(I)$ for its minimum offline bin count. In the deterministic model with unit capacities and irrevocable placement, the algorithm below satisfies

$$
A(I)\le R\,\mathrm{OPT}(I)+8779,\qquad
R=\frac{15703898}{10000000}.
$$

The model and passage to the asymptotic ratio are in [Defs.lean](formal/C94/Defs.lean). This note explains the search and how to follow the formal proof.

## Why the first interval above one third matters

Write $u,v,w$ for the three prices on a row with left endpoint $1/3$ and right endpoint $y$. Let $d$ be the double-container fraction of class 342. The residual-capacity pattern with one class 342 proxy requires $1+u+\rho(y-1/3)\le R$. The pair constraint gives $v\ge1-du$. Shrinking the first interval relaxes the former restriction and can reduce the contribution of $2v$ to the whole-bin family.

The [refinement](experiments/refine.py) replaces v2 rows 1855 through 1859 by 8, 4, 2, 2 and 3 equal parts, respectively. It merges 14 adjacent pairs across redundant breakpoints with the same class and prices. The width of the first row above one third falls from $1/38400$ to $1/307200$. All 3,000 rows are checked again. The index convention starts at zero.

The search uses normalized shares $z_i=\alpha_i/\sum_j j\alpha_j$ for ordinary classes and $z_i=\alpha_i/B$ for tiny items. Two successive linearized searches add high-weight patterns to the constraints. They rationalize the new shares, repair pricing inequalities and then raise some tiny density multipliers to reduce enumeration. The [script](experiments/search.sh) starts from v2 and uses the same solver code. Search tolerances and stopping limits have no role in the final proof. In all, 97 large classes, 298 small classes and the tiny pool change proportions. The supports are unchanged. The guaranteed tiny fill is $2429999999999999825/3816045269995115214$.

## Exact maximum and rounding

In the last row the gap has capacity $1/2$ and fixed charge 1. The proxies for classes 321, 612, 733 and 868 leave $649/851200$ unfilled. Pricing that remainder at the row's tiny density gives [the exact maximum](experiments/witness.txt) $P=1.570389786228361517\ldots$. Replacing class 321 by class 342 leaves $79/42560$ and gives a [smaller value](experiments/seed.txt) $S$ differing by about $1.297\times10^{-17}$. The first floating-point search missed the distinction.

For indices 1500 through 1799 the checkers return $\max(S,P_t)$ for the row optimum $P_t$. Elsewhere they return $P_t$. Both programs verify the two patterns exactly. All the other row bounds are at most $S$ and row 2999 attains $P$. The global maximum is exact. The proxy maximum need not be attained by an online input. Lean independently proves the rational coefficient $1.5703898$.

## A restriction on price changes

Keep the v2 size boundaries, pricing rules, row beginning at $1/3$, final row and the four v2 share vectors 511, 612, 719 and 853. The remaining share vectors may vary. At a target at most 1.57002, take $d$ as the class 342 double-container share. The gap and pair conditions give $u\le0.57002$ and $du+v\ge1$. Discard the nonnegative residual charge from two whole-bin patterns and a final gap pattern.

| Row and family | Proxies with multiplicity | Free volume |
| --- | --- | --- |
| $1/3$, whole | $2$ high 342, one each of 511, 612, 853 | $1/14520$ |
| $1/3$, whole | huge, high 342, 612, 719 | $1/960$ |
| Final, gap | 342, 612, five of 853 | $1/2904$ |

The final gap charges at least $d/(1+d)$ for class 342. For all other contributions check both endpoints of affine prices in $w$. The [fraction calculation](experiments/obstruction.py) supplies the rational coefficients of the [reduced inequalities](experiments/Obstruction.lean). The latter Lean lemma proves their incompatibility by deriving both $w>0.7862$ and $w<0.7862$. This restriction concerns the specified certificate family only. It gives no lower bound on the unrestricted online problem. The v3 table changes all four vectors.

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

The external exact programs bound each row and compute the global maximum. Lean checks bounds with proved conservative integer arithmetic and checked subdivisions. Follow [PriceKnapsack](formal/C94/PriceKnapsack.lean), [PriceRows](formal/C94/PriceRows.lean), [PricingCert](formal/C94/PricingCert.lean) and [CertG2](formal/C94/CertG2.lean). Every eligible threshold is covered. Each offline bin therefore costs at most $R$, giving $W\le R\,\mathrm{OPT}(I)$. Divide the bound by the optimum and take the limsup as the optimum grows. The additive term vanishes. Taking the infimum over feasible algorithms gives $C_{94}\le R$.
