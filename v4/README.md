# C94 Temporal · v4

**WU** · 13 Dec 2026

[Global theorem](formal/endpoint/Finish.lean) · [Statement](formal/endpoint/Certificate.lean) · [Proof in Chinese](PROOF.zh-CN.md) · [Axiom audit](results/review.log) · [Attribution](NOTICE.md)

For every finite input $I$ of real sizes in $(0,1]$, our deterministic online algorithm uses unit bins and satisfies

$$
 A(I) \le \frac{1569455043498}{10^{12}}\,\mathrm{OPT}(I)+12350.
$$

The additive allowance is independent of the input. It vanishes in the asymptotic ratio, giving **$C_{94} \le 1.569455043498$** in the [classical model](https://teorth.github.io/optimizationproblems/constants/94a.html). Small inputs need not have that ratio. The optimal constant remains open. OpenAI Codex assisted with the design, proofs, code, verification and text. This is a self-published result.

## What changed

When a new positive container from a small or tiny pool arrives, [placePos](formal/C94/Algorithm.lean) first looks for a fitting non-temporary negative partner. It now selects the one with largest reservation in that tier. Temporary singles still have lower priority. For two eligible reservations of 0.30 and 0.37 and an arriving reservation of 0.60, taking 0.37 leaves the 0.30 slot for a later 0.70.

A seven-item example isolates this change with the v4 parameters fixed. For three items of size 81/640, two of size 81/320 and two of size 7/10, the first-fitting rule uses four bins and the new rule uses three. Run `python3 verify/priority_example.py` from this directory.

The global proof uses the order constraint on all prefixes. For one pool take thresholds $t<q$ and partition the relevant negative reservations into $X$ at most $t$ and $Y$ in $(t,q]$. If a $Y$ is waiting, a newly created ordinary positive of reservation at most $1-q$ cannot choose an $X$ over it. The [prefix potential](formal/C94/Barrier.lean) counts discounted matches to $X$ and subtracts credit for matched $Y$. While a $Y$ waits, it cannot increase. When none waits, quota discrepancies bound it. [Accounting](formal/C94/Temporal.lean) combines the resulting charges with the other pools. The additional allowance of 3,572 bins brings the total to 12,350.

The proof partitions a separating threshold into 3,000 intervals. Each interval has two proxy knapsacks, one for a full offline bin and one for the space left by a designated large item. The real-to-finite reduction and [integer certificates](formal/C94/Packets.lean) are proved inside Lean. [Assembly](formal/endpoint/Assemble.lean) identifies both projections of the 100 blocks of 30 records. [Coverage](formal/endpoint/Connection.lean) relates them to the real menus. The input sizes remain arbitrary reals.

## Rebuild the proof

Use 64-bit Linux, Bash, Python 3.10 or later and elan. The toolchain and the Mathlib revision are pinned to 4.36.0. The first run needs network access for dependencies. From the repository root run

```bash
cd v4
sha256sum -c --quiet SHA256SUMS
bash check_lean.sh --fetch
```

The script fetches compiled Mathlib dependencies, builds C94, then compiles the endpoint modules from source in a temporary directory and checks 51 base declarations and 12 upper-bound declarations. Use `JOBS=3 bash check_lean.sh --fetch` for parallel row verification if memory permits. With dependencies present, omit `--fetch`. Running only `lake build C94` stops before the numerical endpoint. The [manual workflow](../.github/workflows/verify-v4.yml) starts from a fresh checkout.

[Definitions](formal/C94/Defs.lean) specify the deterministic state machine, admissible steps, offline optimum and limiting ratio. Check the following declarations in the namespace `C94.Temporal.Speed`.

| Declaration | Conclusion |
| --- | --- |
| `coverage_proved` | All required integer certificates cover the corresponding menus. |
| `global_result` | No relocation, feasible packing, the additive bound and both asymptotic conclusions. |
| `endpoint` | The upper bound on `Constant94a.C94`, without numerical hypotheses. |

The [audit](formal/endpoint/Review.lean) prints the statement and dependencies. The only axioms reported for the endpoint are `propext`, `Classical.choice` and `Quot.sound`. The [base log](results/lake-recheck.log) records a cached base build. The [upper-bound log](results/review.log) contains the relevant output of the original broader audit. This release retains the theorem sources through Finish and restricts the audit driver to the upper bound. The earlier conditional lemma in [Target.lean](formal/C94/Target.lean) concerns a slightly smaller rational value. The global theorem uses the displayed outward rational and proves coverage directly. No result from the search, Python or C is an assumption of that theorem.

## Replay the arithmetic

With GCC, GMP development headers and Python, from this directory run

```bash
bash verify.sh
```

The script checks the quota vectors, cutoffs, reserves and dual rows against the Lean data, checks packing examples and compares the 3,000-row traces from Python fractions and C/GMP byte for byte with [rows.trace](results/rows.trace). The exact rational witness for the relaxed proxy problem occurs in the residual menu at zero-based row 2706. The columns report the larger of this witness and each row optimum. Equal entries do not imply equal row optima. Two negative controls must be rejected, on rows 0 and 1342 respectively. See the [replay log](results/replay.log) and [machine-readable summary](results/verification.json). The Python simulator is illustrative. The formalized algorithm is defined in Lean.

To reproduce the final search pass from [the saved intermediate table](search/start/), use g++ with C++17, NumPy 2.3.5, SciPy 1.17.0 and highspy 1.16.1. Run `OPENBLAS_NUM_THREADS=1 bash search/replay.sh`. It compares all eight output files with the release. Numerical search can vary by platform and is optional for verifying the proof.

This repository's release number v4 is separate from Will Kirschenman's original v4. See [NOTICE.md](NOTICE.md) for the changes from v3 and the contributions of Kirschenman, Song, Martin and the Advanced Harmonic authors.
