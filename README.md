# An asymptotic competitive ratio of at most 1.569206000001 for deterministic online bin packing

WU ([deletfsi](https://github.com/deletfsi))

For unit-capacity bins and arbitrary finite sequences of real item sizes in (0, 1], there exists a deterministic online algorithm that never relocates an item and always produces a feasible packing using at most 1.569206000001 times the offline optimum plus 7919 bins. The infimum of asymptotic competitive ratios over feasible deterministic online algorithms is at most 1.569206000001.

The state machine observes one item at a time. Its invariant requires that each transition add that item to a single bin or create a singleton bin. For each fixed offline optimum n, the ratio uses the supremum over all sequences with that optimum, followed by the limit superior as n tends to infinity.

The witness is the V6-C machine `C94.Cert.c94`. A temporal matching rule, quota tables and time-dependent charges lead to two price checks on each of 3,000 intervals. The Lean proof discharges the coverage condition, proves a weight bound on each feasible offline bin and bounds the additive loss using the finite geometry of packing pools. The [final proof](Solution.lean) projects the global inequality and V6-C guarantees from [WU6.proved6](Results6.lean). See the [original proof guide](https://github.com/deletfsi/c94-online-bin-packing/tree/7fb098dcc2a09a6dd4c75fe4125a3888adafb3ee/v6/README.md) and [problem 94a](https://teorth.github.io/optimizationproblems/constants/94a.html).

## Scope and verification

The comparison selects the existential finite guarantee and the global upper bound. It does not certify equivalence with a simulator, optimality of the coefficient, conditional improvements, or the earlier V4 and V4.1 implementations.

The [statement](Challenge.lean) imports only Mathlib modules. Its deliberate proof holes specify the tasks for Comparator. The [proof](Solution.lean) uses the included Lean sources. [Comparator](comparator.json) checks `WU6.online_packing_bound`. Its only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

With Lean 4.36.0 and the committed dependency manifest, run the following from the project root.

```sh
lake exe cache get $(git grep -h '^public import Mathlib[.]' -- '*.lean' | awk '{print $3}' | sort -u)
lake build Challenge Solution
lake comparator --config comparator.json
```

The GitHub workflow calls the full Palomar mechanical preflight on the exact branch commit. A successful run is distinct from a public registration. This branch is a standalone verification snapshot. It is not intended to be merged into the multiversion release tree.

## Provenance

Will Kirschenman, author of the underlying model and verification code, reported a full replay of the original v6 release and checked the statement against the model at https://github.com/teorth/optimizationproblems/pull/800#issuecomment-7687109693. This report concerns the original release. No peer review of this snapshot is claimed.

WU used OpenAI Codex in the research, formalization, checks, and presentation. See [metadata](formalization.yaml) and [credit and licensing](NOTICE.md). The project license is [Apache-2.0](LICENSE). Upstream rights and notices are preserved.
