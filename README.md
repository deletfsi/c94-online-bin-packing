# Two finite and asymptotic guarantees for deterministic Temporal online bin packing

WU ([deletfsi](https://github.com/deletfsi))

For finite sequences of real item sizes in (0, 1] and unit-capacity bins, the v4 analysis gives an irrevocable feasible packing using at most 1.569455043498 times the offline optimum plus 12350 bins. The v4.1 analysis gives at most 1.569455043497823049 times the optimum plus 8778 bins. Each coefficient is an upper bound on the infimum of asymptotic competitive ratios for deterministic online bin packing.

The [v4 argument](https://github.com/deletfsi/c94-online-bin-packing/tree/4d6155322c51c257099614de60bbb3f4cad68f93/v4/PROOF.zh-CN.md) accounts for a temporal matching rule with a prefix potential. It verifies the price bound on 3000 real intervals. The [v4.1 argument](https://github.com/deletfsi/c94-online-bin-packing/tree/8a26e11dbe87afeedb08d955a566f68d88fbc332/v4.1/PROOF.zh-CN.md) refines the accounting and rounding for the same table. The additive allowance decreases by 3572 bins.

The v4 theorem uses [the original v4 endpoint](Finish.lean). The v4.1 theorem uses [the refined endpoint](Global41.lean). Both supply the same machine `C94.Cert.c94` and prove coverage inside Lean. Each bound is checked against the independent real-item definition of [94a](https://teorth.github.io/optimizationproblems/constants/94a.html).

## Scope and verification

The two existence statements have separate proofs with the same concrete witness. The comparison makes no claim of simulator equivalence or optimality. The lower-bound examples and the later v6 algorithm are outside its scope.

The [statement](Challenge.lean) imports only Mathlib modules. Its deliberate proof holes specify the tasks for Comparator. The [proof](Solution.lean) uses the included Lean sources. [Comparator](temporal-v4-v41.json) checks `WUTemporal.packing_v4`, `WUTemporal.packing_v41`. Its only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

With Lean 4.36.0 and the committed dependency manifest, run the following from the project root.

```sh
lake exe cache get $(git grep -h '^public import Mathlib[.]' -- '*.lean' | awk '{print $3}' | sort -u)
lake build Challenge Solution
lake comparator --config temporal-v4-v41.json
```

The GitHub workflow calls the full Palomar mechanical preflight on the exact branch commit. A successful run is distinct from a public registration. This branch is a standalone verification snapshot. It is not intended to be merged into the multiversion release tree.

## Provenance

Will Kirschenman, who contributed the underlying model and checkers, reported a separate replay of v4 at https://github.com/teorth/optimizationproblems/pull/782#issuecomment-7676105372. The v4.1 release has an author-run verification record. No independent review of this joint snapshot is claimed.

WU used OpenAI Codex in the research, formalization, checks, and presentation. See [metadata](formalization.yaml) and [credit and licensing](NOTICE.md). The project license is [Apache-2.0](LICENSE). Upstream rights and notices are preserved.
