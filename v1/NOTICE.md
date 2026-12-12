# Sources and modifications

This is an AI-assisted adaptation, released for public inspection. The upstream authors have not been asked to endorse it. The included license and attribution files apply to their respective components.

## Algorithm and verification programs

Will Kirschenman, [A smaller upper bound for classic online bin packing, v4](https://github.com/willk30/optimization-certificates/tree/5ce59e34645335e3b0a3c98030d94f0182ae010a/online-bin-packing-v4), 2026. See [MIT license](notices/LICENSE-KIRSCHENMAN).

- `verify/exact.py` and `verify/v4.c` come from the pinned version unchanged. The streaming example `verify/pack.py` adapts its simulator, uses the v4 rules with this table and omits the historical modes and volume tests.
- The method notes explain the v4 analysis for the modified parameters. A predecessor is [Advanced Harmonic](https://arxiv.org/abs/1707.01728) by Balogh, Békési, Dósa, Epstein and Levin.

## Parameter table

Yang Song, [A re-optimized parameter table with a lower tiny cutoff](https://github.com/factory-yang-song/c94-online-bin-packing-certificates/tree/76b14218382542d081d7cf2c809994635f485afe/2026-12-08-1.570399837926), 2026. The files in `baseline/`, `results/song.txt` and `results/song.trace` are the reference certificate, summary and row maxima. See [Song's notice](notices/NOTICE.md) and [included upstream license](notices/LICENSE-UPSTREAM). The revised `certificate/` changes four entries in `proportions`. The replay scripts regenerate the modified files and the new row maxima.

Earlier data and software are credited to Karyamsetty Martin, [online-bin-packing-bounds](https://github.com/ksnmartin/online-bin-packing-bounds/tree/9f3bdaf840a33f5c373c44426aa11e3868b93a20). See the [upstream notice](notices/UPSTREAM-NOTICE), [license](notices/UPSTREAM-LICENSE) and [data license](notices/UPSTREAM-DATA-LICENSE.md), including [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for applicable data.

## Formal proof

Copyright 2026 Will Kirschenman. [c94-upper-bound-lean4](https://github.com/willk30/c94-upper-bound-lean4/tree/9ccd0394952091f138edb11ebf2bed83c7e87043), [Apache License 2.0](formal/LICENSE). The algorithm and the general feasibility and accounting arguments are inherited. Modified source files are marked. The following changes reinstantiate the proof for this table.

- Omit the exercise target. State the new theorems in `Solution.lean`, including exact comparisons with Song and Feng. Extend `ProofAudit.lean`.
- Narrow Mathlib imports in `Defs.lean` while retaining the model. Update certificate data, validation, bounds and split computations in CertData, CertTable, CertMaster, CertDuals, PricingExec, CertG2 and CertG2Check0 through CertG2Check4.
- Divide the original pricing proof into Price modules and PricingCert. Adjust imports, auxiliary lemmas, simplification and reduction steps.
- Adapt generation and consistency scripts to 984 class boundaries, 3,000 dual rows, the new rationals and the computational partition. References to the earlier published table in inherited source comments are historical. The declarations embedded in this release determine the certified instance.

## Comparison only

Kairui Feng, [six-class certificate](https://github.com/kelvinfkr/tao-94a-certificate-20261207/tree/93732c617e810fe988b2ea64f05034a0b3e72a02/multi), [discussion of 94a in PR 621](https://github.com/teorth/optimizationproblems/pull/621). The optional comparison script reads the pinned upstream and comparison revisions from two checkouts. The comparison is separate from the construction.

The [problem page](https://teorth.github.io/optimizationproblems/constants/94a.html) tracks public claims and their review status. Comparisons use the classical one-dimensional model and the cited versions. This repository makes no claim of exhaustive priority.
