# WU verification snapshot

WU applies Apache-2.0 to the Lean proof and supporting material under WU’s control in this verification snapshot. The original release, other versions and third-party terms remain unchanged. The original notice below refers to the source release. Its formal/LICENSE is the LICENSE at this snapshot’s root. The MIT, Apache-2.0 and CC BY 4.0 notices in notices/ retain their original scope.

This version brings endpoint modules into Lake’s source layout, ports legacy files to the Lean module system, and adds an independent comparison statement plus a proof projecting the V6-C guarantee. Pricing and proof terms are inherited from the pinned v6 release.

# Credit and provenance

WU, public research release for deterministic online bin packing, problem 94a. OpenAI Codex assisted with analysis, programming, formal proof development, experiments, verification and writing. No independent review or endorsement is claimed.

The starting point is [WU V4.1, pinned at 8a26e11](https://github.com/deletfsi/c94-online-bin-packing/tree/8a26e11dbe87afeedb08d955a566f68d88fbc332). The V4 and V4.1 notices are reproduced in [notices/V4.md](notices/V4.md) and [notices/V41.md](notices/V41.md). [Research.md](notices/Research.md) refers to the preceding experimental stage, which also influenced the slot policy. Historical notices use their original paths.

- [Will Kirschenman's original Lean library](https://github.com/willk30/c94-upper-bound-lean4/tree/9ccd0394952091f138edb11ebf2bed83c7e87043), Copyright 2026 Will Kirschenman, Apache-2.0. See [formal/LICENSE](LICENSE). The C94 development retains and modifies model, algorithm, charging, numerical and proof infrastructure. The derived layers also use this work.
- [Kirschenman's certificate project](https://github.com/willk30/optimization-certificates/tree/5ce59e34645335e3b0a3c98030d94f0182ae010a/online-bin-packing-v4), MIT. See [LICENSE-KIRSCHENMAN](notices/LICENSE-KIRSCHENMAN) for the original algorithms, pricing, simulator and data lineage. [Yang Song's tables](https://github.com/factory-yang-song/c94-online-bin-packing-certificates/tree/76b14218382542d081d7cf2c809994635f485afe/2026-12-08-1.570399837926) are also in the lineage. See [Song's notice](notices/NOTICE.md) and [license](notices/LICENSE-UPSTREAM). Song and WU are distinct contributors.
- [Karyamsetty Martin](https://github.com/ksnmartin/online-bin-packing-bounds/tree/9f3bdaf840a33f5c373c44426aa11e3868b93a20), Copyright 2026 Karyamsetty Martin. See [UPSTREAM-NOTICE](notices/UPSTREAM-NOTICE), [Apache-2.0](notices/UPSTREAM-LICENSE) and [data terms](notices/UPSTREAM-DATA-LICENSE.md), including [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Changes in V6

The immediate input is WU V5-C.1. Its data are in search/start. The older WU V4.1 comparator is in search/seed. V6-C changes the quota and dual tables and five time-based tolls, updates the last threshold, rebuilds the two price checks for each of 3,000 rows, and strengthens the additive analysis by verifying finite pool geometry. Some inherited filenames and header comments give the origin of a module.

WU developed or adapted the virtual reservation rule, the nested policy, the joint subsequence analysis, the lower bounds and the phase constraints. In particular, the outer policy is adapted from the earlier WU slot construction and is now charged with the inner rule. The reference simulator, independent pricing checks, experimental search and certificate generators draw on the preceding projects. Discovery is outside the proof.

Original licenses, attribution and notices are preserved. This release makes no additional license grant.
