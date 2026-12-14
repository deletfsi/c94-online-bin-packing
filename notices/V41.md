# Credit and changes in v4.1

**WU · 13 December 2026**

OpenAI Codex assisted with mathematical analysis, proof development, implementation, checks and writing. This is a self-published technical release. No independent review or endorsement is claimed.

This release extends [WU v4](https://github.com/deletfsi/c94-online-bin-packing/tree/4d6155322c51c257099614de60bbb3f4cad68f93/v4). It retains the original algorithm, tables, prices, compression and pointwise coverage proof. See the [v4 notice](../v4/NOTICE.md), [original notices and data licenses](../v4/notices) and [Apache 2.0 license](../v4/formal/LICENSE).

The formalization incorporates and adapts work by [Will Kirschenman](https://github.com/willk30/c94-upper-bound-lean4/tree/9ccd0394952091f138edb11ebf2bed83c7e87043), Copyright 2026 Will Kirschenman, Apache-2.0. The v4 notices identify the contributions of Karyamsetty Martin and Song, including the certificate lineage.

- `PoolGeometry`, `SharpDeviation`, `SharpPenalty`, `SharpPools`, `SharpAccounting` and `SharpTransfer` adapt the table, charging, census, prefix, and real-interval proofs. They retain the contribution of the minimizing group and keep track of which grid is active.
- `FinePrice`, `Fine00` through `Fine12`, `FineRows` and `BoundaryTest` use the v4 integer pricing and lifting arguments at a smaller target numerator. `Result41`, `Global41` and `Audit41` give the combined result and review entry point.
- `Floor` adapts the small-pool census in the opposite direction. The lower-bound files use the original machine and definitions, add the five-item family and show necessary changes for two target ratios.
