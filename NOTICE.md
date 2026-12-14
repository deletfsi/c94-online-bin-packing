# WU Temporal verification snapshot

The v4 and v4.1 Lean components are packaged together under Apache-2.0 for material WU controls, with the original upstream rights and separate data terms preserved. This snapshot moves endpoint modules to the project root, adds Lean module headers and public visibility where needed, and supplies a separate Challenge and proof projections. Both comparisons use the original v4 machine and tables. The notices below describe the source releases.
    
# Credit and changes

**WU** · 13 Dec 2026

OpenAI Codex assisted with the design, proofs, implementation, testing and writing. The upstream authors have not reviewed or endorsed the modifications. See the included licenses for their respective components.

- The starting point for this experiment is the [v3 release](https://github.com/deletfsi/c94-online-bin-packing/releases/tag/v3). The Chinese proof adapts its basic machine, accounting and pricing arguments. This release changes the decision rule for new positive small and tiny containers, introduces a prefix potential, modifies the proxy menus, and recomputes shares and dual parameters. The replay starts with the intermediate table in search/start.
- Will Kirschenman, [A smaller upper bound for classic online bin packing, v4](https://github.com/willk30/optimization-certificates/tree/5ce59e34645335e3b0a3c98030d94f0182ae010a/online-bin-packing-v4). The simulator, exact checker routines and search code derive from or adapt the MIT-licensed v4 and subsequent v3 implementations. See notices/LICENSE-KIRSCHENMAN.
- Yang Song, [A re-optimized parameter table with a lower tiny cutoff](https://github.com/factory-yang-song/c94-online-bin-packing-certificates/tree/76b14218382542d081d7cf2c809994635f485afe/2026-12-08-1.570399837926). See notices/NOTICE.md and notices/LICENSE-UPSTREAM.
- Earlier data and implementations by Karyamsetty Martin, [online-bin-packing-bounds](https://github.com/ksnmartin/online-bin-packing-bounds/tree/9f3bdaf840a33f5c373c44426aa11e3868b93a20). See notices/UPSTREAM-NOTICE, UPSTREAM-LICENSE and UPSTREAM-DATA-LICENSE.md. Applicable data are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- The formal project adapts [Will Kirschenman's Lean project](https://github.com/willk30/c94-upper-bound-lean4/tree/9ccd0394952091f138edb11ebf2bed83c7e87043), Copyright 2026 Will Kirschenman, Apache-2.0. See LICENSE. The base formalizations of the model, machine and accounting are retained, with changes in the machine, feasibility, separation, trace, certificate table, constant, and proof assembly. Barrier, Temporal and Target adapt parts of Pools, Weights, Accounting and CertTable. The temporal lemmas, new proof of the two menus and their interval stability, exact input encoding and concrete reduction are included with their proofs. The original v3 numerical endpoint theorem is excluded.
- Historical background includes [Advanced Harmonic](https://arxiv.org/abs/1707.01728), Balogh, Békési, Dósa, Epstein and Levin.

The release number v4 in this repository identifies the Temporal algorithm. The name v4 in the upstream Kirschenman project is a separate version identifier. The new endpoint modules under formal/endpoint verify the compressed pricing certificates and discharge coverage for the outward rational coefficient. They do not require external solver or checker output. Files in notices/ retain their original upstream context.

# Credit and changes in v4.1

**WU · 13 December 2026**

OpenAI Codex assisted with mathematical analysis, proof development, implementation, checks and writing. This is a self-published technical release. No independent review or endorsement is claimed.

This release extends [WU v4](https://github.com/deletfsi/c94-online-bin-packing/tree/4d6155322c51c257099614de60bbb3f4cad68f93/v4). It retains the original algorithm, tables, prices, compression and pointwise coverage proof. See the [v4 notice](NOTICE.md), [original notices and data licenses](notices) and [Apache 2.0 license](LICENSE).

The formalization incorporates and adapts work by [Will Kirschenman](https://github.com/willk30/c94-upper-bound-lean4/tree/9ccd0394952091f138edb11ebf2bed83c7e87043), Copyright 2026 Will Kirschenman, Apache-2.0. The v4 notices identify the contributions of Karyamsetty Martin and Song, including the certificate lineage.

- `PoolGeometry`, `SharpDeviation`, `SharpPenalty`, `SharpPools`, `SharpAccounting` and `SharpTransfer` adapt the table, charging, census, prefix, and real-interval proofs. They retain the contribution of the minimizing group and keep track of which grid is active.
- `FinePrice`, `Fine00` through `Fine12`, `FineRows` and `BoundaryTest` use the v4 integer pricing and lifting arguments at a smaller target numerator. `Result41`, `Global41` and `Audit41` give the combined result and review entry point.
- `Floor` adapts the small-pool census in the opposite direction. The lower-bound files use the original machine and definitions, add the five-item family and show necessary changes for two target ratios.
