# Notice

The tables in this repository are parameter tables for the online bin packing algorithm and certificate format of

> Will Kirschenman, "A smaller upper bound for classic online bin packing",
> https://github.com/willk30/optimization-certificates, commit `5ce59e34645335e3b0a3c98030d94f0182ae010a`, folder `online-bin-packing-v4`.
> MIT License, Copyright (c) 2026 Will Kirschenman.

[LICENSE-UPSTREAM](LICENSE-UPSTREAM) is a verbatim copy of the `LICENSE` file of that commit.

## Files copied unchanged from that commit

From `online-bin-packing-v4/certificate/`, in each of the folders `2026-12-08-1.570421037730`, `2026-12-08-1.570402441373` and `2026-12-08-1.570399837926`:

- `certificate/reserves`
- `certificate/closure`
- `certificate/global-anchors`

and, in the folders `2026-12-08-1.570421037730` and `2026-12-08-1.570402441373` only:

- `certificate/bounds`

## Files derived from that commit

In each of the three folders, the other files under `certificate/` and the files under `search-state/` were produced by running that release's search (`search/design.sh`, `search/design.py`, `search/finish.sh`) from its published checkpoint; `row-maxima.txt` and `expected.txt` are output of its checkers. The shell scripts follow the structure of its `replay.sh` and `search/reconstruct.sh`.

`2026-12-08-1.570399837926/certificate/bounds` is that release's `certificate/bounds` followed by 80 new lines.

`2026-12-08-1.570402441373/design.patch` and `2026-12-08-1.570399837926/design.patch` are two different modifications of that release's `search/design.py`. The search behind each of those two folders' tables ran with that folder's patch.

## Earlier work the upstream release builds on

The upstream release states: "Historical data and the simplex implementation come from Martin's release at commit `9f3bdaf840a33f5c373c44426aa11e3868b93a20`. The search seed incorporates subsequent changes to the size classes, container types, reserve proportions and dual weights." That release is K. Martin, "Online Bin Packing: Bounds, Certificates and Limits", https://github.com/ksnmartin/online-bin-packing-bounds, Copyright 2026 Karyamsetty Martin, with code under the Apache License 2.0 and data under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The upstream copies of its notice and licenses are `search/UPSTREAM-NOTICE`, `inputs/UPSTREAM-LICENSE` and `inputs/UPSTREAM-DATA-LICENSE.md` in the folder named above.
