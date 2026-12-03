# Line Loom

Original entry for the [make.fun Nonogram Solver bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202). Bitset line propagation, deterministic run-start SAT and weighted exact-search fallbacks that can refresh cell priorities from the current partial grid. Fixed work limits make every replay deterministic; the solver never uses the network.

Run `node main.ts` with Node 22. It reads `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt`. Unsolved grids are emitted blank. No dependencies. MIT.
