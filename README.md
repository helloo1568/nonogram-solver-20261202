# Line Loom

An original, deterministic solver for the [make.fun Nonogram Solver bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202). It reads the clues and finds a matching grid without access to the network, planted grids, practice answers, or third-party runtime code.

- **Exact line propagation:** bitset automata enforce binary cell constraints and derive forced placements; failed probes contribute short implications.
- **Run-order SAT:** monotone thresholds encode the starting position of each run. The solver learns from conflicts and restarts under a conservative deterministic work budget tuned for the grader. Equivalent mirrored and transposed encodings give hard cases a different branching order.
- **Independent fallback:** a weighted line automaton estimates cell priorities, then an exact line-propagating backtracker tries both values within fixed work limits. Marginal estimates influence search order, never whether a grid satisfies its clues.
- **Protocol:** Node 22 runs `main.ts` once. It reads `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt`. If bounded search can't solve a puzzle, the entry emits a correctly sized all-empty grid; the judge gives no credit unless it satisfies the clues.

No build or dependency install. MIT licensed.
