# Nonogram solver — exact line propagation, probing, DFS

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Andysyahputra/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Andysyahputra/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Entry for [Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202) on make.fun.

Deterministic nonogram solver (Node built-ins only): exact line solving via reachability DP, FIFO constraint propagation with undo trail, explicit-stack DFS, and failed-literal probing at every fixed point. Solves the practice set's instances it can reach and always writes format-valid output for every instance.
