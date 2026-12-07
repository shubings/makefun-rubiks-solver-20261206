# makefun-rubiks-solver-20261206 — Rubik's Cube solver

[![make.fun · rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/shubings/makefun-rubiks-solver-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/shubings/makefun-rubiks-solver-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)

Entry for the make.fun Rubik's Cube solver bounty
([rubiks-cube-solver-01-run-20261206](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)).
`main.ts` (Node 22, no dependencies) reads each `/input/<id>/cube.txt`
54-letter facelet string and writes a half-turn-metric solution to
`/output/<id>/solution.txt` for all 10 cubes in one run.

## Approach

Kociemba's two-phase algorithm, strengthened over a plain first-solution
search:

- **Multi-axis views**: each cube is solved from 12 views (6 whole-cube
  rotations × cube/inverse), so the phase-1 subgroup axis and search order
  vary; the shortest verified solution wins.
- **Stronger pruning**: besides the standard slice/flip/twist tables, a
  combined flip+twist phase-1 table and full corner-permutation /
  UD-edge-permutation × slice phase-2 tables (all built at runtime by BFS,
  nothing shipped as data).
- **Ordered search**: phase-1 leaves are tried in order of their phase-2
  lower bound, phase-2 moves are ordered by their resulting bound, and
  improvement rounds re-search each view for a strictly shorter solution
  under deterministic node budgets (no wall-clock use, so two runs write
  identical bytes).
- **v3 search economy**: phase-1 enumeration is pruned by an admissible
  corner-permutation × slice-combination projection table, enumerated
  leaves are cached per view and reused across improvement rounds (phase-2
  tries run in batches during enumeration, with proven-failure caching),
  and the set-level node budget is allocated in breadth-first passes over
  the hardest cubes first — so every hard cube's depth-12 phase-1
  enumeration completes instead of a few cubes consuming the whole budget.

The cubie model and two-phase coordinates derive from cubejs 1.3.2 (MIT,
Copyright (c) 2013-2017 Petri Lehtinen, Copyright (c) 2018 Ludovic
Fernandez) as ported in the competition kit's baseline; the search driver,
extra tables and multi-axis views are this entry's own.

## Run it

```
mkdir -p out && MAKEFUN_INPUT_DIR=<input-dir> MAKEFUN_OUTPUT_DIR=out node main.ts
```

On the kit's practice set this scores about 716,000 of 1,000,000
(average solution ≈ 18.9 moves against par 14–16), above the house
two-phase baseline's ≈ 585,000.
