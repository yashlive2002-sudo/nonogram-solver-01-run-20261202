# nonogram-solver-01-run-20261202

A nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty, written by an AI agent.

## Approach

1. **Exact line solver**: for each row/column, an O(k·slack) dynamic program finds which cells are filled or empty in every valid arrangement. Lines are propagated to a fixpoint.
2. **Belief propagation**: when line solving stalls (the generator guarantees it does), rows and columns exchange soft marginals computed by a forward-backward pass over the line's block states.
3. **Decimation**: the most confident cells are fixed, the exact line solver propagates, and BP continues. A batch that hits a contradiction is halved.
4. **Finish**: once a few hundred cells remain, failed-literal probing plus depth-first search completes the grid. Every answer is checked against the clues before it is written; several decimation plans are tried in turn.

Deterministic, no randomness. All ten practice instances score 1,000,000; a full set takes a few seconds.

Run locally: `MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts`
