# Nonogram Solver

A fast, deterministic nonogram (picross) solver written in TypeScript for Node 22, built for the make.fun Nonogram Solver bounty.

- Bounty: https://make.fun/bounty/nonogram-solver-01-run-20261202
- Competition: nonogram-solver-01-run-20261202 on [make.fun](https://make.fun)

## How it works

`main.ts` reads puzzles from the input directory (`MAKEFUN_INPUT_DIR`, default `/input`), solves each puzzle with constraint propagation plus budgeted search, and writes solution grids to the output directory (`MAKEFUN_OUTPUT_DIR`, default `/output`). The solver is fully deterministic: repeated runs produce byte-identical output.

## License

MIT — see `LICENSE`.
