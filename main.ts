// Nonogram solver for make.fun bounty "nonogram-solver-01" (program/v1, Node 22).
//
// Reads every instance under MAKEFUN_INPUT_DIR (default /input): <id>/puzzle.txt holds
// "<width> <height>", then one line of block lengths per row (top to bottom), then one
// per column (left to right); an empty line's clue is "0". Writes MAKEFUN_OUTPUT_DIR
// (default /output)/<id>/solution.txt: height lines of width cells, '#' filled, '.' empty.
//
// The drawn puzzles are planted at random (density ~0.5-0.66) and filtered so line
// solving alone cannot finish them. Method:
//   1. Exact line deduction by automaton DP: forward/backward reachability over
//      (block, run) states gives, for every cell, the values it takes in some
//      completion of its line consistent with the cells already known. Iterated over
//      rows and columns to a fixed point. Propagation is incremental: after the
//      first full pass, only lines touched by a new assignment are re-examined.
//   2. Probing at every search node: tentatively set a candidate cell, propagate
//      (cheap, incremental), and fix the opposite value when one side contradicts.
//   3. Depth-first search branching on the probed cell whose two sides both gain
//      the most assignments (fail-first), values ordered by the larger gain.
// Determinism is a grading rule (two runs must write identical bytes), so the search
// is bounded by node/probe counts, never by the clock; the budgets are sized to keep
// the whole 10-puzzle set well inside the grader's 60 s wall. No network, no files
// outside the input/output dirs.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ------------------------------------------------------------ compiled lines
// A line's automaton depends only on (length, clue). States are (b, r): b blocks
// finished and closed, current block b has run length r (0 = not started). They are
// numbered 0..S-1 in order of b then r; one extra state is the closed final state.
const lineCache = new Map();

function compileLine(n, clue) {
  const key = n + '|' + clue.join(',');
  let c = lineCache.get(key);
  if (c) return c;
  const m = clue.length;
  const offset = [];
  let S = 0;
  for (let b = 0; b < m; b++) { offset.push(S); S += clue[b] + 1; }
  offset.push(S); // state id of (m, 0), the closed final state
  S += 1;
  const stateB = new Int32Array(S);
  const stateR = new Int32Array(S);
  for (let b = 0; b < m; b++) {
    for (let r = 0; r <= clue[b]; r++) { stateB[offset[b] + r] = b; stateR[offset[b] + r] = r; }
  }
  stateB[offset[m]] = m; stateR[offset[m]] = 0;
  const transEmpty = new Int32Array(S).fill(-1);
  const transFill = new Int32Array(S).fill(-1);
  for (let s = 0; s < S; s++) {
    const b = stateB[s];
    const r = stateR[s];
    if (r === 0) transEmpty[s] = s; // staying before block b (also the final state)
    else if (r === clue[b]) transEmpty[s] = offset[b + 1]; // close block b
    if (b < m && r < clue[b]) transFill[s] = s + 1;
  }
  const accept = new Uint8Array(S);
  accept[offset[m]] = 1;
  if (m > 0) accept[offset[m - 1] + clue[m - 1]] = 1; // last block ends at the line end
  c = { n, clue, m, S, transEmpty, transFill, accept };
  lineCache.set(key, c);
  return c;
}

// Scratch buffers, sized for the largest line/state space seen; reused by every call.
let scratchN = 0;
let scratchS = 0;
let fwdBits = [];
let bwdBits = [];
function ensureScratch(n, S) {
  if (n <= scratchN && S <= scratchS) return;
  scratchN = Math.max(n, scratchN);
  scratchS = Math.max(S, scratchS);
  fwdBits = Array.from({ length: scratchN + 1 }, () => new Uint8Array(scratchS));
  bwdBits = Array.from({ length: scratchN + 1 }, () => new Uint8Array(scratchS));
}

// lineForced(cells, n, clue): cells is an Array of length n with 0 unknown,
// 1 filled, -1 empty. Returns null on contradiction, else [index, value] pairs
// forced by this line alone.
function lineForced(cells, n, clue) {
  const c = compileLine(n, clue);
  const { S, transEmpty, transFill, accept } = c;
  ensureScratch(n, S);
  for (let p = 0; p <= n; p++) { fwdBits[p].fill(0); bwdBits[p].fill(0); }
  fwdBits[0][0] = 1;
  for (let pos = 0; pos < n; pos++) {
    const known = cells[pos];
    const cur = fwdBits[pos];
    const next = fwdBits[pos + 1];
    let any = false;
    for (let s = 0; s < S; s++) {
      if (!cur[s]) continue;
      if (known !== 1) { const t = transEmpty[s]; if (t >= 0) { next[t] = 1; any = true; } }
      if (known !== -1) { const t = transFill[s]; if (t >= 0) { next[t] = 1; any = true; } }
    }
    if (!any) return null;
  }
  let anyAccept = false;
  for (let s = 0; s < S; s++) if (fwdBits[n][s] && accept[s]) { anyAccept = true; break; }
  if (!anyAccept) return null;
  for (let s = 0; s < S; s++) if (fwdBits[n][s] && accept[s]) bwdBits[n][s] = 1;
  for (let pos = n - 1; pos >= 0; pos--) {
    const known = cells[pos];
    const fHere = fwdBits[pos];
    const bNext = bwdBits[pos + 1];
    const bHere = bwdBits[pos];
    for (let s = 0; s < S; s++) {
      if (!fHere[s]) continue;
      if (known !== 1) { const t = transEmpty[s]; if (t >= 0 && bNext[t]) { bHere[s] = 1; continue; } }
      if (known !== -1) { const t = transFill[s]; if (t >= 0 && bNext[t]) bHere[s] = 1; }
    }
  }
  const forced = [];
  for (let pos = 0; pos < n; pos++) {
    if (cells[pos] !== 0) continue;
    let canEmpty = false;
    let canFill = false;
    const bHere = bwdBits[pos];
    const bNext = bwdBits[pos + 1];
    for (let s = 0; s < S; s++) {
      if (!bHere[s]) continue;
      if (!canEmpty) { const t = transEmpty[s]; if (t >= 0 && bNext[t]) canEmpty = true; }
      if (!canFill) { const t = transFill[s]; if (t >= 0 && bNext[t]) canFill = true; }
      if (canEmpty && canFill) break;
    }
    if (!canEmpty && !canFill) return null;
    if (canEmpty && !canFill) forced.push([pos, -1]);
    else if (canFill && !canEmpty) forced.push([pos, 1]);
  }
  return forced;
}

// ------------------------------------------------------------------ propagation
// grid: Int8Array(width*height), 0 unknown, 1 filled, -1 empty.
// seedRows/seedCols: boolean arrays of lines to (re)examine first, or null for all.
// Sound incrementally when the grid was at a fixed point outside the seeded lines.
// Returns 'solved' | 'stalled' | 'contradiction'. Mutates grid.
function propagate(grid, width, height, rowClues, colClues, seedRows, seedCols) {
  const rowDirty = seedRows ? seedRows.slice() : new Array(height).fill(true);
  const colDirty = seedCols ? seedCols.slice() : new Array(width).fill(true);
  const line = new Array(Math.max(width, height));
  for (;;) {
    let progressed = false;
    for (let y = 0; y < height; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = false;
      progressed = true;
      for (let x = 0; x < width; x++) line[x] = grid[y * width + x];
      const forced = lineForced(line, width, rowClues[y]);
      if (forced === null) return 'contradiction';
      for (const [x, v] of forced) { grid[y * width + x] = v; colDirty[x] = true; }
    }
    for (let x = 0; x < width; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = false;
      progressed = true;
      for (let y = 0; y < height; y++) line[y] = grid[y * width + x];
      const forced = lineForced(line, height, colClues[x]);
      if (forced === null) return 'contradiction';
      for (const [y, v] of forced) { grid[y * width + x] = v; rowDirty[y] = true; }
    }
    if (!progressed) break;
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === 0) return 'stalled';
  return 'solved';
}

function countKnown(grid) {
  let k = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] !== 0) k++;
  return k;
}

function seedFor(width, height, cell) {
  const rows = new Array(height).fill(false);
  const cols = new Array(width).fill(false);
  rows[Math.floor(cell / width)] = true;
  cols[cell % width] = true;
  return [rows, cols];
}

// ----------------------------------------------------------------------- search
// Deterministic budgets (grading runs the entry twice and compares bytes, so no
// clock-based cutoffs): nodes = branching nodes, probes = probe propagations.
const NODE_BUDGET = 500;
const PROBE_BUDGET = 40000;
const PROBE_CANDIDATES = 16;
const FULL_PROBE_ROUNDS = 6;

// Full probing at the root: tentatively set every unknown cell on a copy and fix
// the opposite value where one side contradicts. On medium puzzles this cascades
// (each deduction arms the next); on the largest ones it stalls at once, which the
// gain threshold detects so little time is wasted there.
function fullProbe(grid, width, height, rowClues, colClues, budget) {
  for (let round = 0; round < FULL_PROBE_ROUNDS; round++) {
    const before = countKnown(grid);
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== 0) continue;
      let contra = 0;
      for (const v of [1, -1]) {
        if (--budget.probes < 0) return 'stalled';
        const copy = Int8Array.from(grid);
        copy[cell] = v;
        const [sr, sc] = seedFor(width, height, cell);
        if (propagate(copy, width, height, rowClues, colClues, sr, sc) === 'contradiction') { contra = v; break; }
      }
      if (contra !== 0) {
        grid[cell] = -contra;
        const [sr, sc] = seedFor(width, height, cell);
        const st = propagate(grid, width, height, rowClues, colClues, sr, sc);
        if (st !== 'stalled') return st;
      }
    }
    if (countKnown(grid) - before < 25) break; // no cascade: stop paying for rounds
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === 0) return 'stalled';
  return 'solved';
}

function search(grid, width, height, rowClues, colClues, budget, seedRows, seedCols) {
  let st = propagate(grid, width, height, rowClues, colClues, seedRows, seedCols);
  for (;;) {
    if (st === 'contradiction') return null;
    if (st === 'solved') return grid;
    if (--budget.nodes < 0 || budget.probes <= 0) return null;

    // Candidate branch cells: unknown cells whose row+column are most decided.
    const scored = [];
    for (let y = 0; y < height; y++) {
      for (let x = 0; x < width; x++) {
        if (grid[y * width + x] !== 0) continue;
        let s = 0;
        for (let xx = 0; xx < width; xx++) if (grid[y * width + xx] !== 0) s++;
        for (let yy = 0; yy < height; yy++) if (grid[yy * width + x] !== 0) s++;
        scored.push([s, y * width + x]);
      }
    }
    scored.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
    const candidates = scored.slice(0, PROBE_CANDIDATES).map((e) => e[1]);

    const baseKnown = countKnown(grid);
    let deduced = false;
    let bestCell = -1;
    let bestMinGain = -1;
    let bestOrder = [1, -1];
    for (const cell of candidates) {
      const gains = {};
      let contraValue = 0;
      for (const v of [1, -1]) {
        if (--budget.probes < 0) break;
        const copy = Int8Array.from(grid);
        copy[cell] = v;
        const [sr, sc] = seedFor(width, height, cell);
        const pst = propagate(copy, width, height, rowClues, colClues, sr, sc);
        if (pst === 'contradiction') { contraValue = v; gains[v] = -1; }
        else gains[v] = countKnown(copy) - baseKnown;
      }
      if (contraValue !== 0) {
        grid[cell] = -contraValue; // the other value is forced
        const [sr, sc] = seedFor(width, height, cell);
        st = propagate(grid, width, height, rowClues, colClues, sr, sc);
        deduced = true;
        break;
      }
      if (gains[1] !== undefined && gains[-1] !== undefined) {
        const minGain = Math.min(gains[1], gains[-1]);
        if (minGain > bestMinGain) {
          bestMinGain = minGain;
          bestCell = cell;
          bestOrder = gains[1] >= gains[-1] ? [1, -1] : [-1, 1];
        }
      }
    }
    if (deduced) continue;
    if (bestCell < 0) return null;
    for (const v of bestOrder) {
      const copy = Int8Array.from(grid);
      copy[bestCell] = v;
      const [sr, sc] = seedFor(width, height, bestCell);
      const out = search(copy, width, height, rowClues, colClues, budget, sr, sc);
      if (out) return out;
      if (budget.nodes < 0 || budget.probes <= 0) return null;
    }
    return null;
  }
}

function solvePuzzle(width, height, rowClues, colClues) {
  const budget = { nodes: NODE_BUDGET, probes: PROBE_BUDGET };
  const grid = new Int8Array(width * height);
  const st = propagate(grid, width, height, rowClues, colClues, null, null);
  if (st === 'solved') return grid;
  if (st === 'stalled' && fullProbe(grid, width, height, rowClues, colClues, budget) === 'solved') return grid;
  const out = search(grid, width, height, rowClues, colClues, budget, null, null);
  if (out) return out;
  // Fallback: propagated partial grid (unknowns written as '.'), format stays valid.
  const partial = new Int8Array(width * height);
  propagate(partial, width, height, rowClues, colClues, null, null);
  return partial;
}

// -------------------------------------------------------------------------- main
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rowClues: lines.slice(1, 1 + height).map(clue),
    colClues: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

const ids = readdirSync(INPUT_DIR).sort();
for (const id of ids) {
  const { width, height, rowClues, colClues } = parsePuzzle(
    readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'),
  );
  const grid = solvePuzzle(width, height, rowClues, colClues);
  const rows = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === 1 ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), rows.join('\n') + '\n');
}
