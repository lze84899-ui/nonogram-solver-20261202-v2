// Nonogram solver, revision 2: exact line solving by forward/backward
// reachability over a small placement automaton, propagation to a fixed
// point, single-cell probing at shallow depth on small puzzles, and
// deterministic backtracking with seeded restarts. Branching picks the line
// with the fewest unknown cells (counting completions only for that line);
// when it has few completions the search branches over the whole line, else
// over one cell. All budgets are counts of work (line analyses, search
// nodes, restarts), never wall-clock readings, so two runs on the same
// input produce byte-identical output. Original code, written for this entry.
//
// Input:  /input/<id>/puzzle.txt  (or MAKEFUN_INPUT_DIR for local runs)
//   line 1: "width height", then `height` row-clue lines, then `width`
//   column-clue lines; an empty clue is written "0".
// Output: /output/<id>/solution.txt, one line per row of '#' / '.' cells.
//
// Node 22 type-stripping: plain JavaScript in a .ts file (erasable syntax
// only), standard library only, no network, no clock.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Line automaton
//
// A line has length n and block lengths clues[0..k-1]. A state is (b, r):
// b blocks already finished, and a current block of length r (r == 0 means
// not inside a block). Transitions add one cell, empty or filled, and must
// respect block lengths and the single empty cell required between blocks.

function buildLine(n, clues) {
  const k = clues.length;
  const states = [];
  const index = new Map();
  function id(b, r) {
    const key = b * 128 + r;
    let v = index.get(key);
    if (v === undefined) {
      v = states.length;
      index.set(key, v);
      states.push([b, r]);
    }
    return v;
  }
  const start = id(0, 0);
  const t0 = [];
  const t1 = [];
  const seen = new Set([start]);
  const stack = [start];
  while (stack.length > 0) {
    const s = stack.pop();
    const st = states[s];
    const b = st[0];
    const r = st[1];
    let e = -1;
    let f = -1;
    if (r === 0) e = id(b, 0);
    else if (b < k && r === clues[b]) e = id(b + 1, 0);
    if (r === 0) {
      if (b < k) f = id(b, 1);
    } else if (b < k && r < clues[b]) {
      f = id(b, r + 1);
    }
    t0[s] = e;
    t1[s] = f;
    if (e >= 0 && !seen.has(e)) { seen.add(e); stack.push(e); }
    if (f >= 0 && !seen.has(f)) { seen.add(f); stack.push(f); }
  }
  const S = states.length;
  const T0 = new Int16Array(S);
  const T1 = new Int16Array(S);
  for (let s = 0; s < S; s++) {
    T0[s] = t0[s] === undefined ? -1 : t0[s];
    T1[s] = t1[s] === undefined ? -1 : t1[s];
  }
  const accept = new Uint8Array(S);
  for (let s = 0; s < S; s++) {
    const b = states[s][0];
    const r = states[s][1];
    if ((b === k && r === 0) || (k > 0 && b === k - 1 && r === clues[b])) accept[s] = 1;
  }
  let filled = 0;
  for (let i = 0; i < k; i++) filled += clues[i];
  return {
    n, clues, k, S, start, T0, T1, accept, filled,
    density: n > 0 ? filled / n : 0,
    fwd: new Uint8Array((n + 1) * S),
    bwd: new Uint8Array((n + 1) * S),
    cnt: new Float64Array((n + 1) * S),
    cells: new Int8Array(n),
    forced: new Int8Array(n),
  };
}

// Fill fwd/bwd for `cells` (-1 unknown, 0 empty, 1 filled). Returns false
// when no placement is consistent with the known cells.
function computeReach(line, cells) {
  const n = line.n;
  const S = line.S;
  const T0 = line.T0;
  const T1 = line.T1;
  const accept = line.accept;
  const fwd = line.fwd;
  const bwd = line.bwd;
  fwd.fill(0);
  bwd.fill(0);
  fwd[line.start] = 1;
  for (let i = 0; i < n; i++) {
    const base = i * S;
    const next = base + S;
    const c = cells[i];
    if (c === -1) {
      for (let s = 0; s < S; s++) {
        if (!fwd[base + s]) continue;
        const e = T0[s];
        if (e >= 0) fwd[next + e] = 1;
        const f = T1[s];
        if (f >= 0) fwd[next + f] = 1;
      }
    } else if (c === 0) {
      for (let s = 0; s < S; s++) {
        if (!fwd[base + s]) continue;
        const e = T0[s];
        if (e >= 0) fwd[next + e] = 1;
      }
    } else {
      for (let s = 0; s < S; s++) {
        if (!fwd[base + s]) continue;
        const f = T1[s];
        if (f >= 0) fwd[next + f] = 1;
      }
    }
  }
  let ok = false;
  const last = n * S;
  for (let s = 0; s < S; s++) {
    if (accept[s] && fwd[last + s]) { ok = true; break; }
  }
  if (!ok) return false;
  for (let s = 0; s < S; s++) bwd[last + s] = accept[s];
  for (let i = n - 1; i >= 0; i--) {
    const base = i * S;
    const next = base + S;
    const c = cells[i];
    for (let s = 0; s < S; s++) {
      let good = 0;
      if (c !== 1) {
        const e = T0[s];
        if (e >= 0 && bwd[next + e]) good = 1;
      }
      if (!good && c !== 0) {
        const f = T1[s];
        if (f >= 0 && bwd[next + f]) good = 1;
      }
      bwd[base + s] = good;
    }
  }
  return true;
}

// Forced cells: writes into line.forced (-1 = not forced) and returns -1
// on contradiction, else the number of forced cells among the unknowns.
function analyzeLine(line, cells) {
  if (!computeReach(line, cells)) return -1;
  const n = line.n;
  const S = line.S;
  const T0 = line.T0;
  const T1 = line.T1;
  const fwd = line.fwd;
  const bwd = line.bwd;
  const forced = line.forced;
  let newly = 0;
  for (let i = 0; i < n; i++) {
    forced[i] = -1;
    if (cells[i] !== -1) continue;
    const base = i * S;
    const next = base + S;
    let can0 = 0;
    let can1 = 0;
    for (let s = 0; s < S; s++) {
      if (!fwd[base + s]) continue;
      const e = T0[s];
      if (e >= 0 && bwd[next + e]) can0 = 1;
      const f = T1[s];
      if (f >= 0 && bwd[next + f]) can1 = 1;
      if (can0 && can1) break;
    }
    if (!can0 && !can1) return -1;
    if (can0 !== can1) {
      forced[i] = can1 ? 1 : 0;
      newly++;
    }
  }
  return newly;
}

// Number of consistent placements, capped at `cap`.
function countCompletions(line, cells, cap) {
  const n = line.n;
  const S = line.S;
  const T0 = line.T0;
  const T1 = line.T1;
  const accept = line.accept;
  const cnt = line.cnt;
  cnt.fill(0);
  cnt[line.start] = 1;
  for (let i = 0; i < n; i++) {
    const base = i * S;
    const next = base + S;
    const c = cells[i];
    for (let s = 0; s < S; s++) {
      const v = cnt[base + s];
      if (v === 0) continue;
      if (c !== 1) {
        const e = T0[s];
        if (e >= 0) {
          const nv = cnt[next + e] + v;
          cnt[next + e] = nv > cap ? cap : nv;
        }
      }
      if (c !== 0) {
        const f = T1[s];
        if (f >= 0) {
          const nv = cnt[next + f] + v;
          cnt[next + f] = nv > cap ? cap : nv;
        }
      }
    }
  }
  let total = 0;
  const last = n * S;
  for (let s = 0; s < S; s++) {
    if (accept[s]) {
      total += cnt[last + s];
      if (total >= cap) return cap;
    }
  }
  return total;
}

// Enumerate up to `limit` consistent placements, in a deterministic order
// (filled first on dense lines, empty first on sparse ones). The caller
// must have run computeReach on the same cells first, so bwd is current.
function enumerateCompletions(line, cells, limit) {
  const n = line.n;
  const S = line.S;
  const T0 = line.T0;
  const T1 = line.T1;
  const bwd = line.bwd;
  const order = line.density >= 0.5 ? [1, 0] : [0, 1];
  const out = [];
  const cur = new Int8Array(n);
  // Explicit stack of frames; each frame tracks position, state, next
  // value index to try.
  const fi = [0];
  const fs = [line.start];
  const ft = [0];
  while (fi.length > 0 && out.length < limit) {
    const top = fi.length - 1;
    const i = fi[top];
    if (i === n) {
      out.push(Int8Array.from(cur));
      fi.pop(); fs.pop(); ft.pop();
      continue;
    }
    const tried = ft[top];
    if (tried >= 2) {
      fi.pop(); fs.pop(); ft.pop();
      continue;
    }
    ft[top] = tried + 1;
    const v = order[tried];
    const c = cells[i];
    if (c !== -1 && c !== v) continue;
    const ns = v === 0 ? T0[fs[top]] : T1[fs[top]];
    if (ns < 0) continue;
    if (!bwd[(i + 1) * S + ns]) continue;
    cur[i] = v;
    fi.push(i + 1);
    fs.push(ns);
    ft.push(0);
  }
  return out;
}

// ---------------------------------------------------------------------------
// Deterministic PRNG (mulberry32) and puzzle hash, used only to vary the
// search order between restarts. Same puzzle, same order, every run.

function hashPuzzle(puzzle) {
  let h = 2166136261;
  function mix(v) {
    h ^= v & 0xff;
    h = Math.imul(h, 16777619);
    h ^= (v >>> 8) & 0xff;
    h = Math.imul(h, 16777619);
  }
  mix(puzzle.width);
  mix(puzzle.height);
  for (const line of puzzle.rows) for (const v of line) mix(v + 1);
  for (const line of puzzle.cols) for (const v of line) mix(v + 1);
  return h >>> 0;
}

function makeRng(seed) {
  let a = seed | 0;
  return function () {
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ---------------------------------------------------------------------------
// Puzzle helpers

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const parts = lines[0].trim().split(/\s+/).map(Number);
  const width = parts[0];
  const height = parts[1];
  const clue = (l) => {
    const t = (l || '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function clueOfLine(cells, n) {
  const out = [];
  let run = 0;
  for (let i = 0; i < n; i++) {
    if (cells[i] === 1) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameClue(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function gridComplete(grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) return false;
  return true;
}

function gridValid(puzzle, grid) {
  const { width, height } = puzzle;
  const tmp = new Int8Array(Math.max(width, height));
  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) tmp[x] = grid[y * width + x];
    if (!sameClue(clueOfLine(tmp, width), puzzle.rows[y])) return false;
  }
  for (let x = 0; x < width; x++) {
    for (let y = 0; y < height; y++) tmp[y] = grid[y * width + x];
    if (!sameClue(clueOfLine(tmp, height), puzzle.cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation

// Propagate forced cells until a fixed point. seedRows/seedCols are arrays
// of line indices to start from (all lines when both are null). Mutates
// grid. Returns { ok, budgetOut }. ctx.work counts line analyses.
function propagate(puzzle, rowLines, colLines, grid, ctx, seedRows, seedCols) {
  const { width, height } = puzzle;
  const rowQ = [];
  const colQ = [];
  const inRow = new Uint8Array(height);
  const inCol = new Uint8Array(width);
  function pushRow(y) { if (!inRow[y]) { inRow[y] = 1; rowQ.push(y); } }
  function pushCol(x) { if (!inCol[x]) { inCol[x] = 1; colQ.push(x); } }
  if (seedRows === null) {
    for (let y = 0; y < height; y++) pushRow(y);
    for (let x = 0; x < width; x++) pushCol(x);
  } else {
    for (let k = 0; k < seedRows.length; k++) pushRow(seedRows[k]);
    for (let k = 0; k < seedCols.length; k++) pushCol(seedCols[k]);
  }
  let ri = 0;
  let ci = 0;
  while (ri < rowQ.length || ci < colQ.length) {
    while (ri < rowQ.length) {
      const y = rowQ[ri++];
      inRow[y] = 0;
      const line = rowLines[y];
      const cells = line.cells;
      let unk = 0;
      const base = y * width;
      for (let x = 0; x < width; x++) {
        const v = grid[base + x];
        cells[x] = v;
        if (v === -1) unk++;
      }
      if (unk === 0) continue;
      ctx.work++;
      if (ctx.work > ctx.limit) return { ok: false, budgetOut: true };
      const r = analyzeLine(line, cells);
      if (r < 0) return { ok: false, budgetOut: false };
      if (r > 0) {
        for (let x = 0; x < width; x++) {
          if (line.forced[x] !== -1 && grid[base + x] === -1) {
            grid[base + x] = line.forced[x];
            pushCol(x);
          }
        }
      }
    }
    while (ci < colQ.length) {
      const x = colQ[ci++];
      inCol[x] = 0;
      const line = colLines[x];
      const cells = line.cells;
      let unk = 0;
      for (let y = 0; y < height; y++) {
        const v = grid[y * width + x];
        cells[y] = v;
        if (v === -1) unk++;
      }
      if (unk === 0) continue;
      ctx.work++;
      if (ctx.work > ctx.limit) return { ok: false, budgetOut: true };
      const r = analyzeLine(line, cells);
      if (r < 0) return { ok: false, budgetOut: false };
      if (r > 0) {
        for (let y = 0; y < height; y++) {
          if (line.forced[y] !== -1 && grid[y * width + x] === -1) {
            grid[y * width + x] = line.forced[y];
            pushRow(y);
          }
        }
      }
    }
  }
  return { ok: true, budgetOut: false };
}

function gatherRow(grid, width, y, out) {
  const base = y * width;
  for (let x = 0; x < width; x++) out[x] = grid[base + x];
  return out;
}
function gatherCol(grid, width, height, x, out) {
  for (let y = 0; y < height; y++) out[y] = grid[y * width + x];
  return out;
}
function countUnknowns(cells) {
  let u = 0;
  for (let i = 0; i < cells.length; i++) if (cells[i] === -1) u++;
  return u;
}

// ---------------------------------------------------------------------------
// Search

const COUNT_CAP = 512;
const LINE_BRANCH_MAX = 48;

function solvePuzzle(puzzle, workLimit) {
  const { width, height } = puzzle;
  const rowLines = puzzle.rows.map((c) => buildLine(width, c));
  const colLines = puzzle.cols.map((c) => buildLine(height, c));
  const ctx = { work: 0, limit: workLimit };
  const root = new Int8Array(width * height).fill(-1);
  const first = propagate(puzzle, rowLines, colLines, root, ctx, null, null);
  const fallback = Int8Array.from(root);
  if (!first.ok) return { grid: fallback, solved: false, work: ctx.work };
  if (gridComplete(root) && gridValid(puzzle, root)) {
    return { grid: root, solved: true, work: ctx.work };
  }
  // Deterministic restarts: each restart gets its own node budget and a
  // PRNG stream derived from the puzzle hash, so the search order differs
  // between restarts but is identical on every run of the program.
  const seed = hashPuzzle(puzzle);
  let nodeBudget = 250;
  const probeSmall = width * height <= 450;
  for (let restart = 0; restart < 40; restart++) {
    const rng = makeRng((seed ^ Math.imul(restart + 1, 2654435761)) >>> 0);
    const sctx = {
      workCtx: ctx,
      nodes: 0,
      nodeLimit: nodeBudget,
      rng,
      restart,
    };
    const start = Int8Array.from(root);
    const solved = dfs(puzzle, rowLines, colLines, start, sctx, 0, probeSmall);
    if (solved) return { grid: solved, solved: true, work: ctx.work };
    if (ctx.work > ctx.limit) break;
    nodeBudget = nodeBudget + Math.floor(nodeBudget / 2);
    if (nodeBudget > 20000) nodeBudget = 20000;
  }
  return { grid: fallback, solved: false, work: ctx.work };
}

function dfs(puzzle, rowLines, colLines, grid, sctx, depth, probeSmall) {
  const { width, height } = puzzle;
  const ctx = sctx.workCtx;
  sctx.nodes++;
  if (sctx.nodes > sctx.nodeLimit || ctx.work > ctx.limit) return null;
  if (gridComplete(grid)) {
    return gridValid(puzzle, grid) ? grid : null;
  }

  // Probing at shallow depth on small puzzles only: try every unknown
  // cell both ways; a value that contradicts fixes the cell to the other.
  if (probeSmall && depth <= 1) {
    let unknown = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === -1) unknown++;
    const probeCap = depth === 0 ? 420 : 140;
    if (unknown <= probeCap) {
      let changed = true;
      while (changed) {
        changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] !== -1) continue;
          if (ctx.work > ctx.limit) return null;
          const y = Math.floor(i / width);
          const x = i % width;
          let contradiction = -1;
          let budgetHit = false;
          for (let v = 0; v <= 1; v++) {
            const trial = Int8Array.from(grid);
            trial[i] = v;
            const r = propagate(puzzle, rowLines, colLines, trial, ctx, [y], [x]);
            if (!r.ok) {
              if (r.budgetOut) budgetHit = true;
              else contradiction = v;
            }
            if (budgetHit) break;
          }
          if (budgetHit) return null;
          if (contradiction === 0 || contradiction === 1) {
            grid[i] = 1 - contradiction;
            const r = propagate(puzzle, rowLines, colLines, grid, ctx, [y], [x]);
            if (!r.ok) return null;
            changed = true;
            break;
          }
        }
      }
      if (gridComplete(grid)) {
        return gridValid(puzzle, grid) ? grid : null;
      }
    }
  }

  // Choose the line with the fewest unknown cells. Ties are broken by the
  // restart's PRNG among near-ties, which is what makes restarts explore
  // different branches first.
  const tmpR = new Int8Array(width);
  const tmpC = new Int8Array(height);
  let bestU = 1e9;
  const candidates = [];
  for (let y = 0; y < height; y++) {
    const u = countUnknowns(gatherRow(grid, width, y, tmpR));
    if (u === 0) continue;
    if (u < bestU) { bestU = u; candidates.length = 0; candidates.push([true, y, u]); }
    else if (u === bestU) candidates.push([true, y, u]);
  }
  for (let x = 0; x < width; x++) {
    const u = countUnknowns(gatherCol(grid, width, height, x, tmpC));
    if (u === 0) continue;
    if (u < bestU) { bestU = u; candidates.length = 0; candidates.push([false, x, u]); }
    else if (u === bestU) candidates.push([false, x, u]);
  }
  if (candidates.length === 0) return null;
  // On later restarts, randomize among the tied lines; on the first
  // restart keep the deterministic first choice.
  let pick = candidates[0];
  if (sctx.restart > 0 && candidates.length > 1) {
    pick = candidates[Math.floor(sctx.rng() * candidates.length)];
  }
  const isRow = pick[0];
  const idx = pick[1];
  const line = isRow ? rowLines[idx] : colLines[idx];
  const cells = isRow ? gatherRow(grid, width, idx, new Int8Array(width))
    : gatherCol(grid, width, height, idx, new Int8Array(height));
  const count = countCompletions(line, cells, COUNT_CAP);
  ctx.work++;
  if (ctx.work > ctx.limit) return null;
  if (count <= 1) return null;

  if (count <= LINE_BRANCH_MAX) {
    if (!computeReach(line, cells)) return null;
    ctx.work++;
    const completions = enumerateCompletions(line, cells, LINE_BRANCH_MAX);
    // Shuffle completion order on later restarts (deterministic PRNG).
    if (sctx.restart > 0) {
      for (let i = completions.length - 1; i > 0; i--) {
        const j = Math.floor(sctx.rng() * (i + 1));
        const t = completions[i];
        completions[i] = completions[j];
        completions[j] = t;
      }
    }
    const allIdx = [];
    for (let k = 0; k < (isRow ? width : height); k++) allIdx.push(k);
    for (const comp of completions) {
      const next = Int8Array.from(grid);
      if (isRow) {
        for (let x = 0; x < width; x++) next[idx * width + x] = comp[x];
        const r = propagate(puzzle, rowLines, colLines, next, ctx, [idx], allIdx);
        if (!r.ok) continue;
      } else {
        for (let y = 0; y < height; y++) next[y * width + idx] = comp[y];
        const r = propagate(puzzle, rowLines, colLines, next, ctx, allIdx, [idx]);
        if (!r.ok) continue;
      }
      const res = dfs(puzzle, rowLines, colLines, next, sctx, depth + 1, probeSmall);
      if (res) return res;
      if (ctx.work > ctx.limit || sctx.nodes > sctx.nodeLimit) return null;
    }
    return null;
  }

  // Cell branching on the chosen line: pick its unknown cell whose
  // crossing line has the most unknowns (fail-first), tie: first.
  let cellI = -1;
  let cellScore = -1;
  if (isRow) {
    for (let x = 0; x < width; x++) {
      if (grid[idx * width + x] !== -1) continue;
      const s = countUnknowns(gatherCol(grid, width, height, x, tmpC));
      if (s > cellScore) { cellScore = s; cellI = idx * width + x; }
    }
  } else {
    for (let y = 0; y < height; y++) {
      if (grid[y * width + idx] !== -1) continue;
      const s = countUnknowns(gatherRow(grid, width, y, tmpR));
      if (s > cellScore) { cellScore = s; cellI = y * width + idx; }
    }
  }
  if (cellI < 0) return null;
  const y = Math.floor(cellI / width);
  const x = cellI % width;
  let order = line.density >= 0.5 ? [1, 0] : [0, 1];
  if (sctx.restart > 0 && sctx.rng() < 0.5) order = [order[1], order[0]];
  for (const v of order) {
    const next = Int8Array.from(grid);
    next[cellI] = v;
    const r = propagate(puzzle, rowLines, colLines, next, ctx, [y], [x]);
    if (!r.ok) continue;
    const res = dfs(puzzle, rowLines, colLines, next, sctx, depth + 1, probeSmall);
    if (res) return res;
    if (ctx.work > ctx.limit || sctx.nodes > sctx.nodeLimit) return null;
  }
  return null;
}

// ---------------------------------------------------------------------------
// Entry point

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  // Work budget, counted in line analyses, never in wall-clock time.
  // Unsolved large puzzles burn a full budget without solving (measured on
  // the practice set: even 700k analyses did not solve a 44x43 instance),
  // so caps are tiered by size and a global backstop keeps the whole set
  // well inside the 60s wall on a slower machine: same input, same budget,
  // same output, every run.
  let remaining = 450000;
  for (const id of ids) {
    const text = readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8');
    const puzzle = parsePuzzle(text);
    const area = puzzle.width * puzzle.height;
    const tierLimit = area > 2600 ? 40000 : 60000;
    const workLimit = Math.max(500, Math.min(tierLimit, remaining));
    const { grid, work } = solvePuzzle(puzzle, workLimit);
    remaining -= work;
    if (remaining < 500) remaining = 500;
    const outLines = [];
    for (let y = 0; y < puzzle.height; y++) {
      let line = '';
      for (let x = 0; x < puzzle.width; x++) {
        line += grid[y * puzzle.width + x] === 1 ? '#' : '.';
      }
      outLines.push(line);
    }
    const outDir = join(outputDir, id);
    mkdirSync(outDir, { recursive: true });
    writeFileSync(join(outDir, 'solution.txt'), outLines.join('\n') + '\n');
  }
}

main();
