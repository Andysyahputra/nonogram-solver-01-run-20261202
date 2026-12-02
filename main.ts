// main.ts — Nonogram solver for make.fun "Build the best nonogram solver, 2 December 2026"
// Node 22, built-in modules only. Plain JavaScript (erasable TS: no annotations).
// Usage: node main.ts [inputDir] [outputDir]   (defaults: /input /output)
// Reads /input/<id>/puzzle.txt for each instance <id>, writes /output/<id>/solution.txt.
// Deterministic: no clock, no randomness, no env, fixed orderings, work-based budgets.
import * as fs from 'node:fs';
import * as path from 'node:path';

const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;
const SAT = 1000000;
// Credit budget, calibrated by measurement on the practice set (see note in
// main): 48M (the SPEC's starting figure) starves every instance bigger than
// 30x24 — i006 alone needs ~350M credits to solve — while the whole set runs
// in ~1s at 48M, so there is ample wall-time headroom. The global cap below
// costs ~6s on this VM, leaving a wide margin under the 60s wall budget.
const GLOBAL_CREDIT_CAP = 900000000;
const BRANCH_LIMIT = 20000;
const FIRST_BASE = 300000;
const FIRST_PER_CELL = 240;
// Phase-2 top-up per unsolved instance (one sequential pass, smallest first).
// Medium instances get room to finish (i006 needs ~350M); the 60-70 ones
// get a smaller share — on the practice set they need far more than any
// budget that fits the wall, so a large share for them only burns wall time.
const PHASE2_AREA_CUTOFF = 2500;
const PHASE2_CAP_SMALL = 400000000;
const PHASE2_CAP_LARGE = 80000000;

let globalCredits = 0;

// ---------- scratch workspace for one line (reused, sized for the largest line) ----------
class LineWork {
  constructor(maxN, maxK) {
    const sz = (maxK + 1) * (maxN + 1);
    this.F = new Uint8Array(sz);
    this.B = new Uint8Array(sz);
    this.fwd = new Float64Array(sz);
    this.bwd = new Float64Array(sz);
    this.pref = new Uint16Array(maxN + 1);
    this.diff = new Int16Array(maxN + 1);
    this.emptySup = new Uint8Array(maxN);
    this.fillSup = new Uint8Array(maxN);
    this.cells = new Uint8Array(maxN);
    this.emptyW = new Float64Array(maxN);
    this.fillW = new Float64Array(maxN);
  }
}

// Exact line solver (reachability graph, never enumerates placements).
// cells: Uint8Array length n (0 unknown, 1 empty, 2 filled). runs: number[].
// Returns { ok, forced: [[pos, val], ...], witness: Uint8Array|null }.
// forced lists only currently-unknown cells whose value is forced in every completion.
function solveLine(lw, cells, n, runs, wantWitness) {
  const k = runs.length;
  const stride = n + 1;
  const F = lw.F;
  const B = lw.B;
  const pref = lw.pref;
  pref[0] = 0;
  for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (cells[i] === EMPTY ? 1 : 0);
  // Run edge from (j,p): the run occupies [a,b) with a = j===0 ? p : p+1
  // (a separator cell precedes every run but the first) and b = a + runs[j];
  // valid iff b <= n, the separator (if any) can be empty, and every run
  // cell can be filled. Inlined at each use: this is the hot loop.
  const total = (k + 1) * stride;
  F.fill(0, 0, total);
  F[0] = 1;
  for (let j = 0; j <= k; j++) {
    const base = j * stride;
    for (let p = 0; p <= n; p++) {
      if (!F[base + p]) continue;
      if (p < n && cells[p] !== FILLED) F[base + p + 1] = 1;
      if (j < k) {
        const a = j === 0 ? p : p + 1;
        const b = a + runs[j];
        if (b <= n && !(j > 0 && cells[p] === FILLED) && pref[b] - pref[a] === 0) {
          F[(j + 1) * stride + b] = 1;
        }
      }
    }
  }
  if (!F[k * stride + n]) return { ok: false, forced: [], witness: null };
  B.fill(0, 0, total);
  B[k * stride + n] = 1;
  for (let j = k; j >= 0; j--) {
    const base = j * stride;
    for (let p = n; p >= 0; p--) {
      if (j === k && p === n) continue;
      let v = 0;
      if (p < n && cells[p] !== FILLED && B[base + p + 1]) v = 1;
      if (!v && j < k) {
        const a = j === 0 ? p : p + 1;
        const b = a + runs[j];
        if (b <= n && !(j > 0 && cells[p] === FILLED) && pref[b] - pref[a] === 0 && B[(j + 1) * stride + b]) v = 1;
      }
      B[base + p] = v;
    }
  }
  const emptySup = lw.emptySup;
  const fillSup = lw.fillSup;
  const diff = lw.diff;
  emptySup.fill(0, 0, n);
  diff.fill(0, 0, n + 1);
  for (let j = 0; j <= k; j++) {
    const base = j * stride;
    for (let p = 0; p <= n; p++) {
      if (!F[base + p]) continue;
      if (p < n && cells[p] !== FILLED && B[base + p + 1]) emptySup[p] = 1;
      if (j < k) {
        const a = j === 0 ? p : p + 1;
        const b = a + runs[j];
        if (b <= n && !(j > 0 && cells[p] === FILLED) && pref[b] - pref[a] === 0 && B[(j + 1) * stride + b]) {
          diff[a] += 1;
          diff[b] -= 1;
          if (j > 0) emptySup[p] = 1;
        }
      }
    }
  }
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += diff[i];
    fillSup[i] = run > 0 ? 1 : 0;
  }
  const forced = [];
  for (let i = 0; i < n; i++) {
    const c = cells[i];
    if (c === UNKNOWN) {
      const e = emptySup[i];
      const f = fillSup[i];
      if (!e && !f) return { ok: false, forced: [], witness: null };
      if (f && !e) forced.push([i, FILLED]);
      else if (e && !f) forced.push([i, EMPTY]);
    } else if (c === FILLED) {
      if (!fillSup[i]) return { ok: false, forced: [], witness: null };
    } else if (!emptySup[i]) {
      return { ok: false, forced: [], witness: null };
    }
  }
  let witness = null;
  if (wantWitness) {
    witness = new Uint8Array(n);
    let j = 0;
    let p = 0;
    while (!(j === k && p === n)) {
      if (p < n && cells[p] !== FILLED && B[j * stride + p + 1]) {
        witness[p] = EMPTY;
        p++;
      } else {
        const a = j === 0 ? p : p + 1;
        const b = a + runs[j];
        if (b > n || (j > 0 && cells[p] === FILLED) || pref[b] - pref[a] !== 0 || !B[(j + 1) * stride + b]) {
          return { ok: false, forced: [], witness: null };
        }
        if (j > 0) witness[p] = EMPTY;
        for (let i = a; i < b; i++) witness[i] = FILLED;
        j++;
        p = b;
      }
    }
  }
  return { ok: true, forced, witness };
}

// Saturated path counting for one line. Fills lw.fwd / lw.bwd. Returns total paths (<= SAT).
function lineCounts(lw, cells, n, runs) {
  const k = runs.length;
  const stride = n + 1;
  const fwd = lw.fwd;
  const bwd = lw.bwd;
  const pref = lw.pref;
  pref[0] = 0;
  for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (cells[i] === EMPTY ? 1 : 0);
  const runTarget = (j, p) => {
    const L = runs[j];
    const a = j === 0 ? p : p + 1;
    const b = a + L;
    if (b > n) return -1;
    if (j > 0 && cells[p] === FILLED) return -1;
    if (pref[b] - pref[a] !== 0) return -1;
    return b;
  };
  const total = (k + 1) * stride;
  fwd.fill(0, 0, total);
  fwd[0] = 1;
  for (let j = 0; j <= k; j++) {
    const base = j * stride;
    for (let p = 0; p <= n; p++) {
      const f = fwd[base + p];
      if (!f) continue;
      if (p < n && cells[p] !== FILLED) {
        const t = fwd[base + p + 1] + f;
        fwd[base + p + 1] = t > SAT ? SAT : t;
      }
      if (j < k) {
        const b = runTarget(j, p);
        if (b >= 0) {
          const t = fwd[(j + 1) * stride + b] + f;
          fwd[(j + 1) * stride + b] = t > SAT ? SAT : t;
        }
      }
    }
  }
  bwd.fill(0, 0, total);
  bwd[k * stride + n] = 1;
  for (let j = k; j >= 0; j--) {
    const base = j * stride;
    for (let p = n; p >= 0; p--) {
      if (j === k && p === n) continue;
      let v = 0;
      if (p < n && cells[p] !== FILLED) v += bwd[base + p + 1];
      if (j < k) {
        const b = runTarget(j, p);
        if (b >= 0) v += bwd[(j + 1) * stride + b];
      }
      bwd[base + p] = v > SAT ? SAT : v;
    }
  }
  return fwd[k * stride + n];
}

// Per-cell filled/empty path weights for one line. Call right after lineCounts on the same line.
function lineWeights(lw, cells, n, runs) {
  const k = runs.length;
  const stride = n + 1;
  const fwd = lw.fwd;
  const bwd = lw.bwd;
  const pref = lw.pref;
  const emptyW = lw.emptyW;
  const fillW = lw.fillW;
  emptyW.fill(0, 0, n);
  fillW.fill(0, 0, n);
  const runTarget = (j, p) => {
    const L = runs[j];
    const a = j === 0 ? p : p + 1;
    const b = a + L;
    if (b > n) return -1;
    if (j > 0 && cells[p] === FILLED) return -1;
    if (pref[b] - pref[a] !== 0) return -1;
    return b;
  };
  for (let j = 0; j <= k; j++) {
    const base = j * stride;
    for (let p = 0; p <= n; p++) {
      const f = fwd[base + p];
      if (!f) continue;
      if (p < n && cells[p] !== FILLED) {
        const w = f * bwd[base + p + 1];
        const t = emptyW[p] + (w > SAT ? SAT : w);
        emptyW[p] = t > SAT ? SAT : t;
      }
      if (j < k) {
        const b = runTarget(j, p);
        if (b >= 0) {
          const w = f * bwd[(j + 1) * stride + b];
          const ww = w > SAT ? SAT : w;
          const a = j === 0 ? p : p + 1;
          for (let i = a; i < b; i++) {
            const t = fillW[i] + ww;
            fillW[i] = t > SAT ? SAT : t;
          }
        }
      }
    }
  }
  return { emptyW, fillW };
}

// ---------- puzzle parsing / validation / output ----------
function parsePuzzle(text) {
  const lines = text.split('\n');
  if (lines.length && lines[lines.length - 1] === '') lines.pop();
  const first = lines[0].trim().split(/\s+/);
  const W = parseInt(first[0], 10);
  const H = parseInt(first[1], 10);
  const parseClue = (line) => {
    const t = (line || '').trim();
    if (t === '') return [];
    return t.split(/\s+/).map((x) => parseInt(x, 10));
  };
  const rows = [];
  for (let r = 0; r < H; r++) rows.push(parseClue(lines[1 + r]));
  const cols = [];
  for (let c = 0; c < W; c++) cols.push(parseClue(lines[1 + H + c]));
  return { W, H, rows, cols };
}

function lineRunsMatch(cells, n, runs, getCell) {
  const got = [];
  let cur = 0;
  for (let i = 0; i < n; i++) {
    if (getCell(i) === FILLED) cur++;
    else if (cur > 0) {
      got.push(cur);
      cur = 0;
    }
  }
  if (cur > 0) got.push(cur);
  if (got.length !== runs.length) return false;
  for (let i = 0; i < got.length; i++) if (got[i] !== runs[i]) return false;
  return true;
}

function validateGrid(cells, W, H, rows, cols) {
  for (let r = 0; r < H; r++) {
    if (!lineRunsMatch(cells, W, rows[r], (i) => cells[r * W + i])) return false;
  }
  for (let c = 0; c < W; c++) {
    if (!lineRunsMatch(cells, H, cols[c], (i) => cells[i * W + c])) return false;
  }
  return true;
}

function gridToText(cells, W, H) {
  let out = '';
  for (let r = 0; r < H; r++) {
    for (let c = 0; c < W; c++) out += cells[r * W + c] === FILLED ? '#' : '.';
    out += '\n';
  }
  return out;
}

function writeSolution(outputDir, id, cells, W, H) {
  const dir = path.join(outputDir, id);
  fs.mkdirSync(dir, { recursive: true });
  fs.writeFileSync(path.join(dir, 'solution.txt'), gridToText(cells, W, H), 'utf8');
}

// Leftmost fallback: every row satisfies its clue (runs as far left as possible).
function leftmostFallback(W, H, rows) {
  const cells = new Uint8Array(W * H);
  for (let r = 0; r < H; r++) {
    let pos = 0;
    for (const L of rows[r]) {
      for (let i = 0; i < L && pos + i < W; i++) cells[r * W + pos + i] = FILLED;
      pos += L + 1;
    }
  }
  return cells;
}

// ---------- solver state ----------
function lineCost(n, k) {
  return 3 * (n + 1) * (k + 1) + 8 * (n + 1);
}

class Solver {
  constructor(id, W, H, rows, cols) {
    this.id = id;
    this.W = W;
    this.H = H;
    this.rows = rows;
    this.cols = cols;
    this.N = W * H;
    this.cells = new Uint8Array(this.N);
    this.trail = [];
    this.queue = [];
    this.qhead = 0;
    this.queued = new Uint8Array(H + W);
    this.lineUnknown = new Uint16Array(H + W);
    for (let r = 0; r < H; r++) this.lineUnknown[r] = W;
    for (let c = 0; c < W; c++) this.lineUnknown[H + c] = H;
    this.unknownCount = this.N;
    this.frames = [];
    this.creditsUsed = 0;
    this.allowance = 0;
    this.branches = 0;
    this.probeCredits = 0;
    this.rootProbes = 0;
    this.status = 'new';
    this.fallback = null;
    this.rootFixed = false;
    this.lw = new LineWork(Math.max(W, H), 35);
    // Slack per line: cells beyond the minimum the clue needs. Small slack =
    // few placements = a tightly constrained line. Precomputed once; branch
    // ranking uses it, so selecting a branch costs no DP at all. (Saturated
    // path counts are useless here: on these loose puzzles every line's count
    // saturates, so they carry no signal and only burn the credit budget.)
    this.lineSlack = new Int16Array(H + W);
    for (let lid = 0; lid < H + W; lid++) {
      const runs = lid < H ? rows[lid] : cols[lid - H];
      const n = lid < H ? W : H;
      let need = 0;
      for (let i = 0; i < runs.length; i++) need += runs[i];
      if (runs.length > 0) need += runs.length - 1;
      this.lineSlack[lid] = n - need;
    }
  }
  lineN(lid) {
    return lid < this.H ? this.W : this.H;
  }
  lineRuns(lid) {
    return lid < this.H ? this.rows[lid] : this.cols[lid - this.H];
  }
  lineCell(lid, pos) {
    return lid < this.H ? lid * this.W + pos : pos * this.W + (lid - this.H);
  }
  gatherLine(lid, out) {
    const n = this.lineN(lid);
    for (let i = 0; i < n; i++) out[i] = this.cells[this.lineCell(lid, i)];
  }
  enqueue(lid) {
    if (!this.queued[lid]) {
      this.queued[lid] = 1;
      this.queue.push(lid);
    }
  }
}

function assign(s, cell, val) {
  s.cells[cell] = val;
  s.trail.push(cell);
  s.unknownCount--;
  const r = (cell / s.W) | 0;
  const c = cell % s.W;
  s.lineUnknown[r]--;
  s.lineUnknown[s.H + c]--;
  s.enqueue(r);
  s.enqueue(s.H + c);
}

function undoTo(s, cp) {
  // Reverting cells changes exactly their own row and column: those lines must
  // be re-solved, or propagation goes stale after the first backtrack / probe
  // rollback and the search degenerates into blind guessing. Collect the
  // affected lines while popping, then rebuild the queue from them.
  const affected = [];
  while (s.trail.length > cp) {
    const cell = s.trail.pop();
    s.cells[cell] = UNKNOWN;
    s.unknownCount++;
    const r = (cell / s.W) | 0;
    const c = cell % s.W;
    s.lineUnknown[r]++;
    s.lineUnknown[s.H + c]++;
    affected.push(r, s.H + c);
  }
  s.queue.length = 0;
  s.qhead = 0;
  s.queued.fill(0);
  for (let i = 0; i < affected.length; i++) s.enqueue(affected[i]);
}

function charge(s, cost) {
  if (s.creditsUsed + cost > s.allowance) return false;
  if (globalCredits + cost > GLOBAL_CREDIT_CAP) return false;
  s.creditsUsed += cost;
  globalCredits += cost;
  return true;
}

// Constraint propagation to a fixed point (or contradiction / solved / suspended).
function propagate(s) {
  while (s.qhead < s.queue.length) {
    const lid = s.queue[s.qhead++];
    s.queued[lid] = 0;
    const n = s.lineN(lid);
    const runs = s.lineRuns(lid);
    if (!charge(s, lineCost(n, runs.length))) return 'suspended';
    s.gatherLine(lid, s.lw.cells);
    const res = solveLine(s.lw, s.lw.cells, n, runs, false);
    if (!res.ok) return 'contradiction';
    for (let i = 0; i < res.forced.length; i++) {
      const pos = res.forced[i][0];
      const val = res.forced[i][1];
      const cell = s.lineCell(lid, pos);
      if (s.cells[cell] === UNKNOWN) assign(s, cell, val);
      else if (s.cells[cell] !== val) return 'contradiction';
    }
  }
  if (s.unknownCount === 0) {
    return validateGrid(s.cells, s.W, s.H, s.rows, s.cols) ? 'solved' : 'contradiction';
  }
  return 'fixedpoint';
}

function keyLess(a, b) {
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return a[i] < b[i];
  }
  return false;
}

// Ranking key for an unknown cell: slack of its row + slack of its column
// (small = tightly constrained), then unknowns in row + column, then index.
// Pure arithmetic on precomputed slack: selecting a branch costs no DP.
function rankKey(s, cell) {
  const r = (cell / s.W) | 0;
  const c = cell % s.W;
  return [
    s.lineSlack[r] + s.lineSlack[s.H + c],
    s.lineUnknown[r] + s.lineUnknown[s.H + c],
    cell,
  ];
}

// Highest-ranked unknown cell, optionally skipping cells in `skip` (a Set).
function selectBranch(s, skip) {
  let best = -1;
  let bestKey = null;
  for (let cell = 0; cell < s.N; cell++) {
    if (s.cells[cell] !== UNKNOWN) continue;
    if (skip && skip.has(cell)) continue;
    const key = rankKey(s, cell);
    if (bestKey === null || keyLess(key, bestKey)) {
      bestKey = key;
      best = cell;
    }
  }
  return best;
}

// Value order for a cell: support weights in the intersecting line with
// smaller slack (the more constrained line). Greater support first; ties try
// empty first.
function orderValues(s, cell) {
  const r = (cell / s.W) | 0;
  const c = cell % s.W;
  const lid = s.lineSlack[r] <= s.lineSlack[s.H + c] ? r : s.H + c;
  const n = s.lineN(lid);
  const runs = s.lineRuns(lid);
  s.gatherLine(lid, s.lw.cells);
  if (charge(s, lineCost(n, runs.length))) {
    lineCounts(s.lw, s.lw.cells, n, runs);
    const w = lineWeights(s.lw, s.lw.cells, n, runs);
    const pos = lid < s.H ? c : r;
    if (w.fillW[pos] > w.emptyW[pos]) return [FILLED, EMPTY];
  }
  return [EMPTY, FILLED];
}

function noteProbe(s) {
  const depth = s.frames.length;
  if (depth === 0) s.rootProbes++;
  else s.frames[depth - 1].probes++;
}

// Failed-literal probing on one candidate cell.
// Returns {type:'solved',grid} | {type:'contradiction'} | {type:'assigned',cell,value}
//       | {type:'branch',cell,values,forced1,forced2} | {type:'suspended'}.
// forced1/forced2 are the cells each trial forced (including the assumption).
function probe(s, cell) {
  noteProbe(s);
  const vals = orderValues(s, cell);
  const cp = s.trail.length;
  const creditsBefore = s.creditsUsed;
  const recs = [];
  for (let t = 0; t < 2; t++) {
    assign(s, cell, vals[t]);
    const st = propagate(s);
    const forced = s.trail.length - cp;
    if (st === 'solved') {
      const grid = s.cells.slice();
      undoTo(s, cp);
      s.probeCredits += s.creditsUsed - creditsBefore;
      return { type: 'solved', grid };
    }
    recs.push({ st, forced });
    undoTo(s, cp);
    if (st === 'suspended') {
      s.probeCredits += s.creditsUsed - creditsBefore;
      return { type: 'suspended' };
    }
  }
  s.probeCredits += s.creditsUsed - creditsBefore;
  const r1 = recs[0];
  const r2 = recs[1];
  if (r1.st === 'contradiction' && r2.st === 'contradiction') return { type: 'contradiction' };
  if (r1.st === 'contradiction') return { type: 'assigned', cell, value: vals[1] };
  if (r2.st === 'contradiction') return { type: 'assigned', cell, value: vals[0] };
  if (r1.forced > r2.forced) return { type: 'branch', cell, values: vals, forced1: r1.forced, forced2: r2.forced };
  if (r2.forced > r1.forced) return { type: 'branch', cell, values: [vals[1], vals[0]], forced1: r1.forced, forced2: r2.forced };
  return { type: 'branch', cell, values: vals, forced1: r1.forced, forced2: r2.forced };
}

function pushFrame(s, cell, values) {
  const fr = { cell, checkpoint: s.trail.length, values, next: 1, probes: 0 };
  s.frames.push(fr);
  assign(s, cell, values[0]);
  s.branches++;
  if (!charge(s, 32)) {
    // Charge failed only when credits are already exhausted; the branch stands,
    // the loop top will suspend on the next iteration.
  }
}

// Unwind to the most recent frame with an untried value. Returns false if none.
function backtrack(s) {
  while (s.frames.length > 0) {
    const fr = s.frames.pop();
    undoTo(s, fr.checkpoint);
    if (fr.next < 2) {
      const v = fr.values[fr.next++];
      s.frames.push(fr);
      assign(s, fr.cell, v);
      s.branches++;
      return true;
    }
  }
  return false;
}

// Improved fallback from row witnesses at the root fixed point (respects all root
// deductions and every row clue); falls back to the leftmost grid per row otherwise.
function captureImprovedFallback(s) {
  const fb = s.fallback.slice();
  for (let r = 0; r < s.H; r++) {
    const n = s.W;
    const runs = s.rows[r];
    s.gatherLine(r, s.lw.cells);
    const res = solveLine(s.lw, s.lw.cells, n, runs, true);
    if (res.ok && res.witness) {
      for (let c = 0; c < n; c++) fb[r * s.W + c] = res.witness[c];
    }
  }
  s.fallback = fb;
}

// Run one solver until solved / failed / suspended (allowance or global cap reached).
function solveInstance(s) {
  if (s.status === 'new') {
    for (let r = 0; r < s.H; r++) s.enqueue(r);
    for (let c = 0; c < s.W; c++) s.enqueue(s.H + c);
    s.status = 'solving';
  }
  for (;;) {
    if (s.creditsUsed >= s.allowance) return 'suspended';
    if (globalCredits >= GLOBAL_CREDIT_CAP) return 'suspended';
    if (s.branches >= BRANCH_LIMIT) return 'failed';
    const st = propagate(s);
    if (st === 'suspended') return 'suspended';
    if (st === 'contradiction') {
      if (!backtrack(s)) return 'failed';
      continue;
    }
    if (st === 'solved') return 'solved';
    // fixed point with unknowns remaining
    if (!s.rootFixed && s.frames.length === 0) {
      captureImprovedFallback(s);
      s.rootFixed = true;
    }
    // Probe phase: failed-literal probing is the main inference on these
    // loose puzzles (line solving alone forces ~0-6% of cells). Probe the
    // best candidates until one yields a deduction / contradiction /
    // solution, or the per-node probe budget is spent; then branch on the
    // most constraining probed candidate. Probing runs at every depth: the
    // old depth<=7 / 2-per-node caps starved it (v1 ran ~1 probe per
    // instance and the search then thrashed for thousands of branches).
    const maxProbes = s.frames.length === 0 ? 16 : 6;
    const probed = new Set();
    let bestBranch = null; // {cell, values, hi, lo, key}
    let probesDone = 0;
    let acted = false;
    while (probesDone < maxProbes && s.probeCredits < 0.6 * s.allowance) {
      const cell = selectBranch(s, probed);
      if (cell < 0) break;
      probed.add(cell);
      probesDone++;
      const pr = probe(s, cell);
      if (pr.type === 'solved') {
        s.cells.set(pr.grid);
        return 'solved';
      }
      if (pr.type === 'contradiction') {
        if (!backtrack(s)) return 'failed';
        acted = true;
        break;
      }
      if (pr.type === 'assigned') {
        assign(s, pr.cell, pr.value);
        acted = true;
        break;
      }
      if (pr.type === 'suspended') return 'suspended';
      // Both values survived: remember the most constraining candidate.
      const hi = pr.forced1 > pr.forced2 ? pr.forced1 : pr.forced2;
      const lo = pr.forced1 < pr.forced2 ? pr.forced1 : pr.forced2;
      const key = rankKey(s, cell);
      if (
        bestBranch === null ||
        hi > bestBranch.hi ||
        (hi === bestBranch.hi && lo > bestBranch.lo) ||
        (hi === bestBranch.hi && lo === bestBranch.lo && keyLess(key, bestBranch.key))
      ) {
        bestBranch = { cell, values: pr.values, hi, lo, key };
      }
    }
    if (acted) continue;
    if (bestBranch !== null) {
      pushFrame(s, bestBranch.cell, bestBranch.values);
      continue;
    }
    const cell = selectBranch(s);
    if (cell < 0) return 'failed';
    pushFrame(s, cell, orderValues(s, cell));
  }
}

// ---------- driver ----------
function main() {
  const inputDir = process.argv[2] || '/input';
  const outputDir = process.argv[3] || '/output';
  const names = fs
    .readdirSync(inputDir)
    .filter((d) => {
      try {
        return fs.statSync(path.join(inputDir, d)).isDirectory();
      } catch (e) {
        return false;
      }
    })
    .sort();
  const solvers = [];
  for (const id of names) {
    const text = fs.readFileSync(path.join(inputDir, id, 'puzzle.txt'), 'utf8');
    const p = parsePuzzle(text);
    const s = new Solver(id, p.W, p.H, p.rows, p.cols);
    s.fallback = leftmostFallback(p.W, p.H, p.rows);
    writeSolution(outputDir, id, s.fallback, p.W, p.H);
    solvers.push(s);
  }
  // Smallest first so easy instances bank solutions early; ties by instance id.
  solvers.sort((a, b) => a.N - b.N || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0));
  // Phase 1: first-round allowance each, in size order. The small instances
  // solve here; the big loose ones suspend (their root propagation alone
  // forces ~0-6% of cells, so they need real search budget).
  for (const s of solvers) s.allowance = FIRST_BASE + FIRST_PER_CELL * s.N;
  for (const s of solvers) {
    if (globalCredits >= GLOBAL_CREDIT_CAP) break;
    const st = solveInstance(s);
    if (st === 'solved') {
      s.status = 'solved';
      writeSolution(outputDir, s.id, s.cells, s.W, s.H);
    } else if (st === 'failed') {
      s.status = 'failed';
      writeSolution(outputDir, s.id, s.fallback, s.W, s.H);
    } else {
      s.status = 'suspended';
    }
  }
  // Phase 2: one sequential pass over the unsolved instances, smallest
  // first, topping each one's allowance up to its phase-2 cap. Sequential
  // (not round-robin): round-robin +1M/visit spreads the budget evenly, so
  // a medium instance that needs ~350M never accumulates it while harder
  // ones eat the shared cap. Solver state is preserved between phases, so a
  // suspended search resumes where it stopped.
  for (const s of solvers) {
    if (s.status === 'solved' || s.status === 'failed') continue;
    if (globalCredits >= GLOBAL_CREDIT_CAP) break;
    s.allowance += s.N <= PHASE2_AREA_CUTOFF ? PHASE2_CAP_SMALL : PHASE2_CAP_LARGE;
    const st = solveInstance(s);
    if (st === 'solved') {
      s.status = 'solved';
      writeSolution(outputDir, s.id, s.cells, s.W, s.H);
    } else if (st === 'failed') {
      s.status = 'failed';
      writeSolution(outputDir, s.id, s.fallback, s.W, s.H);
    } else {
      s.status = 'suspended';
    }
  }
  for (const s of solvers) {
    if (s.status !== 'solved') writeSolution(outputDir, s.id, s.fallback, s.W, s.H);
  }
}

main();
