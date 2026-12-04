// Nonogram solver: exact line solving (forward/backward DP), full probing, and depth-first search.
// Cells: 0 unknown, 1 filled, 2 empty. Deterministic: no randomness, no clock-dependent branching of the search order.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const T0 = Date.now();
const WALL = 54000;

function parse(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return { W, H, rows: lines.slice(1, 1 + H).map(clue), cols: lines.slice(1 + H, 1 + H + W).map(clue) };
}

class Solver {
  constructor(p) {
    this.W = p.W;
    this.H = p.H;
    this.lines = [...p.rows, ...p.cols]; // 0..H-1 rows, H..H+W-1 columns
    this.N = Math.max(p.W, p.H);
    const N2 = this.N + 3;
    this.cf = new Int32Array(N2);
    this.emp = new Int32Array(N2);
    this.ff = new Int32Array(N2);
    this.lf = new Int32Array(N2);
    this.ps = new Int32Array(N2);
    this.cover = new Int32Array(N2);
    this.gaps = new Int32Array(N2);
    this.Lc = new Int32Array(N2 * (N2 + 2));
    this.Rc = new Int32Array(N2 * (N2 + 2));
    this.lastR = new Int32Array(N2 * (N2 + 2));
    this.nodes = 0;
    this.deadline = 0;
    this.timeout = false;
  }

  // Solve one line in place on `cells` (length n). Returns -1 on contradiction, else the number of newly set cells.
  // Placements of block j start at ps[j]+d, d in [0,S] (S = slack). Lc/Rc hold prefix/suffix counts of left- and
  // right-valid placements, so a placement is valid iff both sides are; cost is O(k*S) a line.
  solveLine(clue, cells, n) {
    const k = clue.length;
    const pf = this.cf, emp = this.emp, ff = this.ff, lf = this.lf;
    pf[0] = 0;
    emp[0] = 0;
    for (let i = 0; i < n; i++) {
      pf[i + 1] = pf[i] + (cells[i] === 1 ? 1 : 0);
      emp[i + 1] = emp[i] + (cells[i] === 2 ? 1 : 0);
    }
    if (k === 0) {
      if (pf[n] > 0) return -1;
      let ch = 0;
      for (let i = 0; i < n; i++) if (cells[i] === 0) {
        cells[i] = 2;
        ch++;
      }
      return ch;
    }
    // lf[i]: last filled index < i (-1 none); ff[i]: first filled index >= i (n none)
    let last = -1;
    for (let i = 0; i <= n; i++) {
      lf[i] = last;
      if (i < n && cells[i] === 1) last = i;
    }
    let nxt = n;
    for (let i = n; i >= 0; i--) {
      if (i < n && cells[i] === 1) nxt = i;
      ff[i] = nxt;
    }
    const ps = this.ps;
    let tot = 0;
    for (let j = 0; j < k; j++) {
      ps[j] = tot;
      tot += clue[j] + 1;
    }
    const S = n - (tot - 1);
    const W1 = S + 2; // row stride (indices 0..S+1)
    const Lc = this.Lc, Rc = this.Rc, lastR = this.lastR;
    // forward: Lc[j*W1 + d + 1] = number of left-valid d' <= d
    for (let j = 0; j < k; j++) {
      const base = j * W1;
      const b = clue[j];
      Lc[base] = 0;
      for (let d = 0; d <= S; d++) {
        const s = ps[j] + d, e = s + b;
        let ok = emp[e] === emp[s];
        if (ok) {
          if (j === 0) ok = pf[s] === 0;
          else {
            let dlo = lf[s] + 1 - ps[j - 1] - clue[j - 1];
            if (dlo < 0) dlo = 0;
            const pb = (j - 1) * W1;
            ok = dlo <= d && Lc[pb + d + 1] - Lc[pb + dlo] > 0;
          }
        }
        Lc[base + d + 1] = Lc[base + d] + (ok ? 1 : 0);
      }
    }
    // backward: Rc[j*W1 + d] = number of right-valid d' >= d; lastR[j*W1 + d + 1] = largest right-valid d' <= d (or -1)
    for (let j = k - 1; j >= 0; j--) {
      const base = j * W1;
      const b = clue[j];
      Rc[base + S + 1] = 0;
      for (let d = S; d >= 0; d--) {
        const s = ps[j] + d, e = s + b;
        let ok = emp[e] === emp[s];
        if (ok) {
          if (j === k - 1) ok = pf[n] === pf[e];
          else {
            let dhi = ff[e] - ps[j + 1];
            if (dhi > S) dhi = S;
            const nb = (j + 1) * W1;
            ok = d <= dhi && Rc[nb + d] - Rc[nb + dhi + 1] > 0;
          }
        }
        Rc[base + d] = Rc[base + d + 1] + (ok ? 1 : 0);
      }
      lastR[base] = -1;
      for (let d = 0; d <= S; d++) lastR[base + d + 1] = Rc[base + d] - Rc[base + d + 1] > 0 ? d : lastR[base + d];
    }
    const cover = this.cover, gaps = this.gaps;
    cover.fill(0, 0, n + 1);
    gaps.fill(0, 0, n + 1);
    let any = false;
    for (let j = 0; j < k; j++) {
      const base = j * W1, b = clue[j];
      for (let d = 0; d <= S; d++) {
        if (Lc[base + d + 1] === Lc[base + d] || Rc[base + d] === Rc[base + d + 1]) continue;
        const s = ps[j] + d;
        cover[s]++;
        cover[s + b]--;
        if (j === 0) any = true;
      }
    }
    if (!any) return -1;
    // gap 0: cells before block 0
    {
      let d2 = ff[0] - ps[0];
      if (d2 > S) d2 = S;
      const lr = lastR[d2 + 1];
      if (lr >= 0) {
        gaps[0]++;
        gaps[ps[0] + lr]--;
      }
    }
    for (let j = 1; j < k; j++) {
      const pb = (j - 1) * W1, base = j * W1, bp = clue[j - 1];
      for (let d1 = 0; d1 <= S; d1++) {
        if (Lc[pb + d1 + 1] === Lc[pb + d1] || Rc[pb + d1] === Rc[pb + d1 + 1]) continue;
        const e1 = ps[j - 1] + d1 + bp;
        let d2 = ff[e1] - ps[j];
        if (d2 > S) d2 = S;
        if (d2 < d1) continue;
        const lr = lastR[base + d2 + 1];
        if (lr >= d1) {
          gaps[e1]++;
          gaps[ps[j] + lr]--;
        }
      }
    }
    {
      const pb = (k - 1) * W1, bp = clue[k - 1];
      for (let d1 = 0; d1 <= S; d1++) {
        if (Lc[pb + d1 + 1] === Lc[pb + d1]) continue;
        const e1 = ps[k - 1] + d1 + bp;
        if (pf[n] === pf[e1]) {
          gaps[e1]++;
          gaps[n]--;
        }
      }
    }
    let changed = 0, cv = 0, gv = 0;
    for (let i = 0; i < n; i++) {
      cv += cover[i];
      gv += gaps[i];
      const canFill = cv > 0, ce = gv > 0;
      const c = cells[i];
      if (c === 0) {
        if (canFill && !ce) {
          cells[i] = 1;
          changed++;
        } else if (!canFill && ce) {
          cells[i] = 2;
          changed++;
        } else if (!canFill && !ce) return -1;
      } else if (c === 1 && !canFill) return -1;
      else if (c === 2 && !ce) return -1;
    }
    return changed;
  }

  checkLine(clue, cells, n) {
    let j = 0, run = 0;
    for (let i = 0; i <= n; i++) {
      if (i < n && cells[i] === 1) run++;
      else if (run) {
        if (j >= clue.length || clue[j] !== run) return false;
        j++;
        run = 0;
      }
    }
    return j === clue.length;
  }

  // Propagate to a fixpoint. g: grid. dirty: Uint8Array over all lines. Returns false on contradiction.
  propagate(g, dirty) {
    const { W, H } = this;
    const total = H + W;
    const line = this.lineBuf ?? (this.lineBuf = new Uint8Array(this.N));
    const before = this.beforeBuf ?? (this.beforeBuf = new Uint8Array(this.N));
    const stack = [];
    for (let l = total - 1; l >= 0; l--) if (dirty[l]) stack.push(l);
    while (stack.length) {
      const l = stack.pop();
      dirty[l] = 0;
      const isRow = l < H;
      const n = isRow ? W : H;
      if (isRow) for (let x = 0; x < n; x++) line[x] = g[l * W + x];
      else for (let y = 0; y < n; y++) line[y] = g[y * W + (l - H)];
      let unk = 0;
      for (let i = 0; i < n; i++) {
        const c = line[i];
        before[i] = c;
        if (c === 0) unk++;
      }
      if (unk === 0) {
        if (!this.checkLine(this.lines[l], line, n)) return false;
        continue;
      }
      const r = this.solveLine(this.lines[l], line, n);
      if (r < 0) return false;
      if (r === 0) continue;
      for (let i = 0; i < n; i++) {
        if (line[i] !== before[i]) {
          if (isRow) {
            g[l * W + i] = line[i];
            const cl = H + i;
            if (!dirty[cl]) {
              dirty[cl] = 1;
              stack.push(cl);
            }
          } else {
            g[i * W + (l - H)] = line[i];
            if (!dirty[i]) {
              dirty[i] = 1;
              stack.push(i);
            }
          }
        }
      }
    }
    return true;
  }

  markDirtyAll() {
    return new Uint8Array(this.H + this.W).fill(1);
  }

  // Try a value at a cell on a copy; returns the resulting grid or null on contradiction.
  tryCell(g, pos, v) {
    const h = g.slice();
    h[pos] = v;
    const d = new Uint8Array(this.H + this.W);
    d[(pos / this.W) | 0] = 1;
    d[this.H + (pos % this.W)] = 1;
    return this.propagate(h, d) ? h : null;
  }

  // Probe unknown cells whose row or column changed since they were last probed, until nothing more is learned.
  // st = {line: Int32Array stamps per line, cell: Int32Array probe time per cell, score: Int32Array}, clock in this.clock.
  probe(g, st) {
    const { W, H } = this;
    const size = W * H;
    for (;;) {
      let progress = false;
      for (let pos = 0; pos < size; pos++) {
        if (g[pos] !== 0) continue;
        const y = (pos / W) | 0, x = pos - y * W;
        const t = st.cell[pos];
        if (t > 0 && st.line[y] <= t && st.line[H + x] <= t) continue;
        const a = this.tryCell(g, pos, 1);
        const b = this.tryCell(g, pos, 2);
        st.cell[pos] = ++this.clock;
        if (!a && !b) return false;
        if (!a || !b) {
          const src = a ?? b;
          for (let q = 0; q < size; q++) {
            if (g[q] !== src[q]) {
              g[q] = src[q];
              st.line[(q / W) | 0] = this.clock;
              st.line[H + (q % W)] = this.clock;
            }
          }
          this.clock++;
          progress = true;
          continue;
        }
        let ca = 0, cb = 0;
        for (let q = 0; q < size; q++) {
          if (g[q] !== 0) continue;
          const xa = a[q], xb = b[q];
          if (xa !== 0) ca++;
          if (xb !== 0) cb++;
          if (xa !== 0 && xa === xb) {
            g[q] = xa;
            st.line[(q / W) | 0] = this.clock;
            st.line[H + (q % W)] = this.clock;
            progress = true;
          }
        }
        st.score[pos] = ca * cb + ca + cb;
        this.clock++;
      }
      if (!progress) break;
      if (Date.now() > this.deadline) {
        this.timeout = true;
        return true;
      }
    }
    return true;
  }

  search(g, st, parent) {
    if (this.timeout || Date.now() > this.deadline) {
      this.timeout = true;
      return null;
    }
    this.nodes++;
    if (this.nodeCap && this.nodes > this.nodeCap) return null;
    const { W, H } = this;
    const size = W * H;
    if (!this.propagate(g, this.markDirtyAll())) return null;
    if (parent) {
      for (let q = 0; q < size; q++) {
        if (g[q] !== parent[q]) {
          st.line[(q / W) | 0] = this.clock;
          st.line[H + (q % W)] = this.clock;
        }
      }
      this.clock++;
    }
    if (!this.probe(g, st)) return null;
    if (this.timeout) return null;
    let best = -1, bs = -1;
    for (let q = 0; q < size; q++) {
      if (g[q] === 0 && st.score[q] > bs) {
        bs = st.score[q];
        best = q;
      }
    }
    if (best < 0) return g; // fully determined and consistent
    for (const v of [1, 2]) {
      const h = g.slice();
      h[best] = v;
      const c = { line: st.line.slice(), cell: st.cell.slice(), score: st.score.slice() };
      c.line[(best / W) | 0] = this.clock;
      c.line[H + (best % W)] = this.clock;
      this.clock++;
      const r = this.search(h, c, g);
      if (r) return r;
      if (this.timeout) return null;
    }
    return null;
  }

  // ---- belief propagation over line states -------------------------------------------------------------------------
  // The states of a line: gap G_j (empty cells, self loop) and block cells B_j,1..b_j, in order G_0 B_0.. G_1 B_1.. G_k.
  buildStates(l) {
    const clue = this.lines[l];
    const filled = [], p1 = [], p2 = [], s1 = [], s2 = [];
    let idx = 0;
    const gapIdx = [];
    const lastB = [];
    const firstB = [];
    for (let j = 0; j <= clue.length; j++) {
      gapIdx.push(idx);
      filled.push(0);
      idx++;
      if (j < clue.length) {
        firstB.push(idx);
        for (let t = 0; t < clue[j]; t++) {
          filled.push(1);
          idx++;
        }
        lastB.push(idx - 1);
      }
    }
    const T = idx;
    for (let s = 0; s < T; s++) {
      p1.push(-1);
      p2.push(-1);
      s1.push(-1);
      s2.push(-1);
    }
    const link = (a, b) => {
      if (p1[b] < 0) p1[b] = a;
      else p2[b] = a;
      if (s1[a] < 0) s1[a] = b;
      else s2[a] = b;
    };
    for (let j = 0; j <= clue.length; j++) {
      const g = gapIdx[j];
      link(g, g);
      if (j < clue.length) {
        link(g, firstB[j]);
        for (let t = firstB[j]; t < lastB[j]; t++) link(t, t + 1);
        link(lastB[j], gapIdx[j + 1]);
      }
    }
    const fin = [gapIdx[clue.length]];
    if (clue.length) fin.push(lastB[clue.length - 1]);
    return { T, filled: Uint8Array.from(filled), p1: Int32Array.from(p1), p2: Int32Array.from(p2), s1: Int32Array.from(s1), s2: Int32Array.from(s2), fin, start: clue.length ? [0, firstB[0]] : [0] };
  }

  // prior: P(filled) per cell; writes the marginal P(filled) into out. Returns false if no arrangement has mass.
  lineBP(st, n, prior, out) {
    const { T, filled, p1, p2, s1, s2 } = st;
    const A = this.bpA && this.bpA.length >= (n + 1) * T ? this.bpA : (this.bpA = new Float64Array((this.N + 1) * 72));
    const B = this.bpB && this.bpB.length >= (n + 1) * T ? this.bpB : (this.bpB = new Float64Array((this.N + 1) * 72));
    // forward
    for (let i = 0; i < n; i++) {
      const o = i * T;
      const pf = prior[i], pe = 1 - pf;
      let sum = 0;
      if (i === 0) {
        for (let q = 0; q < T; q++) A[q] = 0;
        for (const q of st.start) A[q] = filled[q] ? pf : pe;
        sum = 0;
        for (let q = 0; q < T; q++) sum += A[q];
      } else {
        const po = o - T;
        for (let q = 0; q < T; q++) {
          let v = 0;
          const a = p1[q];
          if (a >= 0) {
            v = A[po + a];
            const b = p2[q];
            if (b >= 0) v += A[po + b];
          }
          v *= filled[q] ? pf : pe;
          A[o + q] = v;
          sum += v;
        }
      }
      if (!(sum > 0)) return false;
      const inv = 1 / sum;
      for (let q = 0; q < T; q++) A[o + q] *= inv;
    }
    // backward
    {
      const o = (n - 1) * T;
      for (let q = 0; q < T; q++) B[o + q] = 0;
      for (const q of st.fin) B[o + q] = 1;
    }
    for (let i = n - 2; i >= 0; i--) {
      const o = i * T, no = o + T;
      const pf = prior[i + 1], pe = 1 - pf;
      let sum = 0;
      for (let q = 0; q < T; q++) {
        let v = 0;
        const a = s1[q];
        if (a >= 0) {
          v = B[no + a] * (filled[a] ? pf : pe);
          const b = s2[q];
          if (b >= 0) v += B[no + b] * (filled[b] ? pf : pe);
        }
        B[o + q] = v;
        sum += v;
      }
      if (!(sum > 0)) return false;
      const inv = 1 / sum;
      for (let q = 0; q < T; q++) B[o + q] *= inv;
    }
    for (let i = 0; i < n; i++) {
      const o = i * T;
      let f = 0, tot = 0;
      for (let q = 0; q < T; q++) {
        const v = A[o + q] * B[o + q];
        tot += v;
        if (filled[q]) f += v;
      }
      if (!(tot > 0)) return false;
      out[i] = f / tot;
    }
    return true;
  }

  // One sweep of message passing; msgR/msgC hold log-odds from a row/column to its cells. Returns false on failure.
  sweep(g, damp) {
    const { W, H } = this;
    const prior = this.prior, out = this.outm;
    const eps = 1e-6;
    const logit = (p) => Math.log(p / (1 - p));
    for (let pass = 0; pass < 2; pass++) {
      const rows = pass === 0;
      const cnt = rows ? H : W;
      const n = rows ? W : H;
      for (let c = 0; c < cnt; c++) {
        const l = rows ? c : H + c;
        const st = this.states[l];
        for (let i = 0; i < n; i++) {
          const q = rows ? c * W + i : i * W + c;
          const v = g[q];
          if (v === 1) prior[i] = 1 - eps;
          else if (v === 2) prior[i] = eps;
          else {
            const m = rows ? this.msgC[q] : this.msgR[q];
            prior[i] = 1 / (1 + Math.exp(-m));
          }
        }
        if (!this.lineBP(st, n, prior, out)) return false;
        for (let i = 0; i < n; i++) {
          const q = rows ? c * W + i : i * W + c;
          if (g[q] !== 0) continue;
          let o = out[i];
          if (o < eps) o = eps;
          else if (o > 1 - eps) o = 1 - eps;
          let pr = prior[i];
          if (pr < eps) pr = eps;
          else if (pr > 1 - eps) pr = 1 - eps;
          let m = logit(o) - logit(pr);
          if (m > 12) m = 12;
          else if (m < -12) m = -12;
          const arr = rows ? this.msgR : this.msgC;
          arr[q] = damp * arr[q] + (1 - damp) * m;
        }
      }
    }
    return true;
  }

  // Decimation: fix the most confident cells (a fraction of the unknowns), propagate exactly, repeat.
  decimate(g0, frac, sweeps, finish, maxNodes) {
    const { W, H } = this;
    const size = W * H;
    let g = g0.slice();
    this.msgR.fill(0);
    this.msgC.fill(0);
    let first = true;
    for (let guard = 0; guard < 100000; guard++) {
      let unk = 0;
      for (let q = 0; q < size; q++) if (g[q] === 0) unk++;
      if (unk === 0) return g;
      if (unk <= finish) {
        const st = { line: new Int32Array(W + H), cell: new Int32Array(size), score: new Int32Array(size) };
        this.clock = 1;
        this.nodes = 0;
        this.nodeCap = maxNodes;
        return this.search(g, st, null);
      }
      if (Date.now() > this.deadline) {
        this.timeout = true;
        return null;
      }
      const ns = first ? sweeps * 5 : sweeps;
      first = false;
      for (let t = 0; t < ns; t++) if (!this.sweep(g, 0.4)) return null;
      const cand = [];
      for (let q = 0; q < size; q++) if (g[q] === 0) cand.push(q);
      const bel = (q) => this.msgR[q] + this.msgC[q];
      cand.sort((a, b) => Math.abs(bel(b)) - Math.abs(bel(a)) || a - b);
      let m = Math.max(1, Math.ceil(unk * frac));
      for (;;) {
        const h = g.slice();
        let okAll = true;
        for (let t = 0; t < m; t++) {
          const q = cand[t];
          if (h[q] !== 0) continue;
          h[q] = bel(q) >= 0 ? 1 : 2;
          const d = new Uint8Array(H + W);
          d[(q / W) | 0] = 1;
          d[H + (q % W)] = 1;
          if (!this.propagate(h, d)) {
            okAll = false;
            break;
          }
        }
        if (okAll) {
          g = h;
          break;
        }
        if (m > 1) {
          m = Math.max(1, m >> 1);
          continue;
        }
        // a single most-confident cell failed by propagation alone: it takes the other value
        const q = cand[0];
        const h2 = g.slice();
        h2[q] = bel(q) >= 0 ? 2 : 1;
        const d = new Uint8Array(H + W);
        d[(q / W) | 0] = 1;
        d[H + (q % W)] = 1;
        if (!this.propagate(h2, d)) return null;
        g = h2;
        break;
      }
    }
    return null;
  }

  solve(budgetMs) {
    this.deadline = Date.now() + budgetMs;
    const { W, H } = this;
    const size = W * H;
    this.states = this.lines.map((_, l) => this.buildStates(l));
    this.msgR = new Float64Array(size);
    this.msgC = new Float64Array(size);
    this.prior = new Float64Array(this.N);
    this.outm = new Float64Array(this.N);
    const g = new Uint8Array(size);
    if (!this.propagate(g, this.markDirtyAll())) return null;
    const plans = [[0.03, 3, 400], [0.015, 4, 550], [0.008, 5, 300], [0.004, 6, 700], [0.002, 8, 200], [0.02, 3, 250]];
    for (let a = 0; a < plans.length; a++) {
      const left = this.deadline - Date.now();
      if (left <= 0) break;
      this.timeout = false;
      const saveDeadline = this.deadline;
      this.deadline = Date.now() + left / (plans.length - a);
      const r = this.decimate(g, plans[a][0], plans[a][1], plans[a][2], 20000);
      this.deadline = saveDeadline;
      if (r) return r;
    }
    return null;
  }
}

function verify(p, g) {
  const { W, H } = p;
  const clueOf = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === 1) run++;
      else if (run) {
        out.push(run);
        run = 0;
      }
    }
    if (run) out.push(run);
    return out;
  };
  const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    const r = [];
    for (let x = 0; x < W; x++) r.push(g[y * W + x]);
    if (!eq(clueOf(r), p.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const c = [];
    for (let y = 0; y < H; y++) c.push(g[y * W + x]);
    if (!eq(clueOf(c), p.cols[x])) return false;
  }
  return true;
}

function main() {
  const ids = readdirSync(I).sort();
  const puzzles = ids.map((id) => parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')));
  // Smaller puzzles first so a hard one cannot starve the easy ones.
  const order = ids.map((_, i) => i).sort((a, b) => puzzles[a].W * puzzles[a].H - puzzles[b].W * puzzles[b].H || a - b);
  const answers = new Map();
  let left = order.length;
  for (const i of order) {
    const p = puzzles[i];
    const remaining = WALL - (Date.now() - T0);
    const budget = Math.max(500, remaining / left);
    const s = new Solver(p);
    const g = s.solve(budget);
    left--;
    if (g && verify(p, g)) answers.set(i, g);
    if (process.env.NONO_LOG) console.error(ids[i], p.W + 'x' + p.H, g ? 'ok' : 'FAIL', s.nodes, Date.now() - T0);
  }
  for (let i = 0; i < ids.length; i++) {
    const p = puzzles[i];
    const g = answers.get(i);
    const rows = [];
    for (let y = 0; y < p.H; y++) {
      let r = '';
      for (let x = 0; x < p.W; x++) r += g && g[y * p.W + x] === 1 ? '#' : '.';
      rows.push(r);
    }
    mkdirSync(join(O, ids[i]), { recursive: true });
    writeFileSync(join(O, ids[i], 'solution.txt'), rows.join('\n') + '\n');
  }
}

main();
