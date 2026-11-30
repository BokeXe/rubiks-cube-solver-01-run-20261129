import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Kociemba two-phase solver, runtime-generated tables, IDA* on total length.
// Budgets are node counts, never the clock, so both executions agree.

const FACES = 'URFDLB';
const BM = [
  [[3,0,1,2,4,5,6,7],[0,0,0,0,0,0,0,0],[3,0,1,2,4,5,6,7,8,9,10,11],[0,0,0,0,0,0,0,0,0,0,0,0]],
  [[4,1,2,0,7,5,6,3],[2,0,0,1,1,0,0,2],[8,1,2,3,11,5,6,7,4,9,10,0],[0,0,0,0,0,0,0,0,0,0,0,0]],
  [[1,5,2,3,0,4,6,7],[1,2,0,0,2,1,0,0],[0,9,2,3,4,8,6,7,1,5,10,11],[0,1,0,0,0,1,0,0,1,1,0,0]],
  [[0,1,2,3,5,6,7,4],[0,0,0,0,0,0,0,0],[0,1,2,3,5,6,7,4,8,9,10,11],[0,0,0,0,0,0,0,0,0,0,0,0]],
  [[0,2,6,3,4,1,5,7],[0,1,2,0,0,2,1,0],[0,1,10,3,4,5,9,7,8,2,6,11],[0,0,0,0,0,0,0,0,0,0,0,0]],
  [[0,1,3,7,4,5,2,6],[0,0,1,2,0,0,2,1],[0,1,2,11,4,5,6,10,8,9,3,7],[0,0,0,1,0,0,0,1,0,0,1,1]],
];
const CF = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const EF = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const CC = ['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'];
const EC = ['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'];

function parse(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const cols = CF[i].map((f) => s[f]);
    for (let j = 0; j < 8; j++) if (CC[j].split('').every((c) => cols.includes(c))) { cp[i] = j; co[i] = cols.indexOf(CC[j][0]); break; }
  }
  for (let i = 0; i < 12; i++) {
    const cols = EF[i].map((f) => s[f]);
    for (let j = 0; j < 12; j++) if (EC[j].split('').every((c) => cols.includes(c))) { ep[i] = j; eo[i] = cols.indexOf(EC[j][0]); break; }
  }
  return { cp, co, ep, eo };
}

// Per-move (18) cubie transforms.
const CP18 = [], CO18 = [], EP18 = [], EO18 = [];
for (let f = 0; f < 6; f++) {
  for (let p = 0; p < 3; p++) {
    const [bcp, bco, bep, beo] = BM[f];
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    const ccp = p > 0 ? CP18[f * 3 + p - 1] : [0,1,2,3,4,5,6,7];
    const cco = p > 0 ? CO18[f * 3 + p - 1] : new Array(8).fill(0);
    const cep = p > 0 ? EP18[f * 3 + p - 1] : [0,1,2,3,4,5,6,7,8,9,10,11];
    const ceo = p > 0 ? EO18[f * 3 + p - 1] : new Array(12).fill(0);
    for (let i = 0; i < 8; i++) { ncp[i] = ccp[bcp[i]]; nco[i] = (cco[bcp[i]] + bco[i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = cep[bep[i]]; neo[i] = (ceo[bep[i]] + beo[i]) % 2; }
    CP18.push(ncp); CO18.push(nco); EP18.push(nep); EO18.push(neo);
  }
}

const Cnk = [];
for (let n = 0; n < 13; n++) { Cnk.push(new Array(13).fill(0)); Cnk[n][0] = 1; for (let k = 1; k <= n; k++) Cnk[n][k] = Cnk[n - 1][k - 1] + Cnk[n - 1][k]; }
const twistOf = (co) => { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; };
const flipOf = (eo) => { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + eo[i]; return t; };
function sliceOf(ep) { let s = 0, k = 0; for (let i = 0; i < 12; i++) if (ep[i] >= 8) { s += Cnk[i][k + 1]; k++; } return s; }
function permOf(p) { let r = 0; for (let i = 0; i < p.length; i++) { let c = 0; for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) c++; r = r * (p.length - i) + c; } return r; }
function permFrom(r, n) {
  const p = new Array(n), used = new Array(n).fill(false);
  const fact = [1]; for (let i = 1; i <= n; i++) fact[i] = fact[i - 1] * i;
  for (let i = 0; i < n; i++) { let c = (r / fact[n - 1 - i]) | 0; r %= fact[n - 1 - i]; let j = -1; while (c >= 0) { j++; if (!used[j]) c--; } p[i] = j; used[j] = true; }
  return p;
}

const twistMove = new Int32Array(2187 * 18), flipMove = new Int32Array(2048 * 18), sliceMove = new Int32Array(495 * 18);
const cpMove = new Int32Array(40320 * 18), udepMove = new Int32Array(40320 * 18), spMove = new Int32Array(24 * 18);
for (let t = 0; t < 2187; t++) {
  const co = new Array(8); let x = t, sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = x % 3; sum += co[i]; x = (x / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  for (let m = 0; m < 18; m++) { const nco = new Array(8); for (let i = 0; i < 8; i++) nco[i] = (co[CP18[m][i]] + CO18[m][i]) % 3; twistMove[t * 18 + m] = twistOf(nco); }
}
for (let t = 0; t < 2048; t++) {
  const eo = new Array(12); let x = t, sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = x % 2; sum += eo[i]; x >>= 1; }
  eo[11] = sum % 2;
  for (let m = 0; m < 18; m++) { const neo = new Array(12); for (let i = 0; i < 12; i++) neo[i] = (eo[EP18[m][i]] + EO18[m][i]) % 2; flipMove[t * 18 + m] = flipOf(neo); }
}
for (let s = 0; s < 495; s++) {
  const pos = []; let r = s;
  for (let k = 4; k >= 1; k--) { let n = k - 1; while (Cnk[n + 1][k] <= r) n++; pos.unshift(n); r -= Cnk[n][k]; }
  const ep = new Array(12); let e = 0, u = 0;
  for (let i = 0; i < 12; i++) ep[i] = pos.includes(i) ? 8 + (e++) : (u++);
  for (let m = 0; m < 18; m++) { const nep = new Array(12); for (let i = 0; i < 12; i++) nep[i] = ep[EP18[m][i]]; sliceMove[s * 18 + m] = sliceOf(nep); }
}
for (let p = 0; p < 40320; p++) {
  const cp = permFrom(p, 8);
  for (let m = 0; m < 18; m++) { const ncp = new Array(8); for (let i = 0; i < 8; i++) ncp[i] = cp[CP18[m][i]]; cpMove[p * 18 + m] = permOf(ncp); }
  const ep = [...permFrom(p, 8), 8, 9, 10, 11];
  for (let m = 0; m < 18; m++) { const nep = new Array(12); for (let i = 0; i < 12; i++) nep[i] = ep[EP18[m][i]]; udepMove[p * 18 + m] = permOf(nep.slice(0, 8)); }
}
for (let p = 0; p < 24; p++) {
  const ep = [0,1,2,3,4,5,6,7, ...permFrom(p, 4).map((v) => v + 8)];
  for (let m = 0; m < 18; m++) { const nep = new Array(12); for (let i = 0; i < 12; i++) nep[i] = ep[EP18[m][i]]; spMove[p * 18 + m] = permOf(nep.slice(8).map((v) => v - 8)); }
}

function bfs(size, goal, moves, next) {
  const d = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  d[goal] = 0; q[qt++] = goal;
  while (qh < qt) {
    const cur = q[qh++], nd = d[cur] + 1;
    for (const m of moves) { const nx = next(cur, m); if (d[nx] < 0) { d[nx] = nd; q[qt++] = nx; } }
  }
  return d;
}
const ALL18 = [...Array(18).keys()];
const P2M = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const prTwist = bfs(2187 * 495, 494, ALL18, (cur, m) => twistMove[((cur / 495) | 0) * 18 + m] * 495 + sliceMove[(cur % 495) * 18 + m]);
const prFlip = bfs(2048 * 495, 494, ALL18, (cur, m) => flipMove[((cur / 495) | 0) * 18 + m] * 495 + sliceMove[(cur % 495) * 18 + m]);
const prTF = bfs(2187 * 2048, 0, ALL18, (cur, m) => twistMove[((cur / 2048) | 0) * 18 + m] * 2048 + flipMove[(cur % 2048) * 18 + m]);
const prCP = bfs(40320 * 24, 0, P2M, (cur, m) => cpMove[((cur / 24) | 0) * 18 + m] * 24 + spMove[(cur % 24) * 18 + m]);
const prEP = bfs(40320 * 24, 0, P2M, (cur, m) => udepMove[((cur / 24) | 0) * 18 + m] * 24 + spMove[(cur % 24) * 18 + m]);
const cpDist = bfs(40320, 0, ALL18, (cur, m) => cpMove[cur * 18 + m]);

const BUDGET = 8000000;
function solve(cube) {
  let best = 99, bestSol = null, nodes = 0;
  const t0 = twistOf(cube.co), f0 = flipOf(cube.eo), s0 = sliceOf(cube.ep), cp0 = permOf(cube.cp);
  const path1 = [], path2 = [];
  const p2cache = new Map();
  const h1of = (tw, fl, sl) => Math.max(prTwist[tw * 495 + sl], prFlip[fl * 495 + sl], prTF[tw * 2048 + fl]);
  function phase2dfs(cp, udep, sp, depth, maxDepth, prevFace) {
    if (++nodes > BUDGET) return -2;
    const h = Math.max(prCP[cp * 24 + sp], prEP[udep * 24 + sp]);
    if (depth + h > maxDepth) return depth + h;
    if (h === 0) {
      const sol = merge([...path1, ...path2]);
      if (sol.length < best) { best = sol.length; bestSol = sol; }
      return -1;
    }
    let next = 99;
    for (const m of P2M) {
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
      path2.push(m);
      const r = phase2dfs(cpMove[cp * 18 + m], udepMove[udep * 18 + m], spMove[sp * 18 + m], depth + 1, maxDepth, face);
      path2.pop();
      if (r === -1) return -1;
      if (r === -2) return -2;
      if (r < next) next = r;
    }
    return next;
  }
  function phase2(cp, udep, sp, depth) {
    const key = (cp * 40320 + udep) * 24 + sp;
    let lim = Math.max(prCP[cp * 24 + sp], prEP[udep * 24 + sp], p2cache.get(key) ?? 0);
    while (depth + lim <= best && nodes <= BUDGET) {
      const r = phase2dfs(cp, udep, sp, 0, lim, -1);
      if (r === -1) return;
      if (r === -2) return;
      p2cache.set(key, r);
      lim = r;
    }
  }
  const candMs = Array.from({ length: 14 }, () => new Int8Array(18));
  const candSs = Array.from({ length: 14 }, () => new Int8Array(18));
  function phase1(tw, fl, sl, cp, depth, maxDepth, prevFace) {
    if (++nodes > BUDGET) return;
    const h = h1of(tw, fl, sl);
    if (depth + h > maxDepth) return;
    if (depth + cpDist[cp] >= best) return;
    if (h === 0) {
      let ep = cube.ep;
      for (const m of path1) { const nep = new Array(12), epm = EP18[m]; for (let i = 0; i < 12; i++) nep[i] = ep[epm[i]]; ep = nep; }
      const udep = permOf(ep.slice(0, 8)), sp = permOf(ep.slice(8).map((v) => v - 8));
      const h2 = Math.max(prCP[cp * 24 + sp], prEP[udep * 24 + sp]);
      if (depth + h2 <= best) phase2(cp, udep, sp, depth);
      return;
    }
    const candM = candMs[depth], candS = candSs[depth];
    let nc = 0;
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
      const s = h1of(twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m]) * 2 + cpDist[cpMove[cp * 18 + m]];
      let j = nc++;
      while (j > 0 && candS[j - 1] > s) { candM[j] = candM[j - 1]; candS[j] = candS[j - 1]; j--; }
      candM[j] = m; candS[j] = s;
    }
    for (let i = 0; i < nc; i++) {
      const m = candM[i];
      path1.push(m);
      phase1(twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], cpMove[cp * 18 + m], depth + 1, maxDepth, (m / 3) | 0);
      path1.pop();
      if (nodes > BUDGET) return;
    }
  }
  for (let d = h1of(t0, f0, s0); d <= 13 && d < best && nodes <= BUDGET; d++) phase1(t0, f0, s0, cp0, 0, d, -1);
  return bestSol;
}
function merge(moves) {
  const out = [];
  for (const m of moves) {
    const face = (m / 3) | 0, pow = (m % 3) + 1;
    if (out.length && ((out[out.length - 1] / 3) | 0) === face) {
      const p = ((out[out.length - 1] % 3) + 1 + pow) % 4;
      out.pop();
      if (p) out.push(face * 3 + p - 1);
    } else out.push(m);
  }
  return out;
}
function invertCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
const invMove = (m) => ((m / 3) | 0) * 3 + (2 - (m % 3));
const toStr = (moves) => moves.map((m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ');

// Whole-cube rotations (axis conjugation): solve the cube rotated so a
// different axis plays the UD role, then map the moves back.
const FN = [[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]];
const FRD = [[0,0,1],[0,-1,0],[0,-1,0],[0,0,-1],[0,-1,0],[0,-1,0]];
const FCD = [[1,0,0],[0,0,-1],[1,0,0],[1,0,0],[0,0,1],[-1,0,0]];
const FL = [];
for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
  FL.push({ n: FN[f], p: [0, 1, 2].map((k) => FN[f][k] + FCD[f][k] * (c - 1) + FRD[f][k] * (r - 1)) });
}
const ROT = [
  { f: (v) => v, inv: (v) => v },
  { f: ([x, y, z]) => [x, -z, y], inv: ([x, y, z]) => [x, z, -y] },
  { f: ([x, y, z]) => [-y, x, z], inv: ([x, y, z]) => [y, -x, z] },
];
function rotateFacelets(s, rot) {
  const out = new Array(54);
  const idx = new Map(FL.map((fl, i) => [fl.n.join(',') + '|' + fl.p.join(','), i]));
  for (let i = 0; i < 54; i++) {
    const j = idx.get(rot.f(FL[i].n).join(',') + '|' + rot.f(FL[i].p).join(','));
    out[j] = s[i];
  }
  return out.join('');
}
function mapBack(moves, rot) {
  return moves.map((m) => {
    const n = rot.inv(FN[(m / 3) | 0]);
    const f = FN.findIndex((v) => v[0] === n[0] && v[1] === n[1] && v[2] === n[2]);
    return f * 3 + (m % 3);
  });
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  let sol = null;
  for (const rot of ROT.slice(0, 1)) {
    const cube = parse(rotateFacelets(facelets, rot));
    const s1 = solve(cube);
    if (s1) { const b = mapBack(s1, rot); if (!sol || b.length < sol.length) sol = b; }
    const s2 = solve(invertCube(cube));
    if (s2) { const b = mapBack(s2.slice().reverse().map(invMove), rot); if (!sol || b.length < sol.length) sol = b; }
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), toStr(sol ?? []) + '\n');
}
