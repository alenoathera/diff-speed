// A faster drop-in for makefun-diff 1.0.0: the same patch, computed on interned
// line ids with Myers's greedy search (trace + backtrack) under the same rule:
// the common prefix is kept, then the common suffix of what is left; between
// them, on each diagonal the path reaching furthest into the old text wins,
// a deletion wins ties, no move passes either text's end, no edge diagonal is
// pruned, and every run of equal lines is followed as far as it goes.
//
// Lines are interned once per case (one Map for both texts), so the search
// compares small integers instead of strings. The trace is one flat Int32Array
// holding every depth's V row; a single backtrack pass recovers the script.

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

const KEEP = '=';
const DELETE = '-';
const INSERT = '+';

// Run kinds in the recovered script.
const K_KEEP = 0;
const K_DELETE = 1;
const K_INSERT = 2;

/** Cut a text into its lines (after every '\n'; a last line without one is a
 *  line too; the empty text has none) and append each line's interned id. */
function tokenizeIds(text, map, lines, out) {
  const len = text.length;
  let start = 0;
  while (start < len) {
    const nl = text.indexOf('\n', start);
    let line;
    if (nl === -1) {
      line = text.slice(start);
      start = len;
    } else {
      line = text.slice(start, nl + 1);
      start = nl + 1;
    }
    let id = map.get(line);
    if (id === undefined) {
      id = lines.length;
      map.set(line, id);
      lines.push(line);
    }
    out.push(id);
  }
}

/**
 * The runs of the edit script of a into b: [{ kind, count }], in order.
 * a and b are the trimmed id arrays (no common prefix/suffix left).
 */
function computeRuns(a, b) {
  const n = a.length;
  const m = b.length;
  if (n === 0 && m === 0) return [];

  // Trace: V_d[k] at flat index d*d + k + d, -1 where no path reaches.
  // Rows are written in increasing d and only row d-1 is ever read back, so
  // unwritten slots are never read; no fill is needed.
  let cap = 1 << 20;
  let V = new Int32Array(cap);
  const ensure = (d) => {
    const need = (d + 1) * (d + 1);
    if (need <= cap) return;
    let nc = cap;
    while (nc < need) nc *= 2;
    const nv = new Int32Array(nc);
    nv.set(V);
    V = nv;
    cap = nc;
  };

  // d = 0: the snake from the first lines.
  let x = 0;
  while (x < n && x < m && a[x] === b[x]) x++;
  V[0] = x;
  let D = -1;
  let kFinal = 0;
  if (x === n && x === m) {
    D = 0;
  } else {
    outer: for (let d = 1; d <= n + m; d++) {
      ensure(d);
      const prev = d - 1;
      const rowPrev = prev * prev + prev;
      const rowCur = d * d + d;
      for (let k = -d; k <= d; k += 2) {
        const xDelSrc = k - 1 >= -prev && k - 1 <= prev ? V[rowPrev + k - 1] : -1;
        const xInsSrc = k + 1 >= -prev && k + 1 <= prev ? V[rowPrev + k + 1] : -1;
        const delValid = xDelSrc >= 0 && xDelSrc < n;
        const insValid = xInsSrc >= 0 && xInsSrc - k - 1 < m;
        let xx;
        if (delValid && insValid) {
          // Further into the old text wins; the deletion wins ties.
          xx = xDelSrc + 1 >= xInsSrc ? xDelSrc + 1 : xInsSrc;
        } else if (delValid) {
          xx = xDelSrc + 1;
        } else if (insValid) {
          xx = xInsSrc;
        } else {
          V[rowCur + k] = -1;
          continue;
        }
        let yy = xx - k;
        while (xx < n && yy < m && a[xx] === b[yy]) {
          xx++;
          yy++;
        }
        V[rowCur + k] = xx;
        if (xx === n && yy === m) {
          D = d;
          kFinal = k;
          break outer;
        }
      }
    }
  }
  if (D < 0) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Backtrack: the same candidate rule, in reverse, recovers the forward path.
  // Segments are collected last-first, then reversed and merged.
  const rev = [];
  let cx = n;
  let cy = m;
  let k = kFinal;
  for (let d = D; d >= 1; d--) {
    const prev = d - 1;
    const rowPrev = prev * prev + prev;
    const xDelSrc = k - 1 >= -prev && k - 1 <= prev ? V[rowPrev + k - 1] : -1;
    const xInsSrc = k + 1 >= -prev && k + 1 <= prev ? V[rowPrev + k + 1] : -1;
    const delValid = xDelSrc >= 0 && xDelSrc < n;
    const insValid = xInsSrc >= 0 && xInsSrc - k - 1 < m;
    let del;
    if (delValid && insValid) del = xDelSrc + 1 >= xInsSrc;
    else del = delValid;
    let px;
    let pk;
    if (del) {
      px = xDelSrc + 1;
      pk = k - 1;
    } else {
      px = xInsSrc;
      pk = k + 1;
    }
    const keep = cx - px;
    if (keep > 0) rev.push([K_KEEP, keep]);
    rev.push([del ? K_DELETE : K_INSERT, 1]);
    cx = del ? xDelSrc : xInsSrc;
    cy = cx - pk;
    k = pk;
  }
  if (cx > 0) rev.push([K_KEEP, cx]);

  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const seg = rev[i];
    const last = runs.length !== 0 ? runs[runs.length - 1] : undefined;
    if (last !== undefined && last.kind === seg[0]) last.count += seg[1];
    else runs.push({ kind: seg[0], count: seg[1] });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input: its patch of { old, new }. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const map = new Map();
  const lines = [];
  const oldIds = [];
  const newIds = [];
  tokenizeIds(input.old, map, lines, oldIds);
  tokenizeIds(input.new, map, lines, newIds);
  const A = Int32Array.from(oldIds);
  const B = Int32Array.from(newIds);
  const N = A.length;
  const M = B.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < N && prefix < M && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < N - prefix && suffix < M - prefix && A[N - 1 - suffix] === B[M - 1 - suffix]) suffix++;
  const mid = computeRuns(A.subarray(prefix, N - suffix), B.subarray(prefix, M - suffix));

  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs.length !== 0 ? runs[runs.length - 1] : undefined;
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  };
  pushRun(K_KEEP, prefix);
  for (const r of mid) pushRun(r.kind, r.count);
  pushRun(K_KEEP, suffix);

  // The change runs: each a stretch of deletions and insertions between two kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === K_KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.length !== 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === K_DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length !== 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${N} new=${M} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, N - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, lines[A[at]]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, lines[A[c.o + i]]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, lines[B[c.p + i]]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, lines[A[at]]));
  }
  return out.join('');
}
