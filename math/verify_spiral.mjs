// OEIS A398149. Recompute the square spiral using its side lengths 1,1,2,2,... .
// Usage: node verify_spiral.mjs 100000000 [path-to-OEIS-b-file]
import { readFileSync } from 'node:fs';

const limit = Number(process.argv[2] ?? 100_000_000);
if (!Number.isSafeInteger(limit) || limit < 2 || limit > 1_000_000_000) {
  throw new Error('Choose an integer limit between 2 and 1,000,000,000.');
}
const publishedPrefix = process.argv[3]
  ? [...readFileSync(process.argv[3], 'utf8').matchAll(/^\s*(\d+)\s+(\d+)\s*$/gm)].map(m => [Number(m[1]), Number(m[2])])
  : [[1,1],[2,2],[3,2],[4,4],[5,1],[6,5],[7,3],[8,7],[9,1],[10,2]];
if (!publishedPrefix.length || publishedPrefix.some(([n], i) => n !== i + 1)) {
  throw new Error('The reference prefix must be nonempty and indexed consecutively starting at 1.');
}

const center = Math.ceil(Math.sqrt(limit)) + 2;
const rows = new Uint32Array(2 * center + 1);
const columns = new Uint32Array(2 * center + 1);
let occupied = new Uint8Array(65536);
const first = new Map([[1, 1], [2, 2]]);
const checkpoints = [];
const milestones = new Set([10_000_000, 20_000_000, 100_000_000, limit]);
let witness153 = null;
let maxTerm = 2;
let fingerprint = Math.imul(Math.imul(2166136261 ^ 1, 16777619) ^ 2, 16777619) >>> 0;

function growOccupied(needed) {
  let length = occupied.length;
  while (length <= needed) length *= 2;
  const next = new Uint8Array(length);
  next.set(occupied);
  occupied = next;
}

function missing() {
  let a = 1;
  while (first.has(a)) a++;
  return a;
}

// After terms 1 and 2, the only sums are 1, 2 and 3, each on exactly one line.
// Seeding here handles the exceptional initial board, whose sole row and column both sum to 1.
rows[center] = 3;
columns[center] = 1;
columns[center + 1] = 2;
occupied[1] = occupied[2] = occupied[3] = 1;
if (publishedPrefix[0][1] !== 1 || (publishedPrefix.length > 1 && publishedPrefix[1][1] !== 2)) {
  throw new Error('Invalid initial reference terms.');
}

let n = 1, x = 0, y = 0, legLength = 1, direction = 0;
const dx = [1,0,-1,0], dy = [0,1,0,-1];
if (limit === 2) checkpoints.push({n:2,leastMissing:3,distinctTerms:2,maxTerm:2,maxFirstIndex:2});
while (n < limit) {
  for (let side = 0; side < 2 && n < limit; side++) {
    for (let step = 0; step < legLength && n < limit; step++) {
      x += dx[direction];
      y += dy[direction];
      n++;
      if (n === 2) continue;
      const row = rows[center+y], column = columns[center+x];
      if (row === column || (row && !occupied[row]) || (column && !occupied[column])) {
        throw new Error(`Line-sum invariant broken at ${n}`);
      }
      // These two sums are being replaced. All other occupied values must be avoided.
      if (row) occupied[row] = 0;
      if (column) occupied[column] = 0;
      let term = 1;
      while (occupied[row+term] || occupied[column+term]) term++;
      const a = row+term, b = column+term;
      fingerprint = Math.imul(fingerprint ^ term, 16777619) >>> 0;
      if (Math.max(a,b) >= occupied.length) growOccupied(Math.max(a,b));
      rows[center+y] = a;
      columns[center+x] = b;
      occupied[a] = occupied[b] = 1;
      if (!first.has(term)) {
        first.set(term,n);
        if (term === 153) witness153 = { n, x, y, rowBefore:row, columnBefore:column, rowAfter:a, columnAfter:b };
        if (term > maxTerm) maxTerm = term;
      }
      if (n <= publishedPrefix.length && term !== publishedPrefix[n-1][1]) {
        throw new Error(`Reference disagrees at ${n}`);
      }
      if (n === 6_454_127 && term !== 248) throw new Error('Published anchor failed.');
      if (milestones.has(n)) {
        checkpoints.push({ n, leastMissing:missing(), distinctTerms:first.size, maxTerm, maxFirstIndex:first.get(maxTerm) });
      }
    }
    direction = (direction + 1) % 4;
  }
  legLength++;
}
const sortedFirst = [...first].sort(([a],[b]) => a-b);
console.log(JSON.stringify({ sequence:'A398149', limit, checkedReferenceTerms:Math.min(limit,publishedPrefix.length), wholePrefixFingerprint32:fingerprint.toString(16).padStart(8,'0'), witness153, checkpoints, firstOccurrences:sortedFirst }, null, 2));
