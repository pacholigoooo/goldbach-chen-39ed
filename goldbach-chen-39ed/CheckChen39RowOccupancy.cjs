// Read the 385 certificate rows emitted by CheckChen39RowOccupancy.py --rows.
const fs = require("node:fs");
const assert = require("node:assert/strict");

const rows = JSON.parse(fs.readFileSync(0, "utf8").replace(/^\uFEFF/, ""));
const limit = 500_008;
const spf = new Uint32Array(limit + 1);
const directPrimes = [];
for (let p = 2; p <= limit; p++) {
  if (spf[p]) continue;
  spf[p] = p;
  if (p > 11 && p <= 5003) directPrimes.push(p);
  for (let n = p * p; n <= limit; n += p) {
    if (!spf[n]) spf[n] = p;
  }
}

const unit = 1n << 192n;
const powers = Array.from({ length: 33 }, (_, i) => 3n ** BigInt(i));
const ceilDiv = (n, d) => (n + d - 1n) / d;
const isPrime = (n) => n >= 2 && n <= limit && spf[n] === n;
const isP2 = (n) => isPrime(n) || isPrime(n / spf[n]);

function gcd(a, b) {
  a = Math.abs(a);
  while (b) [a, b] = [b, a % b];
  return a;
}

function charge(endpoints, p) {
  const counts = new Map();
  for (const q of endpoints) {
    for (const b of [q % p, (q - 2) % p]) counts.set(b, 1 + (counts.get(b) || 0));
  }
  let value = 0n;
  for (const count of counts.values()) value += powers[count] - 1n;
  return value;
}

function largeCollisions(endpoints) {
  const exceptional = new Set();
  for (let i = 0; i < endpoints.length; i++) {
    for (let j = 0; j < i; j++) {
      const h = Math.abs(endpoints[i] - endpoints[j]);
      for (let m of [h - 2, h, h + 2]) {
        while (m > 1) {
          const p = spf[m];
          if (p > 5003) exceptional.add(p);
          m /= p;
        }
      }
    }
  }
  return exceptional;
}

let worst = 0n;
let worstRow;
const union = new Set();
assert.equal(Object.keys(rows).length, 385);
for (let a = 4; a < 2310; a += 6) {
  const endpoints = rows[a];
  assert.equal(endpoints.length, 32);
  assert.equal(new Set(endpoints).size, 32);
  for (const q of endpoints) {
    assert(q % 6 === 5 && q <= 500000);
    assert(isPrime(q) && isPrime(q + 6) && isP2(q + 2) && isP2(q + 8));
    assert.equal(gcd((a - q) * (a - q + 2), 2310), 1);
    union.add(q);
  }
  let value = ceilDiv(unit, powers[32]);
  for (const p of directPrimes) {
    const square = BigInt(p * p);
    value = ceilDiv(value * (square + charge(endpoints, p)), square);
  }
  // Bound the entire tail in the exponential before applying exp(x) <= 1/(1-x).
  let tail = ceilDiv(128n * unit, 5003n);
  for (const p of largeCollisions(endpoints)) {
    tail += ceilDiv((charge(endpoints, p) - 128n) * unit, BigInt(p * p));
  }
  assert(tail < unit);
  value = ceilDiv(value * unit, unit - tail);
  if (value > worst) {
    worst = value;
    worstRow = a;
  }
}
assert.equal(worstRow, 2116);
assert.equal(union.size, 717);
assert.equal(Math.max(...union), 499397);
assert(worst * 6000000000n < unit);
console.log("Independent supremum bound:", worst.toString(), "/", unit.toString());

const auditPrimes = [13, 17, 19];
const modulus = auditPrimes.reduce((a, b) => a * b, 1);
const frequencies = auditPrimes.map((p) => {
  const counts = Array(p).fill(0);
  for (const q of rows[worstRow]) {
    counts[q % p]++;
    counts[(q - 2) % p]++;
  }
  return counts;
});
let crtMoment = 0n;
for (let r = 0; r < modulus; r++) {
  const exponent = auditPrimes.reduce((total, p, i) => total + frequencies[i][r % p], 0);
  crtMoment += 3n ** BigInt(exponent);
}
const factored = frequencies.reduce((product, counts) =>
  product * counts.reduce((n, count) => n + powers[count], 0n), 1n);
assert.equal(crtMoment, factored);
assert.equal(crtMoment, 22300614231n);
console.log("Explicit CRT moment over", modulus, "residues:", crtMoment.toString());

function bitCount(x) {
  x >>>= 0;
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function heavyGroups(endpoints, spf) {
  const primes = new Set();
  for (let i = 0; i < endpoints.length; i++) {
    for (let j = 0; j < i; j++) {
      const diff = Math.abs(endpoints[i] - endpoints[j]);
      for (let n of [diff - 2, diff, diff + 2]) {
        while (n > 1) {
          const p = spf[n];
          if (p > 11) primes.add(p);
          n /= p;
        }
      }
    }
  }
  const groups = [];
  for (const p of primes) {
    const residues = new Map();
    for (let i = 0; i < endpoints.length; i++) {
      for (const residue of [endpoints[i] % p, (endpoints[i] - 2) % p]) {
        residues.set(residue, (residues.get(residue) || 0) | (1 << i));
      }
    }
    const masks = Array.from(new Set(residues.values())).filter((x) => bitCount(x) > 2);
    if (masks.length) groups.push({p, masks, cap: Math.max(...masks.map(bitCount))});
  }
  return groups.sort((a, b) => b.cap - a.cap || a.p - b.p);
}

function mayLoseAtLeast(groups, primeBudget, target) {
  // Allow two freely chosen losses for each unused prime. The remaining
  // branches enumerate residue masks adding at least three uncovered endpoints.
  const prefix = [0];
  for (const group of groups) prefix.push(prefix.at(-1) + group.cap);
  for (let j = 0; j < primeBudget; j++) prefix.push(prefix.at(-1) + 2);
  function visit(start, left, mask, count) {
    if (count + 2 * left >= target) return true;
    for (let i = start; i < groups.length && left > 0; i++) {
      if (count + prefix[i + left] - prefix[i] < target) break;
      for (const picked of groups[i].masks) {
        const add = bitCount(picked & ~mask);
        if (add > 2 && visit(i + 1, left - 1, mask | picked, count + add)) return true;
      }
    }
    return false;
  }
  return visit(0, primeBudget, 0, 0);
}

const exactMinima = [32, 25, 19, 14, 10, 7, 4, 1, 0];
for (const endpoints of Object.values(rows)) {
  const groups = heavyGroups(endpoints, spf);
  for (let k = 0; k < exactMinima.length - 1; k++) {
    assert(!mayLoseAtLeast(groups, k, 33 - exactMinima[k]));
  }
}

// Each line attains the matching bound by one simultaneous choice of residues.
// Distinct primes realize these rows by the Chinese remainder theorem.
const extremizers = [
  [16, [[13,2]]],
  [796, [[13,2], [29,3]]],
  [1924, [[83,5], [13,2], [19,7]]],
  [976, [[13,9], [17,8], [19,7], [23,16]]],
  [226, [[13,9], [17,12], [19,2], [23,5], [31,10]]],
  [82, [[13,8], [17,14], [31,7], [101,53], [19,10], [29,11]]],
  [166, [[13,12], [83,22], [17,0], [19,18], [79,27], [23,12], [47,40]]],
  [16, [[13,2], [17,2], [19,16], [23,6], [29,26], [257,91], [443,47], [41,20]]],
];
for (const [index, [base, conditions]] of extremizers.entries()) {
  assert.equal(new Set(conditions.map(([p]) => p)).size, index + 1);
  assert(conditions.every(([p, b]) => p > 11 && isPrime(p) && b >= 0 && b < p));
  const survivors = rows[base].filter((q) =>
    conditions.every(([p, b]) => q % p !== b && (q - 2) % p !== b));
  assert.equal(survivors.length, exactMinima[index + 1]);
}
console.log("Exact minimum compatible endpoints for 0 through 8 extra primes:", exactMinima.join(", "));

const pairCenter = 17;
let untagged = 0;
let atMostOne = 0;
for (let r = 0; r < modulus; r++) {
  if (auditPrimes.some((p) => (r - pairCenter) % p === 0)) continue;
  const tags = auditPrimes.filter((p) => (r - pairCenter + 2) % p === 0).length;
  if (tags === 0) untagged++;
  if (tags <= 1) atMostOne++;
}
const rootFree = auditPrimes.reduce((total, p) => total * (p - 2), 1);
const oneTag = auditPrimes.reduce((total, p) => total + rootFree / (p - 2), 0);
assert.equal(untagged, rootFree);
assert.equal(atMostOne, rootFree + oneTag);
assert.deepEqual([untagged, atMostOne], [2805, 3412]);
console.log("Primorial rows with zero / at most one companion tag:", untagged, atMostOne);
