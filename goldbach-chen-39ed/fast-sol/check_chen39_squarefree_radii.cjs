const assert = require("node:assert/strict");

const firstTarget = 6_000_004;
const lastTarget = 8_039_998;
const lowerRight = 3_350_001;
const upperRight = 3_499_992;
const searchLimit = 250_000;
const targetStep = 6;
const targetCount = 1 + (lastTarget - firstTarget) / targetStep;
const limit = lastTarget - (lowerRight - searchLimit) + 2;
assert.equal(targetCount, 340_000);
assert.ok(upperRight + searchLimit + 8 <= limit);

const least = new Uint32Array(limit + 1);
const primes = [];
for (let n = 2; n <= limit; n++) {
  if (least[n] === 0) {
    least[n] = n;
    primes.push(n);
  }
  for (const r of primes) {
    if (r > least[n] || n * r > limit) break;
    least[n * r] = r;
  }
}

function factor(n) {
  const factors = [];
  while (n > 1) {
    factors.push(least[n]);
    n /= least[n];
  }
  return factors;
}

function rightRow(q, radius) {
  if (q % 6 !== 5 || least[q] !== q || least[q + 6] !== q + 6) return null;
  const qSecond = factor(q + 2);
  const tSecond = factor(q + 8);
  if (qSecond.length > 2 || tSecond.length > 2) return null;
  const factors = [q, q + 6, ...qSecond, ...tSecond];
  if (new Set(factors).size !== factors.length) return null;
  return { q, radius, factors };
}

function fits(p, rightFactors) {
  if (least[p] !== p) return false;
  const a = least[p + 2];
  const b = (p + 2) / a;
  if (a === b || (b !== 1 && least[b] !== b)) return false;
  for (const r of rightFactors) {
    if (r === p || r === a || r === b) return false;
  }
  return true;
}

const counts = new Uint16Array(targetCount);
const catalog = [];
let q = lowerRight + (5 - lowerRight % 6 + 6) % 6;
for (; q <= upperRight; q += 6) {
  const row = rightRow(q, 0);
  if (row === null) continue;
  catalog.push(row);
  for (let j = 0, p = firstTarget - q; j < targetCount; j++, p += targetStep) {
    if (fits(p, row.factors)) counts[j]++;
  }
}

const baseRightCount = catalog.length;
const deficits = [0, 0, 0, 0];
let active = [];
for (let j = 0; j < targetCount; j++) {
  if (counts[j] >= 3) continue;
  active.push(j);
  for (let k = counts[j] + 1; k <= 3; k++) deficits[k]++;
}
const baseDeficits = deficits.slice(1);
const boundaries = [];

for (let d = 1; d <= searchLimit && active.length > 0; d++) {
  const before = deficits.slice();
  const filled = [[], [], [], []];
  let changed = false;
  for (const endpoint of [lowerRight - d, upperRight + d]) {
    const row = rightRow(endpoint, d);
    if (row === null) continue;
    catalog.push(row);
    changed = true;
    for (const j of active) {
      if (counts[j] >= 3) continue;
      const n = firstTarget + targetStep * j;
      if (!fits(n - endpoint, row.factors)) continue;
      const k = ++counts[j];
      deficits[k]--;
      filled[k].push({ n, q: endpoint });
    }
  }
  if (!changed) continue;
  for (let k = 1; k <= 3; k++) {
    if (before[k] > 0 && deficits[k] === 0) {
      boundaries.push({ k, d, previousDeficit: before[k], filled: filled[k] });
    }
  }
  active = active.filter((j) => counts[j] < 3);
}

function describe(n, q) {
  const p = n - q;
  const values = [p, p + 2, q, q + 2, q + 6, q + 8];
  const factors = values.map(factor);
  const full = factors.flat();
  return { q, values, factors, squarefree: full.length === new Set(full).size };
}

function rejectedBeforeBoundary(n, d) {
  const lo = lowerRight - d + 1;
  const hi = upperRight + d - 1;
  let ordinary = 0;
  let repeatedFive = 0;
  let firstRepeatedFive = null;
  const otherExcluded = [];
  for (let q = lo + (5 - lo % 6 + 6) % 6; q <= hi; q += 6) {
    const p = n - q;
    if (least[p] !== p || least[q] !== q || least[q + 6] !== q + 6) continue;
    const parts = [p + 2, q + 2, q + 8].map(factor);
    if (parts.some((factors) => factors.length > 2)) continue;
    ordinary++;
    const factors = [p, q, q + 6, ...parts.flat()];
    if (factors.filter((r) => r === 5).length > 1) {
      repeatedFive++;
      if (firstRepeatedFive === null) firstRepeatedFive = describe(n, q);
    } else if (factors.length !== new Set(factors).size) {
      otherExcluded.push(describe(n, q));
    }
  }
  return { ordinary, repeatedFive, firstRepeatedFive, otherExcluded };
}

for (const boundary of boundaries) {
  boundary.witnesses = boundary.filled.map(({ n, q }) => {
    const earlier = catalog.filter((row) => row.radius < boundary.d && fits(n - row.q, row.factors));
    assert.equal(earlier.length, boundary.k - 1);
    return {
      n,
      earlier: earlier.map((row) => describe(n, row.q)),
      newRight: describe(n, q),
      endpoints: [lowerRight - boundary.d, upperRight + boundary.d].map((x) => describe(n, x)),
      beforeWithoutSquarefree: rejectedBeforeBoundary(n, boundary.d),
    };
  });
}
assert.deepEqual(baseDeficits, [335, 2028, 6459]);
assert.deepEqual(boundaries.map(({ k, d, filled }) => [k, d, filled.map(({ q }) => q)]), [
  [1, 138515, [3638507]],
  [2, 184685, [3684677]],
  [3, 209165, [3709157]],
]);
assert.deepEqual(boundaries.map(({ filled }) => filled.map(({ n }) => n)), [
  [7222336], [7222336], [7715116],
]);
let smallHardAnchors = 0;
for (let q = 17; q <= 2_000_000; q += 30) {
  if (rightRow(q, 0) !== null) smallHardAnchors++;
}
assert.equal(smallHardAnchors, 719);
console.log(JSON.stringify({
  targetCount, firstTarget, lastTarget, lowerRight, upperRight, baseRightCount,
  baseDeficits, smallHardAnchors, boundaries,
}, null, 2));
