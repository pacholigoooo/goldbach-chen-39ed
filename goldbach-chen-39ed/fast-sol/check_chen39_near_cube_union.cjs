const assert = require("node:assert/strict");

const X = 4_000_000;
const lastScale = 4_020_000;
const leftLowCutoff = 97;
const rightStart = Math.floor(5 * X / 6) + 1;
const rightEnd = Math.floor(7 * X / 8) - 8;
const limit = 2 * lastScale - rightStart + 2;
const widths = [3000, 120, 60, 30];

const least = new Uint32Array(limit + 1);
const rank = new Uint8Array(limit + 1);
const primes = [];
for (let n = 2; n <= limit; n++) {
  if (least[n] === 0) {
    least[n] = n;
    primes.push(n);
  }
  rank[n] = rank[n / least[n]] + 1;
  for (const r of primes) {
    if (r > least[n] || n * r > limit) break;
    least[n * r] = r;
  }
}

const leftClean = new Uint8Array(limit + 1).fill(1);
for (const r of primes) {
  if (r > leftLowCutoff) break;
  if (r <= 7) continue;
  for (let p = r - 2; p <= limit; p += r) leftClean[p] = 0;
  for (let p = 0; p <= limit; p += r) leftClean[p] = 0;
}

const rightBank = [];
for (let q = rightStart; q <= rightEnd; q++) {
  if (q % 6 !== 5 || rank[q] !== 1 || rank[q + 2] > 2 || rank[q + 8] > 2) continue;
  const t = q + 6;
  if (rank[t] === 1) {
    rightBank.push({ q, band: 0 });
  } else if (rank[t] === 3) {
    const first = least[t];
    const middle = least[t / first];
    const last = t / (first * middle);
    if (first === middle || middle === last) continue;
    const band = widths.findIndex((denominator) => (
      BigInt(first) ** BigInt(denominator) > BigInt(t) ** BigInt(denominator / 3 - 1)
    ));
    if (band !== -1) rightBank.push({ q, band: band + 1 });
  }
}

function measure(counts) {
  let positive = 0;
  let min = Infinity;
  let sum = 0;
  for (const value of counts) {
    if (value > 0) positive++;
    min = Math.min(min, value);
    sum += value;
  }
  return { positive, min, sum };
}

function auditRow(residue, lastTarget = 2 * X, firstRight = rightStart) {
  const firstTarget = X + Math.floor(X / 2) + 1;
  const first = firstTarget + (residue - firstTarget % 30 + 30) % 30;
  const targetCount = Math.floor((lastTarget - first) / 30) + 1;
  const trueByLane = Array.from({ length: 5 }, () => new Uint16Array(targetCount));
  const lowPrime = new Uint16Array(targetCount);
  const truePrime = new Uint16Array(targetCount);
  const trueLowPrime = new Uint16Array(targetCount);
  const lowFalse = Array.from({ length: widths.length }, () => new Uint16Array(targetCount));
  const trueFalse = Array.from({ length: widths.length }, () => new Uint16Array(targetCount));
  const rightCounts = [0, 0, 0, 0, 0];
  for (const { q, band } of rightBank) {
    if (q < firstRight) continue;
    if ((residue - q % 30) % 5 === 0) continue;
    rightCounts[band]++;
    for (let index = 0, p = first - q; index < targetCount; index++, p += 30) {
      if ((p + 2) % 25 === 0) continue;
      const trueLeft = rank[p] === 1 && rank[p + 2] <= 2;
      if (band === 0) {
        if (leftClean[p]) lowPrime[index]++;
        if (trueLeft) {
          truePrime[index]++;
          trueByLane[q % 5][index]++;
          if (leftClean[p]) trueLowPrime[index]++;
        }
      } else {
        if (leftClean[p]) lowFalse[band - 1][index]++;
        if (trueLeft) trueFalse[band - 1][index]++;
      }
    }
  }
  return {
    targetCount,
    rightCounts,
    lowPrime: measure(lowPrime),
    truePrime: measure(truePrime),
    trueLowPrime: measure(trueLowPrime),
    lowFalse: lowFalse.map(measure),
    trueFalse: trueFalse.map(measure),
    trueByLane: trueByLane.map(measure),
  };
}

const rows = { 4: auditRow(4), 16: auditRow(16) };
assert.deepEqual(rows[4].rightCounts, [216, 0, 0, 1, 3]);
assert.deepEqual(rows[16].rightCounts, [77, 0, 0, 0, 2]);
assert.deepEqual(rows[4].lowPrime, { positive: 66_667, min: 22, sum: 3_372_123 });
assert.deepEqual(rows[16].lowPrime, { positive: 66_667, min: 4, sum: 1_251_330 });
assert.deepEqual(rows[4].truePrime, { positive: 66_667, min: 2, sum: 1_331_927 });
assert.deepEqual(rows[16].truePrime, { positive: 66_628, min: 0, sum: 576_647 });
const commonRightStart = Math.floor(5 * lastScale / 6) + 1;
const commonRows = {
  4: auditRow(4, 2 * lastScale, commonRightStart),
  16: auditRow(16, 2 * lastScale, commonRightStart),
};
assert.deepEqual(commonRows[4].lowPrime, { positive: 68_000, min: 18, sum: 3_103_450 });
assert.deepEqual(commonRows[16].lowPrime, { positive: 68_000, min: 3, sum: 1_137_360 });
assert.deepEqual(commonRows[4].truePrime, { positive: 68_000, min: 2, sum: 1_222_208 });
assert.deepEqual(commonRows[16].truePrime, { positive: 67_914, min: 0, sum: 513_542 });
console.log(JSON.stringify({
  X, lastScale, leftLowCutoff, rightStart, rightEnd, commonRightStart, widths, rows, commonRows,
}, null, 2));
