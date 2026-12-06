"use strict";

const assert = require("node:assert/strict");

const maxX = 100_000_000;
const samples = [100_000, 1_000_000, 10_000_000, maxX];

function oddBitmap(limit) {
  const bytes = new Uint8Array((limit >> 4) + 1);
  return {
    has(n) {
      return (bytes[n >> 4] & (1 << ((n >> 1) & 7))) !== 0;
    },
    add(n) {
      bytes[n >> 4] |= 1 << ((n >> 1) & 7);
    },
  };
}

function chenByProducts(limit) {
  const composite = oddBitmap(limit);
  for (let p = 3; p * p <= limit; p += 2) {
    if (composite.has(p)) continue;
    for (let n = p * p; n <= limit; n += 2 * p) composite.add(n);
  }
  const isOddPrime = n => n >= 3 && !composite.has(n);
  const semiprime = oddBitmap(limit);
  for (let p = 3; p * p <= limit; p += 2) {
    if (!isOddPrime(p)) continue;
    for (let v = p; p * v <= limit; v += 2) {
      if (isOddPrime(v)) semiprime.add(p * v);
    }
  }
  return q => isOddPrime(q) && (isOddPrime(q + 2) || semiprime.has(q + 2));
}

function trialPrimes(limit) {
  const primes = [];
  for (let n = 3; n <= limit; n += 2) {
    let prime = true;
    for (const p of primes) {
      if (p * p > n) break;
      if (n % p === 0) {
        prime = false;
        break;
      }
    }
    if (prime) primes.push(n);
  }
  return primes;
}

function chenByFactorMultiplicity(lo, hi, primes) {
  const length = Math.floor((hi + 2 - lo) / 2) + 1;
  const remaining = new Uint32Array(length);
  const omega = new Uint8Array(length);
  for (let i = 0; i < length; i++) remaining[i] = lo + 2 * i;
  for (const p of primes) {
    if (p * p > hi + 2) break;
    let first = Math.ceil(lo / p) * p;
    if (first % 2 === 0) first += p;
    for (let i = (first - lo) / 2; i < length; i += p) {
      let residue = remaining[i];
      do {
        residue /= p;
        omega[i]++;
      } while (residue % p === 0);
      remaining[i] = residue;
    }
  }
  for (let i = 0; i < length; i++) {
    if (remaining[i] > 1) omega[i]++;
  }
  return q => {
    const i = (q - lo) / 2;
    return omega[i] === 1 && omega[i + 1] <= 2;
  };
}

function firstInClass(lo, residue, modulus) {
  return lo + (residue - lo % modulus + modulus) % modulus;
}

function inventory(chen, lo, hi, output) {
  for (let q = firstInClass(lo, 5, 6); q <= hi; q += 6) {
    if (!chen(q) || !chen(q + 6)) continue;
    output.push(q);
  }
}

function upperBound(sorted, key) {
  let lo = 0;
  let hi = sorted.length;
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2);
    if (sorted[mid] <= key) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

function physicalWindow(X) {
  return {lo: Math.floor(5 * X / 6), hi: Math.floor(7 * X / 8)};
}

function countInWindow(sorted, X) {
  const {lo, hi} = physicalWindow(X);
  return upperBound(sorted, hi) - upperBound(sorted, lo);
}

function movingMinimum(sorted, start, end) {
  const window = physicalWindow(start);
  let entered = upperBound(sorted, window.hi);
  let exited = upperBound(sorted, window.lo);
  const enter = i => i < sorted.length ? Math.ceil(8 * sorted[i] / 7) : Infinity;
  const exit = i => i < sorted.length ? Math.ceil(6 * sorted[i] / 5) : Infinity;
  let at = start;
  let min = Infinity;
  let firstMinimum = null;
  let lastZero = null;
  while (at <= end) {
    const count = entered - exited;
    const next = Math.min(end + 1, enter(entered), exit(exited));
    assert(next > at && count >= 0);
    if (count < min) {
      min = count;
      firstMinimum = at;
    }
    if (count === 0) lastZero = next - 1;
    at = next;
    while (enter(entered) === at) entered++;
    while (exit(exited) === at) exited++;
  }
  return {min, firstMinimum, lastZero};
}

function signedCluster(chen, lo, hi) {
  let twoOrMore = 0;
  let outerPair = 0;
  let triple = 0;
  let aCount = 0;
  let bCount = 0;
  let outerOnlyExample = null;
  for (let a = firstInClass(lo + 1, 17, 30); a <= hi - 6; a += 30) {
    const left = Number(chen(a));
    const middle = Number(chen(a + 6));
    const right = Number(chen(a + 12));
    twoOrMore += Number(left + middle + right >= 2);
    outerPair += left * right;
    triple += left * middle * right;
    aCount += left * middle;
    bCount += middle * right;
    if (outerOnlyExample === null && left && right && !middle) outerOnlyExample = a;
  }
  const signed = twoOrMore - outerPair + 2 * triple;
  assert.equal(signed, aCount + bCount);
  return {twoOrMore, outerPair, triple, aCount, bCount, signed, outerOnlyExample};
}

const chen = chenByProducts(maxX + 14);
const right = [];
inventory(chen, 5, maxX, right);

const reference = [];
const primes = trialPrimes(Math.floor(Math.sqrt(maxX + 14)));
const blockWidth = 1_000_000;
for (let lo = 5; lo <= maxX; lo += blockWidth) {
  const hi = Math.min(lo + blockWidth - 1, maxX);
  inventory(chenByFactorMultiplicity(lo, hi + 6, primes), lo, hi, reference);
}
assert.deepEqual(reference, right);
assert(right.every(q => q === 5 || [11, 17, 23].includes(q % 30)));

const A = right.filter(q => q % 30 === 17);
const B = right.filter(q => q % 30 === 23);
const E = right.filter(q => q % 30 === 11);
const hard = right.filter(q => q % 30 === 17 || q % 30 === 23);

const counts = samples.map(X => {
  const {lo, hi} = physicalWindow(X);
  const cluster = signedCluster(chen, lo, hi);
  const refChen = chenByFactorMultiplicity(firstInClass(lo + 1, 17, 30), hi + 6, primes);
  assert.deepEqual(signedCluster(refChen, lo, hi), cluster);
  const aCount = countInWindow(A, X);
  const bCount = countInWindow(B, X);
  const edgeA = aCount - cluster.aCount;
  const edgeB = bCount - cluster.bCount;
  assert(edgeA >= 0 && edgeA <= 1 && edgeB >= 0 && edgeB <= 1);
  return {
    X, lo, hi,
    prefix: {all: upperBound(right, X), A: upperBound(A, X), B: upperBound(B, X), E: upperBound(E, X)},
    window: {A: aCount, B: bCount, E: countInWindow(E, X)},
    cluster: {...cluster, edgeA, edgeB},
  };
});

const decades = samples.slice(0, -1).map((start, i) => {
  const end = i === samples.length - 2 ? maxX : samples[i + 1] - 1;
  return {
    start, end,
    A: movingMinimum(A, start, end),
    B: movingMinimum(B, start, end),
    hard: movingMinimum(hard, start, end),
  };
});

const lastZero = {
  A: movingMinimum(A, 1, maxX).lastZero,
  B: movingMinimum(B, 1, maxX).lastZero,
  hard: movingMinimum(hard, 1, maxX).lastZero,
};
for (const [name, pool] of Object.entries({A, B, hard})) {
  assert.equal(countInWindow(pool, lastZero[name]), 0);
  assert(countInWindow(pool, lastZero[name] + 1) > 0);
}
const emptyHardX = lastZero.hard;
const emptyWindow = physicalWindow(emptyHardX);
const emptyCluster = signedCluster(chen, emptyWindow.lo, emptyWindow.hi);
const emptyRef = chenByFactorMultiplicity(
  firstInClass(emptyWindow.lo + 1, 17, 30), emptyWindow.hi + 6, primes,
);
assert.deepEqual(signedCluster(emptyRef, emptyWindow.lo, emptyWindow.hi), emptyCluster);
assert(emptyCluster.twoOrMore > 0 && emptyCluster.signed === 0);

console.log(JSON.stringify({
  maxX, counts, decades, lastZero,
  emptyHardWindow: {X: emptyHardX, ...emptyWindow, ...emptyCluster},
  verifiedInventorySize: right.length,
}, null, 2));
