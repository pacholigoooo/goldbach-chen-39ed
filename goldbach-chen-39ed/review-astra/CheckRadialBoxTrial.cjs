"use strict";

const assert = require("node:assert/strict");

const massUnit = 2 ** 35;
const radix = 4096;
const ratioUnit = 10000n;
const scoreUnit = 100000000n;

function makeWeights(k, cellsPerAxis, shapePercent, blockPercent, scale) {
  const cells = k * cellsPerAxis;
  const blocks = [];
  const cumulative = new Float64Array(cells + 1);
  let normalization = 0;
  let greatestSquare = 0;
  for (let low = 1; low <= cells; ) {
    const high = Math.min(cells, Math.floor((100 + blockPercent) * low / 100));
    const divisor = 2 * shapePercent * cellsPerAxis + 100 * (low + high - 1);
    const weight = Math.max(1, Math.floor((400 * scale + divisor) / (2 * divisor)));
    const square = weight * weight;
    blocks.push({ low, high, upperDigit: Math.floor(square / radix), lowerDigit: square % radix });
    for (let j = low; j <= high; j++) cumulative[j] = cumulative[j - 1] + weight;
    normalization += (high - low + 1) * square;
    greatestSquare = Math.max(greatestSquare, square);
    low = high + 1;
  }

  // Each range sum is disjoint. All numerators in the two small divisions
  // stay below 2^51, so floor of the binary64 division is the exact integer quotient.
  assert(massUnit * Math.floor(greatestSquare / radix) < 2 ** 51);
  assert((normalization + massUnit) * radix < 2 ** 51);
  return { cells, blocks, cumulative, normalization };
}

function multiplyRow(row, next, prefix, degree, weights) {
  const { cells, blocks, normalization } = weights;
  for (let s = 0; s <= cells; s++) prefix[s + 1] = prefix[s] + row[s];
  assert(prefix[cells + 1] <= massUnit);
  next.fill(0);
  for (let s = degree; s <= cells; s++) {
    let upper = 0;
    let lower = 0;
    for (const { low, high, upperDigit, lowerDigit } of blocks) {
      if (low > s - degree + 1) break;
      const rangeMass = prefix[s - low + 1] - prefix[Math.max(0, s - high)];
      upper += upperDigit * rangeMass;
      lower += lowerDigit * rangeMass;
    }
    const quotient = Math.floor(upper / normalization);
    next[s] = radix * quotient + Math.floor(
      ((upper - quotient * normalization) * radix + lower) / normalization
    );
  }
}

function checkTinyRows() {
  const weights = makeWeights(4, 3, 16, 13, 70);
  const { cells, cumulative, normalization } = weights;
  let row = new Float64Array(cells + 1);
  let next = new Float64Array(cells + 1);
  const prefix = new Float64Array(cells + 2);
  row[0] = massUnit;
  for (let degree = 1; degree <= 4; degree++) {
    multiplyRow(row, next, prefix, degree, weights);
    for (let s = 0; s <= cells; s++) {
      let exact = 0n;
      for (let j = 1; j <= s; j++) {
        const weight = BigInt(cumulative[j] - cumulative[j - 1]);
        exact += BigInt(row[s - j]) * weight * weight;
      }
      assert.equal(BigInt(next[s]), exact / BigInt(normalization));
    }
    [row, next] = [next, row];
  }
}

function certifiedScores(test) {
  const { k, per, shape, block, scale, a, r, extra, e, rank, theta, d } = test;
  const weights = makeWeights(k, per, shape, block, scale);
  const { cells, cumulative, normalization } = weights;
  const size = BigInt(cells);
  const R = BigInt(r), extraR = BigInt(extra), E = BigInt(e), U = ratioUnit;
  const rStar = R + extraR;
  assert(2n * R + U / 2n < BigInt(theta));
  assert(U + 6n * rStar < 3n * BigInt(theta));
  assert(3n * rStar < BigInt(theta));
  const twoPower = 2n ** BigInt(rank + 1);
  // D = a(k+2a) / (2(2a-1) r e) + 2 is a one-sided divisor cost.
  const costDen = BigInt(2 * (2 * a - 1)) * R * E;
  const costNum = BigInt(a * (k + 2 * a)) * U * U + 2n * costDen;
  let row = new Float64Array(cells + 1);
  let next = new Float64Array(cells + 1);
  const prefix = new Float64Array(cells + 2);
  row[0] = massUnit;
  let rayleighNum = 0n, scoreNum = 0n;
  for (let degree = 1; degree <= k; degree++) {
    if (degree === k) {
      for (let s = k - 1; s <= cells; s++) {
        const marginal = BigInt(cumulative[cells - s]);
        const mass = BigInt(row[s]) * marginal * marginal;
        // Width = extra/r + (1-e)(1-s/N) in the original log-R coordinates.
        const widthNum = extraR * U * size + R * (U - E) * (size - BigInt(s));
        const widthDen = R * U * size;
        const bracketNum = R * twoPower * costDen * widthNum - U * costNum * widthDen;
        const bracketDen = U * twoPower * costDen * widthNum;
        assert(bracketNum >= 0n);
        rayleighNum += mass;
        scoreNum += mass * (scoreUnit * bracketNum / bracketDen);
      }
    }
    multiplyRow(row, next, prefix, degree, weights);
    [row, next] = [next, row];
  }

  const lastMass = row.reduce((total, x) => total + x, 0);
  assert(lastMass <= massUnit);
  const rayleighDen = BigInt(per) * BigInt(normalization) * BigInt(lastMass + k * (cells + 1));
  const scoreDen = U * scoreUnit * rayleighDen;
  const surplus = (U - E) * scoreNum - BigInt(d - 1) * scoreDen;
  assert(surplus > 0n);
  const surplusBillionths = 1000000000n * surplus / scoreDen;
  assert(surplusBillionths >= BigInt(test.floor));
  return [k, cells, rank, String(1000n * rayleighNum / rayleighDen), String(surplusBillionths)];
}

checkTinyRows();
const tests = [
  { k: 280, per: 64, shape: 16, block: 13, scale: 30000, a: 9,  r: 2474, extra: 830, e: 1320, rank: 16, theta: 9950, d: 2, floor: 2897628 },
  { k: 400, per: 16, shape: 16, block: 30, scale: 15000, a: 11, r: 2324, extra: 830, e: 1200, rank: 17, theta: 9650, d: 2, floor: 8618814 },
  { k: 525, per: 24, shape: 16, block: 13, scale: 30000, a: 12, r: 2299, extra: 830, e: 1390, rank: 17, theta: 9600, d: 2, floor: 11232799 },
];
for (const test of tests) console.log(certifiedScores(test).join(" "));
