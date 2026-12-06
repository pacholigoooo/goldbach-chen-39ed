"use strict";

const assert = require("node:assert/strict");

const mesh = 4000n;
const denominator = 100000000n;
const width = denominator / mesh;
const margin = 1000n;
const oldLevel = 3n * denominator / 5n;
const scale = 10n ** 16n;

let gain = 0n;
let cells = 0;
for (let i = 14n * mesh / 100n; i + 1n < mesh / 5n; i++) {
  const uLow = i * width;
  const uHigh = uLow + width;
  for (let j = mesh / 20n; j + 1n < i; j++) {
    const vLow = j * width;
    const vHigh = vLow + width;
    const sumLow = uLow + vLow;
    if (15n * sumLow <= 4n * denominator) continue;

    const firstCrossingBound = (8n * denominator + 3n * uLow - 9n * margin) / 14n;
    const firstPrimeBound = (2n * denominator - 2n * uHigh + vLow - 3n * margin) / 3n;
    const upperSieveParameterBound = uLow + 4n * vLow;
    const level = [firstCrossingBound, firstPrimeBound, upperSieveParameterBound]
      .reduce((a, b) => a < b ? a : b) - 100n;
    if (level < oldLevel + 4000n) continue;

    const cellNumerator = 2n * (level - oldLevel) * denominator ** 3n * scale;
    const cellDenominator = mesh ** 2n * uHigh * vHigh * (oldLevel - sumLow) * (level - sumLow);
    gain += cellNumerator / cellDenominator;
    cells++;
  }
}

assert.equal(cells, 22231);
assert(gain > 51475886647000n);
console.log(`cells=${cells} gain>=${gain}/${scale}`);

// Previously certified lower margins at beta=0.30044 and beta=0.300915.
const exponentDenominator = 10n ** 11n;
const roughCutoff = 28035128923n;
const tripleMass = 1067395n;
const gainAlreadyPaid = 1469131n;
const ordinaryFeeNumerator = 10n * denominator - 3n * gainAlreadyPaid;

for (const [baseline, start, end] of [
  [12410n, 30044000000n, 30048210000n],
  [5643n, 30091500000n, 30095310000n],
]) {
  const a = end * (exponentDenominator - roughCutoff);
  const b = roughCutoff * (exponentDenominator - end);
  // For x>1, 2(x-1)/(x+1) < log(x) < x-1.
  const primeProductMass = 2n * (a - b) * scale / (a + b) + tripleMass * (scale / denominator);
  const c = end * (exponentDenominator - start);
  const d = start * (exponentDenominator - end);
  const lossNumerator = ordinaryFeeNumerator * (c - d) * scale;
  const lossDenominator = 3n * denominator * d;
  const maximumLoss = (lossNumerator + lossDenominator - 1n) / lossDenominator;
  const net = baseline * (scale / denominator) + gain * primeProductMass / scale - maximumLoss;
  assert(net > 160000000000n);
  console.log(`tested_beta=${end}/${exponentDenominator} net>=${net}/${scale}`);
}
