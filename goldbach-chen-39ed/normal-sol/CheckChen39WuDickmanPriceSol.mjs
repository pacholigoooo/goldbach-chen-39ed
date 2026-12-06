import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

const source = readFileSync(new URL('./CheckChen39WuStreamingSol.mjs', import.meta.url));
const expectedHash = '963e520eb029a0e06e928a6110e4dc35d8ec58975878a1669aa3a1ba2c4869a1';
assert.equal(createHash('sha256').update(source).digest('hex'), expectedHash);

function replaceOnce(input, before, after) {
  assert.equal(input.split(before).length, 2, `expected one match for ${before}`);
  return input.replace(before, after);
}

function run(input) {
  return JSON.parse(execFileSync(process.execPath, ['--input-type=module', '-', '8400', '20'], {
    input,
    encoding: 'utf8',
  }));
}

const original = source.toString('utf8');
let adjusted = replaceOnce(original, '15n * cBig ** 3n', '17n * cBig ** 3n');
adjusted = replaceOnce(adjusted,
  'moment2 + (ix > 0 ? ceil(moment3 * dickman.mesh, ix) : 0);',
  'min(moment2, ceil((moment2 + moment3) * dickman.mesh, max(1, ix)));');

const old = run(original);
const improved = run(adjusted);
assert.equal(old.head, '25420017320867');
assert.equal(improved.head, '25423431954057');
assert.equal(old.reverse, improved.reverse);
assert.equal(old.seed, '999900162220001');
assert.equal(improved.seed, '999900281429290');

const parts = ['s1', 's2', 's3', 's4', 's5', 'reverse', 'seed', 'head'];
const changes = Object.fromEntries(parts.map((part) => [part, BigInt(improved[part]) - BigInt(old[part])]));
const combinedHead = BigInt(improved.head) + 2963916813891n + 12433888152n + 322740792324n;
const net = combinedHead - 28298814465000n;
assert.equal(combinedHead, 28722523448424n);
assert.equal(net, 423708983424n);

function ceilDivide(numerator, denominator) {
  return (numerator + denominator - 1n) / denominator;
}

function roundedIntegerQuotient(numerator, denominator) {
  assert.ok(Number.isSafeInteger(numerator));
  const quotient = Math.floor(numerator / denominator);
  assert.ok(quotient * denominator <= numerator);
  assert.ok((quotient + 1) * denominator > numerator);
  return quotient + Number(quotient * denominator < numerator);
}

const mesh = 10_000;
const cutoff = 84;
const convolutionScale = 10_000_000_000;
const scale = BigInt(old.scale);

function smallFactorsUpper(count, end) {
  const kernelScale = 20_000_000;
  const kernel = Array.from({ length: end + 1 }, (_, j) => (
    j < cutoff ? 0 : roundedIntegerQuotient(kernelScale, j)
  ));
  let row = new Float64Array(end + 1);
  row[0] = convolutionScale;
  for (let k = 1; k <= count; k++) {
    const next = new Float64Array(end + 1);
    for (let j = k * cutoff; j <= end; j++) {
      let numerator = 0;
      for (let factor = cutoff; factor <= j - (k - 1) * cutoff; factor++) {
        numerator += row[j - factor] * kernel[factor];
      }
      next[j] = roundedIntegerQuotient(numerator, kernelScale * k);
    }
    row = next;
  }
  return row;
}

function twoLargeSplitFactorsFee(threshold) {
  const end = mesh - 2 * threshold;
  const row = smallFactorsUpper(7, end);
  const kernelScale = 10n ** 12n;
  let upper = 0n;
  for (let j = 7 * cutoff; j <= end; j++) {
    const gap = BigInt(end - j);
    const twoLargeKernel = ceilDivide(kernelScale * BigInt(mesh) * gap,
      BigInt(threshold) * BigInt(mesh - threshold - j));
    upper += BigInt(row[j]) * twoLargeKernel;
  }
  return ceilDivide(upper * 61411n * scale,
    BigInt(convolutionScale) * 2n * kernelScale * 1000000n * 256n);
}

function largestInertWithTwoLargeSplitFactorsFee(threshold) {
  const end = mesh - 3 * threshold;
  const row = smallFactorsUpper(6, end);
  let upper = 0n;
  for (let j = 6 * cutoff; j <= end; j++) {
    upper += BigInt(row[j]) * BigInt(end - j) ** 2n;
  }
  return ceilDivide(upper * BigInt(mesh) * 61411n * scale,
    BigInt(convolutionScale) * 12n * BigInt(threshold) ** 3n * 1000000n * 256n);
}

const allInertFee = ceilDivide(73771158163000n, 256n);
const otherShapesFee = 67640849000n;
const thinInertFee = 49733561000n;
const largestSplitFee = twoLargeSplitFactorsFee(3240);
const largestInertFee = largestInertWithTwoLargeSplitFactorsFee(2400);
const coloredNet = net - allInertFee - otherShapesFee - thinInertFee - largestSplitFee - largestInertFee;
assert.equal(largestSplitFee, 13758090793n);
assert.equal(largestInertFee, 3499310570n);
assert.equal(coloredNet, 908585486n);

console.log(JSON.stringify({
  scale: old.scale,
  original: old,
  improved,
  changes: Object.fromEntries(parts.map((part) => [part, changes[part].toString()])),
  combinedHead: combinedHead.toString(),
  net: net.toString(),
  largestSplitFee: largestSplitFee.toString(),
  largestInertFee: largestInertFee.toString(),
  coloredNet: coloredNet.toString(),
}));
