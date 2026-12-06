"use strict";

const assert = require("node:assert/strict");
const scale = 1n << 52n;
const sieveGrid = 65_536;
const integrationSteps = 32_768;

function floorDiv(n, d) {
  return n >= 0n ? n / d : -((-n + d - 1n) / d);
}

function ceilDiv(n, d) {
  return -floorDiv(-n, d);
}

function rational(n, d = 1) {
  const numerator = BigInt(n) * scale;
  const denominator = BigInt(d);
  return [floorDiv(numerator, denominator), ceilDiv(numerator, denominator)];
}

function add([a, b], [c, d]) {
  return [a + c, b + d];
}

function sub([a, b], [c, d]) {
  return [a - d, b - c];
}

function mul([a, b], [c, d]) {
  if (a >= 0n && c >= 0n) return [floorDiv(a * c, scale), ceilDiv(b * d, scale)];
  const products = [a * c, a * d, b * c, b * d];
  const low = products.reduce((x, y) => x < y ? x : y);
  const high = products.reduce((x, y) => x > y ? x : y);
  return [floorDiv(low, scale), ceilDiv(high, scale)];
}

function div(x, [a, b]) {
  assert(a > 0n);
  return mul(x, [floorDiv(scale * scale, b), ceilDiv(scale * scale, a)]);
}

const one = rational(1);
const two = rational(2);

// Every argument in the certificate is mathematically in [1, 3].
function log([lo, hi]) {
  const left = lo < scale ? scale : lo;
  assert(left <= hi && hi <= 3n * scale);
  const yLo = floorDiv((left - scale) * scale, left + scale);
  const yHi = ceilDiv((hi - scale) * scale, hi + scale);
  const y2Lo = floorDiv(yLo * yLo, scale);
  const y2Hi = ceilDiv(yHi * yHi, scale);
  let powerLo = yLo;
  let powerHi = yHi;
  let sumLo = 0n;
  let sumHi = 0n;
  for (let j = 0n; j < 14n; j++) {
    const d = 2n * j + 1n;
    sumLo += floorDiv(powerLo, d);
    sumHi += ceilDiv(powerHi, d);
    powerLo = floorDiv(powerLo * y2Lo, scale);
    powerHi = ceilDiv(powerHi * y2Hi, scale);
  }
  // For y <= 1/2, the omitted positive tail is below 3 * 2^(-29).
  return [2n * sumLo, 2n * sumHi + ceilDiv(3n * scale, 1n << 29n)];
}

function sieveFunctions() {
  const grid = sieveGrid;
  const aLo = new BigInt64Array(6 * grid + 1);
  const aHi = new BigInt64Array(6 * grid + 1);
  const bLo = new BigInt64Array(6 * grid + 1);
  const bHi = new BigInt64Array(6 * grid + 1);
  aLo.fill(scale, 0, 3 * grid + 1);
  aHi.fill(scale, 0, 3 * grid + 1);
  for (let i = 2 * grid; i < 6 * grid; i++) {
    const j = i - grid;
    const left = BigInt(j);
    const right = left + 1n;
    bLo[i + 1] = bLo[i] + floorDiv(aLo[j], right);
    bHi[i + 1] = bHi[i] + ceilDiv(aHi[j + 1], left);
    if (i < 3 * grid) continue;
    aLo[i + 1] = aLo[i] + floorDiv(bLo[j], right);
    aHi[i + 1] = aHi[i] + ceilDiv(bHi[j + 1], left);
  }
  const gridInt = BigInt(grid);
  function lookup(s, lower, upper) {
    // The level arguments in the integrals lie in [2, 6].
    const lo = s[0] < 2n * scale ? 2n * scale : s[0];
    const hi = s[1] > 6n * scale ? 6n * scale : s[1];
    assert(lo <= hi);
    const left = Number(floorDiv(lo * gridInt, scale));
    const right = Number(ceilDiv(hi * gridInt, scale));
    return div(mul(two, [lower[left], upper[right]]), [lo, hi]);
  }
  // These enclose F(s)/exp(gamma) and f(s)/exp(gamma), respectively.
  return {F: s => lookup(s, aLo, aHi), f: s => lookup(s, bLo, bHi)};
}

function integral(fn, start, end) {
  const width = sub(end, start);
  assert(width[0] > 0n);
  const cells = BigInt(integrationSteps);
  const step = scale / cells;
  let sumLo = 0n;
  let sumHi = 0n;
  for (let i = 0n; i < scale; i += step) {
    const [lo, hi] = fn(add(start, mul(width, [i, i + step])));
    sumLo += lo;
    sumHi += hi;
  }
  return mul(width, [floorDiv(sumLo, cells), ceilDiv(sumHi, cells)]);
}

function formatBound(bound) {
  const denom = 100_000_000n;
  function decimal(n) {
    const sign = n < 0n ? "-" : "";
    const v = n < 0n ? -n : n;
    return sign + (v / denom) + "." + (v % denom).toString().padStart(8, "0");
  }
  return [decimal(floorDiv(bound[0] * denom, scale)), decimal(ceilDiv(bound[1] * denom, scale))];
}

const {F, f} = sieveFunctions();
const options = process.argv.slice(2);
assert(options.length === 0 || (options.length === 1 && options[0] === "--averaged"));
const averaged = options.length === 1;
const theta = averaged ? rational(958, 1000) : rational(9707, 10_000);
const level = averaged ? rational(4719, 10_000) : sub(theta, rational(1, 2));
const tripleLevel = averaged ? rational(4684, 10_000) : level;
const fourTagLevel = averaged ? rational(9473, 20_000) : level;
const kappa = div(level, rational(6));
const kappa2 = rational(averaged ? 112 : 111, 1000);
const sigma1 = rational(averaged ? 314 : 313, 1000);
const sigma2 = rational(averaged ? 272 : 271, 1000);
const tripleSwitchFactor = div(two, tripleLevel);
const fourTagSwitchFactor = div(two, fourTagLevel);
const omegaBound = rational(4, 7);
assert(log(rational(7, 4))[1] < omegaBound[0]);
if (averaged) {
  const shortness = sub(one, theta);
  assert(sub(sub(theta, mul(two, level)), div(shortness, rational(3)))[0] > 0n);
  assert(sub(sub(theta, mul(two, tripleLevel)), div(shortness, two))[0] > 0n);
  assert(sub(sub(theta, mul(two, fourTagLevel)), div(shortness, rational(4)))[0] > 0n);
}

const G = {};
G[0] = div(f(rational(6)), kappa);
G[1] = integral(t => div(F(div(sub(level, t), t)), mul(t, t)), kappa, kappa2);
for (const [i, end] of [[2, sigma1], [3, sigma2]]) {
  G[i] = integral(t => div(F(div(sub(level, t), kappa)), mul(kappa, t)), kappa, end);
}

const mixed = add(kappa, kappa2);
const twiceK2 = mul(two, kappa2);
const twiceK = mul(two, kappa);
const fiveEnd = sub(level, twiceK);
function sumWeight(t) {
  return div(f(div(sub(level, t), kappa)), mul(kappa, t));
}

G[4] = add(
  integral(t => mul(sumWeight(t), log(div(sub(t, kappa), kappa))), twiceK, mixed),
  integral(t => mul(sumWeight(t), log(div(kappa2, sub(t, kappa2)))), mixed, twiceK2),
);

function fifth(t, top) {
  const ratio = div(mul(top, sub(t, kappa)), mul(kappa, sub(t, top)));
  return mul(sumWeight(t), log(ratio));
}
G[5] = add(
  integral(t => fifth(t, sub(t, kappa2)), mixed, twiceK2),
  integral(t => fifth(t, kappa2), twiceK2, fiveEnd),
);

function thirdPrime(t, lowerSecond) {
  const logRatio = log(div(sub(sub(one, t), lowerSecond), lowerSecond));
  return div(logRatio, mul(t, sub(one, t)));
}
G[7] = mul(tripleSwitchFactor, integral(t => thirdPrime(t, t), sigma1, rational(1, 3)));
G[8] = mul(tripleSwitchFactor, integral(t => thirdPrime(t, t), sigma2, rational(1, 3)));
G[9] = mul(tripleSwitchFactor, integral(t => thirdPrime(t, sigma1), kappa, sigma1));
G[10] = mul(tripleSwitchFactor, integral(t => thirdPrime(t, sigma2), kappa2, sigma2));

G[13] = mul(mul(fourTagSwitchFactor, div(omegaBound, two)), integral(t => {
  const tail = log(div(kappa2, t));
  return div(mul(log(div(t, kappa)), mul(tail, tail)), mul(t, t));
}, kappa, kappa2));

G[14] = mul(mul(fourTagSwitchFactor, omegaBound), integral(t => {
  const firstTwo = sub(div(one, kappa), div(add(one, log(div(t, kappa))), t));
  return div(mul(firstTwo, log(div(sub(fiveEnd, t), kappa2))), t);
}, kappa, kappa2));

const gross = add(mul(rational(4), G[0]), add(G[4], G[5]));
let charges = mul(two, add(G[7], G[8]));
for (const j of [1, 2, 3, 9, 10, 13, 14]) charges = add(charges, G[j]);
const margin = div(sub(gross, charges), rational(4));
assert(margin[0] > 0n);
console.log(JSON.stringify({
  theta: formatBound(theta),
  ...(averaged ? {forwardLevel: formatBound(level), tripleLevel: formatBound(tripleLevel),
    fourTagLevel: formatBound(fourTagLevel)} : {}),
  coefficients: Object.fromEntries(Object.entries(G).map(([j, value]) => [j, formatBound(value)])),
  margin: formatBound(margin),
}, null, 2));
