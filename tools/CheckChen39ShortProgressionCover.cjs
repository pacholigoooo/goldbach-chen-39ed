"use strict";

// A positive reserve proves that the permitted primes cannot kill the whole row.
const assert = require("node:assert/strict");
const hardRow = process.argv[3] === "hard";
const limit = hardRow ? 5000000 : 1750000;
const lastPrimeChecked = hardRow ? 65000 : 55000;
const refinedPrimeLimit = 271;
const desiredSlots = Number(process.argv[2] || 11);
const requiredReserve = hardRow ? Number(process.argv[4] || 16) : 1;
assert(Number.isInteger(desiredSlots) && desiredSlots >= 5 && desiredSlots <= (hardRow ? 16 : 11));
assert(Number.isSafeInteger(requiredReserve) && requiredReserve >= 1);

function makeInventory() {
  const least = new Uint32Array(limit + 9);
  const order = new Uint8Array(least.length);
  const primes = [];
  for (let n = 2; n < least.length; n++) {
    if (!least[n]) {
      least[n] = n;
      primes.push(n);
    }
    order[n] = order[n / least[n]] + 1;
    for (const p of primes) {
      if (p > least[n] || p * n >= least.length) break;
      least[p * n] = p;
    }
  }
  const points = [];
  for (let q = 5; q <= limit; q += 6) {
    if (hardRow && (q <= 100000 || q % 30 !== 17)) continue;
    if (least[q] === q && least[q + 6] === q + 6 &&
        order[q + 2] <= 2 && order[q + 8] <= 2) points.push(q);
  }
  return {points, primes: primes.filter(p => p >= 13 && p <= lastPrimeChecked)};
}

const stamp = new Uint32Array(lastPrimeChecked + 1);
const counts = new Uint16Array(lastPrimeChecked + 1);
let epoch = 0;
function capacity(row, prime) {
  epoch++;
  let result = 0;
  for (const q of row) {
    const a = q % prime;
    const b = a < 2 ? a + prime - 2 : a - 2;
    if (stamp[a] !== epoch) { stamp[a] = epoch; counts[a] = 0; }
    if (stamp[b] !== epoch) { stamp[b] = epoch; counts[b] = 0; }
    result = Math.max(result, ++counts[a], ++counts[b]);
  }
  return result;
}

function keep(row, prime, residue) {
  if (residue < 0) return row;
  return row.filter(q => q % prime !== residue && (q - 2) % prime !== residue);
}

const {points, primes} = makeInventory();
if (!hardRow) {
  assert.equal(points.length, 3259);
  assert.equal(points.at(-1), 1749611);
}
function trialOrder(value) {
  let order = 0;
  for (let factor = 2; factor * factor <= value; factor++) {
    while (value % factor === 0) {
      value /= factor;
      order++;
    }
  }
  return order + Number(value > 1);
}
for (const q of points) {
  assert(q % 6 === 5 && trialOrder(q) === 1 && trialOrder(q + 6) === 1);
  assert(trialOrder(q + 2) <= 2 && trialOrder(q + 8) <= 2);
  if (hardRow) assert(q % 30 === 17 && q > 100000 && trialOrder((q + 8) / 5) === 1);
}
const diameter = points.at(-1) - points[0];
const stride = hardRow ? 30 : 6;
const tail = 2 * (1 + Math.floor(diameter / (stride * (lastPrimeChecked + 1))));
const small = primes.filter(p => p <= refinedPrimeLimit);
const large = primes.filter(p => p > refinedPrimeLimit);
let subrows = 0;

// 'rest' bounds every prime above the refinement limit: only the largest
// desiredSlots entries can contribute to any future union bound.
function reserve(row, budget, possible, rest, depth) {
  subrows++;
  const costs = possible.map(p => ({p, loss: capacity(row, p)}));
  const worst = [...costs.map(item => item.loss), ...rest].sort((a,b) => b-a);
  const simple = row.length - worst.slice(0, budget).reduce((a,b) => a+b, 0);
  if (simple >= requiredReserve || depth === 0 || budget === 0 || costs.length === 0) return simple;
  const chosen = costs.reduce((u,v) => u.loss >= v.loss ? u : v).p;
  const remaining = possible.filter(p => p !== chosen);
  let result = reserve(row, budget, remaining, rest, depth - 1);
  if (result < requiredReserve) return result;
  for (let residue = 0; residue < chosen; residue++) {
    const child = keep(row, chosen, residue);
    const childMin = reserve(child, budget - 1, remaining, rest, depth - 1);
    result = Math.min(result, childMin);
    if (result < requiredReserve) break;
  }
  return result;
}

let minimum = Infinity, weakest, rows = 0;
for (let r5 = -1; r5 < 5; r5++) {
  if (hardRow && r5 !== 1) continue;
  const row5 = keep(points, 5, r5);
  for (let r7 = -1; r7 < 7; r7++) {
    const row7 = keep(row5, 7, r7);
    for (let r11 = -1; r11 < 11; r11++) {
      const row = keep(row7, 11, r11);
      const budget = desiredSlots - Number(r5 >= 0) - Number(r7 >= 0) - Number(r11 >= 0);
      const rest = large.map(p => capacity(row, p));
      rest.push(...Array(desiredSlots).fill(tail));
      rest.sort((a,b) => b-a);
      rest.length = desiredSlots;
      const bound = reserve(row, budget, small, rest, hardRow ? 4 : 3);
      if (bound < minimum) { minimum = bound; weakest = [r5,r7,r11]; }
      rows++;
    }
  }
}
console.log(JSON.stringify({limit, endpoints: points.length, largest: points.at(-1),
  slots: desiredSlots, rows, subrows, tail, minimum, weakest, hardRow, requiredReserve}));
assert(epoch < 2 ** 32 && points.length < 2 ** 16);
assert(minimum >= requiredReserve, "the union bounds did not certify the requested reserve");
