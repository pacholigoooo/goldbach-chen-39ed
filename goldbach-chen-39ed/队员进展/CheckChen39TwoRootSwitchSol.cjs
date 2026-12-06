const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

// Exponents use units 1e-6. Prices and integral contributions use units 1e-15.
const EXPONENT = 1_000_000;
const PRICE = 10n ** 15n;
const STEP = 250;
const ROUGH = 8400;
const ORDINARY = 499800;
const OUTER = 180;
const LOW = 100;
const SAFETY = 250;
const MIN_SHORT = 240000;
const MAX_SHORT = 440000;
const BASE = 72000;
const SHORT_MARK = 116000;
const MID = 256000;
const LONG = 324830;

// Reuse the project's integer upper integral for the linear upper sieve.
const sourcePath = path.join(__dirname, "../normal-sol/CheckChen39WuReversePairSol.mjs");
const source = fs.readFileSync(sourcePath, "utf8");
const [table] = source.split("\nbuchstabCap();");
assert(table.length < source.length);
const {linearUpper, eulerLower} = new Function(
  table + "\nreturn {linearUpper, eulerLower: GAMMA_LO};"
)();

const shallow = [];
for (let kappa = 26000; kappa <= 38000; kappa += 500) {
  shallow.push([kappa, linearUpper(BigInt(kappa), BigInt(ROUGH))]);
}
const ordinary = PRICE * BigInt(EXPONENT) / BigInt(ORDINARY - 2 * ROUGH);

function deepLevel(lower, upper, kappa) {
  if (lower < MIN_SHORT || upper > MAX_SHORT) return 0;
  const e = kappa + OUTER + LOW;
  const q = lower - 400;
  const s = Math.floor(Math.min(
    lower - 400,
    EXPONENT - 2 * upper - 2 * e - SAFETY,
    (2 * EXPONENT - 2 * upper - q - 2 * e - SAFETY) / 3,
    (EXPONENT - upper - 2 * e - SAFETY) / 2,
    (50 * EXPONENT - 71 * upper - 135 * e - 64 * SAFETY) / 93,
    (2 * EXPONENT - upper - q - 4 * e - 2 * SAFETY) / 5,
    (50 * EXPONENT - 39 * upper - 11 * q - 135 * e - 64 * SAFETY) / 125,
    EXPONENT - q - upper - SAFETY,
  ));
  return s > 0 ? q + s - e : 0;
}

const rates = new Map();
function saving(lower, upper) {
  const key = lower * EXPONENT + upper;
  if (rates.has(key)) return rates.get(key);
  let best = 0n;
  for (const [kappa, upperLinear] of shallow) {
    const level = deepLevel(lower, upper, kappa);
    if (level <= 0) continue;
    const inverse = (upperLinear * BigInt(EXPONENT) + BigInt(level) - 1n) / BigInt(level);
    const rate = ordinary - inverse;
    if (rate > best) best = rate;
  }
  rates.set(key, best);
  return best;
}

function main() {
  const amounts = Array(4).fill(0n);
  const boxes = Array(4).fill(0);
  for (let z = STEP * Math.ceil(EXPONENT / (3 * STEP)); z < EXPONENT - 2 * BASE; z += STEP) {
    const zHigh = z + STEP;
    // The old Zheng credit already used [0.4, 0.6] for the largest factor.
    if (z < 600000 && zHigh > 400000) continue;
    for (let x = Math.max(BASE, EXPONENT - 2 * z); 2 * (x + STEP) + zHigh <= EXPONENT; x += STEP) {
      const xHigh = x + STEP;
      const y = EXPONENT - zHigh - xHigh;
      const yHigh = EXPONENT - z - x;
      assert(xHigh <= y && yHigh <= z);
      const weights = [
        x >= LONG ? 2 : 0,
        x >= MID ? 2 : 0,
        xHigh <= LONG && y >= LONG ? 1 : 0,
        x >= SHORT_MARK && xHigh <= MID && y >= MID ? 1 : 0,
      ];
      if (!weights.some(Boolean)) continue;
      const rate = [saving(x, xHigh), saving(y, yHigh), saving(z, zHigh)]
        .reduce((best, next) => next > best ? next : best);
      if (rate === 0n) continue;
      const cell = eulerLower * BigInt(BASE * STEP * STEP) * rate /
        (2n * PRICE * BigInt(xHigh) * BigInt(yHigh) * BigInt(zHigh));
      for (const [index, weight] of weights.entries()) {
        if (weight === 0) continue;
        amounts[index] += cell * BigInt(weight);
        boxes[index]++;
      }
    }
  }
  const total = amounts.reduce((sum, next) => sum + next, 0n);
  assert(total > 2_100_000_000_000n);
  console.log(JSON.stringify({scale: PRICE.toString(), boxes, terms: amounts.map(String),
    credit: total.toString()}));
}

main();
