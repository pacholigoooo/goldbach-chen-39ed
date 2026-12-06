// Extra S9-S10 reverse saving from Zheng section 5 with Q^2 > H.
const E = 1000000n;
const U = 1000000000000000n;
const gammaLo = 1781072417500000n;
const gammaHi = 1781072418500000n;
const c = 8400n;
const a = 72000n;
const y1 = 324830n;
const y2 = 256000n;
const levelBV = 499980n;
const epsilon = 150n;
const margin = 100n;
const slotFloor = 3000n;
const width = 250n;
const ceil = (n, d) => (n + d - 1n) / d;
const min = (...values) => values.reduce((x, y) => x < y ? x : y);
const max = (...values) => values.reduce((x, y) => x > y ? x : y);

function logUpper(numerator, denominator) {
  const w = ceil((numerator - denominator) * U, numerator + denominator);
  const square = ceil(w * w, U);
  let sum = 0n;
  let power = w;
  for (let k = 1n; k < 32n; k += 2n) {
    sum += ceil(2n * power, k);
    power = ceil(power * square, U);
  }
  return sum + ceil(2n * power * U, 33n * (U - square));
}

function linearUpper(kappa) {
  const cells = 800n;
  const length = kappa - 3n * c;
  const denominator = cells * c;
  let integral = 0n;
  for (let i = 1n; i <= cells; ++i) {
    const numerator = denominator + i * length;
    integral += ceil(length * logUpper(numerator, denominator), numerator + denominator);
  }
  return ceil(2n * gammaHi * c * (U + integral), U * kappa);
}

function largestAxisLevel(k, lo, hi) {
  // The existing certified price for a maximum-factor box in [.4,.432].
  const d = min(506000n, E - hi - margin, (3n * lo - 3n * margin) / 2n,
    (8n * E + 3n * lo - 22n * k - 12n * epsilon - margin) / 17n,
    (16n * E + 5n * lo - 40n * k - 24n * epsilon - margin) / 34n,
    (8n * E - 22n * k - 12n * slotFloor - 9n * hi - margin) / 5n,
    (16n * E - 40n * k - 24n * slotFloor - 19n * hi - margin) / 10n);
  const r = max(d - lo + epsilon, slotFloor);
  if (5n * k + 2n * r >= levelBV - margin ||
      2n * r + 3n * (k + hi) >= 2n * (E - margin)) return 0n;
  return d;
}

function leastAxisLevel(k, lo, hi) {
  const d = min(499800n,
    (2n * E + levelBV + lo - 7n * k - 5n * epsilon - 2n * margin) / 5n,
    (3n * E + levelBV - 3n * hi - 11n * k - 5n * epsilon - 4n * margin) / 5n,
    (6n * E + 2n * levelBV - 2n * hi - 19n * k - 12n * epsilon - 8n * margin) / 12n,
    (E + lo - 4n * k - 2n * epsilon - margin) / 2n);
  const r = d - lo + epsilon;
  if (levelBV - k - r <= 2n * k + margin ||
      2n * d + epsilon >= E - margin ||
      2n * r + 3n * (hi + k) >= 2n * (E - margin) ||
      d + k >= E - margin) return 0n;
  return d;
}

function minimumPrice(initial, options, levelFor, lo, hi) {
  let price = initial;
  for (const [k, F] of options) {
    const d = levelFor(k, lo, hi);
    if (d > 0n) price = min(price, ceil(F * E, d));
  }
  return price;
}

const oldOptions = [];
for (let k = 26000n; k <= 40000n; k += 500n) {
  oldOptions.push([k, linearUpper(k)]);
}
const newOptions = [34250n, 34750n, 35250n, 35750n, 36000n, 36250n,
                    36500n, 36750n, 37250n].map(k => [k, linearUpper(k)]);
const ordinary = U * E / (levelBV - 2n * c);
let total = 0n;
let disjoint = 0n;
let boxes = 0;
for (let z = 388000n; z < 432000n; z += width) {
  const zHi = z + width;
  const oldPrice = z < 400000n ? ordinary :
    minimumPrice(ordinary, oldOptions, largestAxisLevel, z, zHi);
  for (let x = 195000n; x < 222000n; x += width) {
    const xHi = x + width;
    const yLo = E - xHi - zHi;
    const yHi = E - x - z;
    if (xHi > yLo || yHi > z || z < y1 || yLo < y2) continue;
    const newPrice = minimumPrice(oldPrice, newOptions, leastAxisLevel, x, xHi);
    if (newPrice >= oldPrice) continue;
    const multiplicity = yLo >= y1 ? 2n : 1n;
    const angle = U * E * width * width * multiplicity / (xHi * yHi * zHi);
    const saving = (oldPrice - newPrice) * angle / U;
    total += saving;
    if (z < 400000n) disjoint += saving;
    ++boxes;
  }
}
const normalized = (value) => 2n * gammaLo * a * value / (4n * U * E);
console.log(JSON.stringify({rough: String(c), boxes, savingUnits: String(normalized(total)),
  disjointUnits: String(normalized(disjoint))}));
