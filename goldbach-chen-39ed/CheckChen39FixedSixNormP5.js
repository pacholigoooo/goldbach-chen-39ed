const scale = 10n ** 12n;
const ceilDiv = (a, b) => (a + b - 1n) / b;

function sqrtFloor(num, den) {
  let lo = 0n;
  let hi = 4n * scale;
  while (hi * hi * den <= num * scale * scale) hi *= 2n;
  while (hi - lo > 1n) {
    const mid = (hi + lo) / 2n;
    if (mid * mid * den <= num * scale * scale) lo = mid;
    else hi = mid;
  }
  return lo;
}

function logAt(w, upper) {
  const num = w - scale;
  const den = w + scale;
  let sum = 0n;
  for (let j = 1n; j < 41n; j += 2n) {
    const a = 2n * scale * num ** j;
    const b = j * den ** j;
    sum += upper ? ceilDiv(a, b) : a / b;
  }
  if (upper) {
    sum += ceilDiv(2n * scale * num ** 41n, 41n * den ** 39n * (den * den - num * num));
  }
  return sum;
}

function aAt(num, den, upper) {
  const w = sqrtFloor(num - den, den) + sqrtFloor(num, den);
  return logAt(w + (upper ? 2n : 0n), upper);
}

const positive = aAt(13n, 5n, false);
const negative = scale - aAt(433n, 375n, false);
const difference = sqrtFloor(13n, 5n) + 1n - sqrtFloor(2n, 1n);
const multiplier = scale + ceilDiv(difference * aAt(8n, 5n, true), sqrtFloor(8n, 5n));
const bracket = positive - ceilDiv(multiplier * negative, scale);
const coefficient = 28n * scale * scale / (22n * (sqrtFloor(65n * 433n, 1000000n) + 1n));
const lower = coefficient * bracket / scale;
if (100n * lower <= 281n * scale) throw Error('Forward constant is too small');

const divisorScale = 10n ** 12n;

function multiply(left, right, leftStart, rightStart, grid) {
  const out = Array(grid + 1).fill(0n);
  for (let i = leftStart; i <= grid - rightStart; i++) {
    for (let j = rightStart; j <= grid - i; j++) {
      out[i + j] += left[i] * right[j];
    }
  }
  return out;
}

function volumeBound(polynomial, rank, numerator, denominator, grid, upper = true) {
  let extremum = polynomial[grid - rank + 1];
  for (let j = grid - rank + 2; j < grid; j++) {
    if (upper ? extremum < polynomial[j] : extremum > polynomial[j]) extremum = polynomial[j];
  }
  const num = scale * BigInt(grid) * numerator * extremum;
  const den = denominator * divisorScale ** BigInt(rank);
  return upper ? ceilDiv(num, den) : num / den;
}

function reverseCosts(grid, splitStart, inertStart, rankLimit, upper = true) {
  const bins = start => Array.from({ length: grid + 1 }, (_, j) => (
    j < start ? 0n : upper ? ceilDiv(divisorScale, BigInt(j)) : divisorScale / BigInt(j + 1)
  ));
  const split = bins(splitStart);
  const inert = bins(inertStart);
  let polynomial = multiply(inert, inert, inertStart, inertStart, grid);
  const bareInertCost = volumeBound(polynomial, 2, 1n, 1n, grid, upper);
  let inertCost = 0n;
  let factorial = 1n;
  for (let k = 0; 2 * inertStart + k * splitStart < grid; k++) {
    inertCost += volumeBound(polynomial, k + 2, 1n, 2n ** BigInt(k) * factorial, grid, upper);
    polynomial = multiply(polynomial, split, 2 * inertStart + k * splitStart, splitStart, grid);
    factorial *= BigInt(k + 1);
  }

  let highRankCost = 0n;
  polynomial = split;
  factorial = 1n;
  for (let rank = 2; rank * splitStart < grid; rank++) {
    polynomial = multiply(polynomial, split, (rank - 1) * splitStart, splitStart, grid);
    factorial *= BigInt(rank);
    if (rank > rankLimit) highRankCost += volumeBound(polynomial, rank, 8n, 2n ** BigInt(rank) * factorial, grid, upper);
  }
  return { bareInertCost, inertCost, highRankCost };
}

const { inertCost, highRankCost } = reverseCosts(400, 10, 150, 5);
const reverse = ceilDiv(500n * (inertCost + highRankCost), 499n);
if (100n * reverse >= 250n * scale) throw Error('Reverse subtraction exceeds its cap');
console.log({
  scale: scale.toString(),
  lower: lower.toString(),
  inertCost: inertCost.toString(),
  highRankCost: highRankCost.toString(),
  reverse: reverse.toString(),
});

// Conditional rank four. Here the reversed linear sieve would need level x^.575.
let multiplierRankFour = scale;
for (let lo = 400n; lo < 490n; lo += 3n) {
  const hi = lo + 3n;
  const width = sqrtFloor(hi, 200n) + 1n - sqrtFloor(lo, 200n);
  multiplierRankFour += ceilDiv(width * aAt(hi - 200n, 200n, true), sqrtFloor(hi - 200n, 200n));
}
const bracketRankFour = aAt(49n, 20n, false)
  - ceilDiv(multiplierRankFour * (scale - aAt(851n, 720n, false)), scale);
const coefficientRankFour = 28n * scale * scale / (22n * (sqrtFloor(147n * 851n, 4000000n) + 1n));
const lowerRankFour = coefficientRankFour * bracketRankFour / scale;
const costsRankFour = reverseCosts(1000, 30, 360, 4);
const reverseRankFour = ceilDiv(500n * (costsRankFour.inertCost + costsRankFour.highRankCost), 575n);
if (100n * (lowerRankFour - reverseRankFour) <= 3n * scale) throw Error('Conditional rank four is too close');
console.log({
  scale: scale.toString(),
  lowerRankFour: lowerRankFour.toString(),
  inertCostRankFour: costsRankFour.inertCost.toString(),
  highRankCostRankFour: costsRankFour.highRankCost.toString(),
  reverseRankFour: reverseRankFour.toString(),
});

// The improved forward rank-four lower bound uses Buchstab subtractions.
// Both tables are normalized by 2 sqrt(exp(gamma)/pi).
const mesh = 500;
const last = 20 * mesh;
const fLo = Array(last + 1).fill(0n), fHi = Array(last + 1).fill(0n);
const FLo = Array(last + 1).fill(0n), FHi = Array(last + 1).fill(0n);
const root = Array.from({ length: last + 1 }, (_, i) => sqrtFloor(BigInt(i), BigInt(mesh)));
let sqrtFLo = scale, sqrtFHi = scale, sqrtfLo = 0n, sqrtfHi = 0n;
for (let j = 1; j <= last; j++) {
  const widthLo = root[j] - root[j - 1] - 1n;
  const widthHi = root[j] - root[j - 1] + 1n;
  if (j > 2 * mesh) {
    sqrtFLo += widthLo * fLo[j - mesh - 1] / scale;
    sqrtFHi += ceilDiv(widthHi * fHi[j - mesh], scale);
  }
  FLo[j] = sqrtFLo * scale / (root[j] + 1n);
  FHi[j] = ceilDiv(sqrtFHi * scale, root[j]);

  if (j > 3 * mesh) {
    sqrtfLo += widthLo * FLo[j - mesh] / scale;
    sqrtfHi += ceilDiv(widthHi * FHi[j - mesh - 1], scale);
  } else if (j > mesh) {
    sqrtfLo = aAt(BigInt(j), BigInt(mesh), false);
    sqrtfHi = aAt(BigInt(j), BigInt(mesh), true);
  }
  fLo[j] = sqrtfLo * scale / (root[j] + 1n);
  fHi[j] = ceilDiv(sqrtfHi * scale, root[j]);
}

const exponentScale = 100000n;
function depth(level, cutoff) {
  return Math.min(last, Math.floor(level * mesh / cutoff));
}

const forwardLevel = 49950;

function initialLower(splitCutoff, inertCutoff) {
  let best = 0n;
  for (let splitLevel = 50; splitLevel < forwardLevel; splitLevel += 50) {
    const j = depth(splitLevel, splitCutoff);
    const k = depth(forwardLevel - splitLevel, inertCutoff);
    if (j === 0 || k === 0) continue;
    const bracket = fLo[j] * FHi[k] + fLo[k] * FHi[j] - FHi[j] * FHi[k];
    if (best < bracket) best = bracket;
  }
  const nominalRoot = sqrtFloor(BigInt(splitCutoff) * BigInt(inertCutoff), exponentScale ** 2n) + 1n;
  return 4n * 113n * best / (355n * nominalRoot);
}

function chargeBand(start, end, fixedCutoff) {
  const fixedRoot = sqrtFloor(BigInt(fixedCutoff), exponentScale);
  const upperCoefficient = ceilDiv(4n * 106n * scale * scale, 333n * fixedRoot);
  let sum = 0n;
  for (let lo = start; lo < end; lo += 25) {
    const hi = Math.min(end, lo + 25);
    const available = forwardLevel - hi;
    let best = 10n ** 50n;
    for (let variableLevel = 50; variableLevel < available; variableLevel += 50) {
      const j = depth(variableLevel, hi);
      const k = depth(available - variableLevel, fixedCutoff);
      if (j === 0 || k === 0) continue;
      const price = FHi[j] * FHi[k];
      if (price < best) best = price;
    }
    const inverseLo = ceilDiv(scale * scale, sqrtFloor(BigInt(lo), exponentScale));
    const inverseHi = scale * scale / (sqrtFloor(BigInt(hi), exponentScale) + 1n);
    sum += ceilDiv(upperCoefficient * best * (inverseLo - inverseHi), scale ** 3n);
  }
  return sum;
}

const initial = initialLower(1850, 10000);
const splitBuchstab = chargeBand(1850, 2800, 11000);
const inertBuchstab = chargeBand(10000, 11000, 1850) + chargeBand(11000, 36900, 2800);
const costsP4 = reverseCosts(1000, 28, 369, 4);
const reverseP4 = ceilDiv(500n * (costsP4.highRankCost + costsP4.inertCost), 540n);
const reverseBV = ceilDiv(500n * (costsP4.highRankCost + costsP4.inertCost), 499n);
console.log({
  scale: scale.toString(),
  initial: initial.toString(),
  splitBuchstab: splitBuchstab.toString(),
  inertBuchstab: inertBuchstab.toString(),
  reverseP4: reverseP4.toString(),
  conditionalRankFour: (initial - splitBuchstab - inertBuchstab - reverseP4).toString(),
  comparisonAtHalfLevel: (initial - splitBuchstab - inertBuchstab - reverseBV).toString(),
});
if (1000n * (initial - splitBuchstab - inertBuchstab - reverseP4) <= 15n * scale) {
  throw Error('Buchstab rank-four comparison has insufficient margin at .540');
}

// Optimistic comparison in which bare two-inert terms stay at .499 and all
// other colors get .560. This does not assert that distribution estimate.
const mixedReverse = ceilDiv(500n * costsP4.bareInertCost, 499n)
  + ceilDiv(500n * (costsP4.highRankCost + costsP4.inertCost - costsP4.bareInertCost), 560n);
if (mixedReverse + splitBuchstab + inertBuchstab >= initial) throw Error('Mixed level does not suffice');

// Even ignoring losses from admissible high moduli, Maynard's Prop. 5.3
// cannot lower this particular subtraction enough. Price all boxes at the
// fictitious full level 9/17, then restore the certified difference on E2.
const lowerCosts = reverseCosts(4000, 112, 1476, 4, false);
let lostSaving = 0n;
for (let lo = 369n; lo < 500n; lo++) {
  const hi = lo + 1n;
  const ceilings = [ceilDiv(9n * scale, 17n), ceilDiv((800n + hi) * scale, 2400n),
    ceilDiv((2800n - lo) * scale, 4400n)];
  const least = ceilings.reduce((a, b) => a < b ? a : b);
  const levelCeiling = least > scale / 2n ? least : scale / 2n;
  const reciprocalDifference = scale * scale / levelCeiling - ceilDiv(17n * scale, 9n);
  if (reciprocalDifference > 0n) lostSaving += 1000n * reciprocalDifference / (hi * (1000n - hi));
}
const idealMaynardPrice = 17n * (lowerCosts.highRankCost + lowerCosts.inertCost) / 18n + lostSaving;
if (idealMaynardPrice + splitBuchstab + inertBuchstab <= initial) throw Error('Need a stronger ceiling comparison');
console.log({
  scale: scale.toString(),
  mixedReverse: mixedReverse.toString(),
  bareInertCost: costsP4.bareInertCost.toString(),
  lostSaving: lostSaving.toString(),
  idealMaynardPrice: idealMaynardPrice.toString(),
});

// Independent P3 comparison using the mixed Selberg denominator in Astra's
// P4 certificate, rather than a product of half-dimensional upper sieves.
const denominatorMesh = 10000;
const denominatorCache = new Map();
function splitDenominator(start) {
  if (denominatorCache.has(start)) return denominatorCache.get(start);
  const lo = Array(3000).fill(scale);
  const hi = Array(3000).fill(scale);
  for (let i = start; i < lo.length - 1; i++) {
    const denominator = 2n * BigInt(i) * BigInt(i + 1);
    lo[i + 1] = lo[i] - ceilDiv(BigInt(i + 1 - start) * hi[i + 1 - start], denominator);
    hi[i + 1] = hi[i] - BigInt(i - start) * lo[i - start] / denominator;
  }
  denominatorCache.set(start, lo);
  return lo;
}

function chargeJointBand(start, end, fixed) {
  let cost = 0n;
  for (let left = start; left < end; left += 25) {
    const right = Math.min(end, left + 25);
    const radius = Math.floor((forwardLevel - right) * denominatorMesh / (2 * Number(exponentScale)));
    const smaller = Math.floor(Math.min(fixed, left) * denominatorMesh / Number(exponentScale));
    const larger = Math.floor(Math.max(fixed, left) * denominatorMesh / Number(exponentScale));
    let bound = BigInt(radius) * splitDenominator(smaller)[radius] / BigInt(denominatorMesh);
    if (radius > larger) {
      const log = logAt(ceilDiv(scale * BigInt(radius), BigInt(larger)), true);
      const subtraction = BigInt(radius) * log - BigInt(radius - larger) * scale;
      bound -= ceilDiv(subtraction, 2n * BigInt(denominatorMesh));
    }
    if (bound <= 0n) throw Error('Nonpositive mixed Selberg denominator');
    const label = logAt(ceilDiv(scale * BigInt(right), BigInt(left)), true);
    cost += ceilDiv(scale * label, 2n * bound);
  }
  return cost;
}

const baseP3 = initialLower(5600, 11000);
const markedP3 = chargeJointBand(5600, 6000, 11000) + chargeJointBand(11000, 30700, 6000);
const costsP3 = reverseCosts(2000, 120, 614, 3);
const debitP3 = ceilDiv(500n * (costsP3.inertCost + costsP3.highRankCost), 750n);
const debitP3BV = ceilDiv(5000n * (costsP3.inertCost + costsP3.highRankCost), 4998n);
console.log({
  scale: scale.toString(),
  baseP3: baseP3.toString(),
  markedP3: markedP3.toString(),
  level750DebitP3: debitP3.toString(),
  level750NetP3: (baseP3 - markedP3 - debitP3).toString(),
  comparisonAtHalfLevelP3: (baseP3 - markedP3 - debitP3BV).toString(),
});
