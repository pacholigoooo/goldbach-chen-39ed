const assert = require('node:assert/strict');

// All cutoffs below are numerators on this common logarithmic grid.
const grid = 2500;
const bottom = 21;
const maxRank = 9;
const weightScale = 100_000_000n;
const outputScale = 1_000_000_000_000_000n;

const weights = Array.from({ length: grid }, (_, cell) => {
  if (cell < bottom) return 0n;
  return (weightScale + BigInt(cell - 1)) / BigInt(cell);
});
const totalWeight = weights.reduce((sum, weight) => sum + weight, 0n);
const digits = (totalWeight ** BigInt(maxRank)).toString(16).length;

const factorial = [1n];
const eulerian = [[1n]];
for (let rank = 1; rank <= maxRank; rank++) {
  factorial.push(BigInt(rank) * factorial[rank - 1]);
  const previous = eulerian[rank - 1];
  eulerian.push(Array.from({ length: rank }, (_, k) => (
    BigInt(k + 1) * (previous[k] ?? 0n) + BigInt(rank - k) * (previous[k - 1] ?? 0n)
  )));
}

// Coefficients fit into consecutive base-16 packets without any carries.
function packedBand(first, last) {
  if (last <= first) return 0n;
  const packets = Array.from({ length: last }, (_, i) => {
    const cell = last - i - 1;
    const weight = cell >= first ? weights[cell] : 0n;
    return weight.toString(16).padStart(digits, '0');
  });
  return BigInt(`0x${packets.join('')}`);
}

// Coefficients for at most limit short coordinates among degree coordinates.
function shortCountBand(last, degree, shortCutoff, limit) {
  const small = packedBand(bottom, Math.min(last, shortCutoff));
  const large = packedBand(shortCutoff, last);
  let polynomial = 0n;
  for (let count = 0; count <= Math.min(limit, degree); count++) {
    const choices = factorial[degree] / (factorial[count] * factorial[degree - count]);
    polynomial += choices * small ** BigInt(count) * large ** BigInt(degree - count);
  }
  return polynomial;
}

function sliceNumerator(polynomial, rank, fixedCell) {
  const packets = polynomial.toString(16);
  let weightedDensity = 0n;
  for (let height = 1; height < rank; height++) {
    const degree = grid - fixedCell - height;
    const end = packets.length - digits * degree;
    if (degree < 0 || end <= 0) continue;
    const packet = packets.slice(Math.max(0, end - digits), end);
    weightedDensity += BigInt(`0x${packet}`) * eulerian[rank - 1][height - 1];
  }
  return weightedDensity;
}

function angularUpper(numerator, rank) {
  const scaled = BigInt(grid) * outputScale * numerator;
  const denominator = weightScale ** BigInt(rank) * factorial[rank] * factorial[rank - 1];
  return (scaled + denominator - 1n) / denominator;
}

function shapeUpper(maximum, pair, shortCutoff, minShort) {
  const numerators = Array(maxRank + 1).fill(0n);
  const smallMaximum = packedBand(bottom, maximum);

  for (let rank = 2; rank <= maxRank; rank++) {
    if (rank * maximum < grid) continue;
    let polynomial = smallMaximum ** BigInt(rank);
    if (shortCutoff && rank === maxRank) {
      polynomial -= shortCountBand(maximum, rank, shortCutoff, minShort - 1);
    }
    numerators[rank] = sliceNumerator(polynomial, rank, 0);
  }

  // The other part has one designated largest coordinate above maximum.
  // The remaining coordinates are bounded by the upper face of its cell,
  // and by pair minus the lower face of the cell.
  const boxes = new Map();
  for (let cell = maximum; cell < pair - bottom; cell++) {
    const otherLimit = Math.min(cell + 1, pair - cell);
    if (grid > cell + 1 + (maxRank - 1) * otherLimit) continue;
    if (!boxes.has(otherLimit)) boxes.set(otherLimit, []);
    boxes.get(otherLimit).push(cell);
  }

  for (const [otherLimit, cells] of boxes) {
    const prefix = packedBand(bottom, otherLimit);
    for (let rank = 2; rank <= maxRank; rank++) {
      const feasible = cells.filter(cell => grid <= cell + 1 + (rank - 1) * otherLimit);
      if (!feasible.length) continue;
      let polynomial = prefix ** BigInt(rank - 1);
      if (shortCutoff && rank === maxRank) {
        polynomial -= shortCountBand(otherLimit, rank - 1, shortCutoff, minShort - 1);
      }
      for (const cell of feasible) {
        numerators[rank] += BigInt(rank) * weights[cell] * sliceNumerator(polynomial, rank, cell);
      }
    }
  }

  let upper = 0n;
  for (let rank = 2; rank <= maxRank; rank++) upper += angularUpper(numerators[rank], rank);
  if (shortCutoff) {
    const missing = shortCountBand(grid, maxRank, shortCutoff, minShort - 1);
    upper += angularUpper(sliceNumerator(missing, maxRank, 0), maxRank);
  }
  return upper;
}

function printDecimal(value) {
  const decimal = value.toString().padStart(16, '0');
  return `${decimal.slice(0, -15)}.${decimal.slice(-15)}`;
}

function check({ maximum, pair, shortCutoff, minShort, margin, residual }) {
  assert(!shortCutoff || shortCutoff < maximum);
  const angular = shapeUpper(maximum, pair, shortCutoff, minShort);
  const rateNumerator = 61_411n;
  const rateDenominator = 1_000_000n;
  const fee = (rateNumerator * angular + rateDenominator - 1n) / rateDenominator;
  assert(margin > fee + residual);
  console.log({
    maximum: maximum / grid,
    pair: pair / grid,
    short: shortCutoff ? `${minShort} at ${shortCutoff / grid}` : undefined,
    angular: printDecimal(angular),
    fee: printDecimal(fee),
    residual: printDecimal(margin - fee),
  });
}

const originalMargin = 85_119_669_758n;
const expandedMargin = 420_294_350_234n;
const outerRankMargin = 55_310_408_284n;

check({ maximum: 445, pair: 840, margin: originalMargin, residual: 3_400_000_000n });
check({ maximum: 485, pair: 0, margin: expandedMargin, residual: 11_000_000_000n });
check({ maximum: 475, pair: 915, margin: expandedMargin, residual: 39_000_000_000n });
check({ maximum: 455, pair: 850, shortCutoff: 200, minShort: 3,
  margin: expandedMargin, residual: 1_000_000_000n });
check({ maximum: 470, pair: 875, shortCutoff: 275, minShort: 4,
  margin: expandedMargin, residual: 1_000_000_000n });
check({ maximum: 430, pair: 840, margin: outerRankMargin, residual: 4_700_000_000n });
