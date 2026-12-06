// Directed integer upper bounds for two eleven-factor regions.
// The grid spacing is 1/1000 in the prime-log coordinates.

const denominator = 1000;
const minimumCell = 5;
const prefixCap = 170;
const secondCut = 312;
const scale = 1n << 80n;

const roundUp = (numerator, divisor) => (numerator + divisor - 1n) / divisor;

// Convex trapezoid majorant of the reciprocal measure on one cell.
const cellMass = Array.from({ length: prefixCap + 1 }, (_, index) =>
  index < minimumCell ? 0n : roundUp(scale * BigInt(2 * index + 1), BigInt(2 * index * (index + 1))),
);

function orderedPrefixCells(length) {
  let mass = new Array(prefixCap + 1).fill(0n);
  mass[0] = scale;
  for (let size = 1; size <= length; size++) {
    const next = new Array(prefixCap + 1).fill(0n);
    for (let sum = (size - 1) * minimumCell; sum <= prefixCap - minimumCell; sum++) {
      if (mass[sum] === 0n) continue;
      for (let index = minimumCell; index <= prefixCap - sum; index++) {
        next[sum + index] += roundUp(mass[sum] * cellMass[index], scale);
      }
    }
    mass = next;
  }
  return mass;
}

function factorial(value) {
  let result = 1n;
  for (let number = 2; number <= value; number++) result *= BigInt(number);
  return result;
}

// The ten-prefix integrals are symmetric. The last coordinate exceeds .830.
const tenCells = orderedPrefixCells(10);
const largeMaximum = tenCells.reduce((sum, mass) =>
  sum + roundUp(mass * BigInt(denominator), 830n * factorial(10)), 0n);

// Fix the first nine coordinates. The two remaining exponents sum to U.
// Integrate w from .312 to U/2, bounding 1/[w(U-w)] by its first value.
// The resulting bound (U/2-.312)/[.312(U-.312)] increases with U.
const nineCells = orderedPrefixCells(9);
const topPair = nineCells.reduce((sum, mass, cell) => {
  const upperU = denominator - cell;
  return sum + roundUp(
    mass * BigInt(denominator * (upperU - 2 * secondCut)),
    BigInt(2 * secondCut * (upperU - secondCut)) * factorial(9),
  );
}, 0n);

// On the old right stock the largest exponent is at most .850.
// A possible cell for the remaining ten must meet S >= .150.
const rightLargeMaximum = tenCells.reduce((sum, mass, cell) =>
  cell + 10 < 150 ? sum : sum + roundUp(mass * 1000n, 830n * factorial(10)), 0n);

// When the whole cell has the top pair sum > .840, the old right stock
// restricts the second exponent to <= .330. The lower end of U then gives
// the largest possible 1/[.312(U-.312)].
const rightTopPair = nineCells.reduce((sum, mass, cell) => {
  const upperU = denominator - cell;
  const lowerU = upperU - 9;
  if (lowerU > 840) {
    return sum + roundUp(
      mass * BigInt(denominator * (330 - secondCut)),
      BigInt(secondCut * (lowerU - secondCut)) * factorial(9),
    );
  }
  return sum + roundUp(
    mass * BigInt(denominator * (upperU - 2 * secondCut)),
    BigInt(2 * secondCut * (upperU - secondCut)) * factorial(9),
  );
}, 0n);

if (largeMaximum * 100000n >= 57n * scale) throw new Error("Maximum region exceeds .00057");
if (topPair * 100000n >= 247n * scale) throw new Error("Pair region exceeds .00247");
if (13n * (largeMaximum + topPair) * 2500n >= 100n * scale) {
  throw new Error("Deleted mass exceeds .00040 after the .13 sieve multiplier");
}
if (rightLargeMaximum * 1000000n >= 431n * scale) throw new Error("Right maximum region exceeds .000431");
if (rightTopPair * 1000000n >= 1387n * scale) throw new Error("Right pair region exceeds .001387");
if (13n * (rightLargeMaximum + rightTopPair) * 100000n >= 2400n * scale) {
  throw new Error("Right deletion exceeds .00024 after the .13 sieve multiplier");
}

for (const [label, bound] of Object.entries({ largeMaximum, topPair, rightLargeMaximum, rightTopPair })) {
  console.log(`${label}: ${bound}/${scale}`);
}
console.log("Common density loss < .00040.");
console.log("Loss in the old right stock < .00024.");
