// Outward angular prices for the rank-nine half-divisor weight at c=.0084.
const buchGrid = 128;
const angularGrid = 10_000;
const rough = 84;
const step = 32;
const scale = 10n ** 76n;
const outputScale = 10n ** 12n;
const degrees = [0, 2, 4, 6, 8];
const polynomial = [0n, -19n, 196n, -470n, 315n];
const polynomialScale = 1000n;
const square = Array(9).fill(0n);
for (let i = 0; i < polynomial.length; i++) {
  for (let j = 0; j < polynomial.length; j++) square[i + j] += polynomial[i] * polynomial[j];
}
const evenCoefficients = degrees.map((degree) => square[degree] - (square[degree - 1] ?? 0n));
const polynomialDenominator = polynomialScale ** 2n;
if (evenCoefficients.reduce((a, b) => a + b, 0n) !== polynomialDenominator) {
  throw new Error("The even polynomial must be one at the unit divisor.");
}
const factorial = [1n];
for (let n = 1; n <= 8; n++) factorial.push(factorial[n - 1] * BigInt(n));

const ceilDiv = (p, q) => (p + q - 1n) / q;
const ceilSmall = (p, q) => Math.floor((p + q - 1) / q);
const choose = (n, k) => {
  let answer = 1n;
  for (let i = 1; i <= k; i++) answer = answer * BigInt(n + 1 - i) / BigInt(i);
  return answer;
};
const angularLimit = ceilSmall(angularGrid * buchGrid, rough);
const spernerFactor = (rank, degree) => {
  const other = rank - degree - 1;
  return 2n ** BigInt(degree) * factorial[degree] * choose(other, Math.floor(other / 2));
};

function weightedAngle(rank, degree, remainder) {
  const others = degree - 1;
  const remainingRank = rank - degree;
  const base = factorial[others] ** 2n * BigInt(angularGrid) ** BigInt(others);
  const lastY = ceilSmall(angularGrid - others * rough, remainingRank + 1);
  let total = 0n;
  for (let y = rough; y < lastY; y += step) {
    const yHigh = Math.min(y + step, lastY);
    const sumTop = Math.min(others * yHigh, angularGrid - (remainingRank + 1) * y);
    const width = yHigh - rough;
    const volume = (s) => {
      let value = 0n;
      for (let j = 0; j <= others; j++) {
        const shift = Math.max(0, s - others * rough - j * width);
        const sign = j % 2 === 0 ? 1n : -1n;
        value += sign * choose(others, j) * BigInt(shift) ** BigInt(others);
      }
      return value;
    };
    let previousVolume = 0n;
    for (let lo = others * rough; lo < sumTop; lo += step) {
      const hi = Math.min(lo + step, sumTop);
      const upperVolume = volume(hi);
      const slab = upperVolume - previousVolume;
      if (slab < 0n) throw new Error("The exact slab volume must be nonnegative.");
      previousVolume = upperVolume;
      const u = Math.min(angularLimit, ceilSmall((angularGrid - lo - y) * buchGrid, y));
      const lowerRemainder = Math.max(angularGrid - hi - yHigh, remainingRank * y);
      const numerator = BigInt(yHigh - y) * slab * remainder[u];
      total += ceilDiv(numerator, base * BigInt(lowerRemainder));
    }
  }
  return total * spernerFactor(rank, degree);
}

function negativeAngle() {
  const coarse = degrees.map(() => new Map());
  const tight = degrees.map(() => new Map());
  let previous = Array(angularLimit + 1).fill(0n);
  previous.fill(scale, buchGrid);
  for (let rank = 2; rank <= Math.floor(angularLimit / buchGrid); rank++) {
    const next = Array(angularLimit + 1).fill(0n);
    for (let i = rank * buchGrid + 1; i <= angularLimit; i++) {
      const divisor = BigInt(i - buchGrid - 1);
      next[i] = next[i - 1] + ceilDiv(previous[i - buchGrid], divisor);
    }
    for (let i = 0; i < degrees.length; i++) {
      const degree = degrees[i];
      if (rank % 2 === 1 && rank >= degree + 3) {
        const divisor = BigInt(rank) ** BigInt(degree);
        coarse[i].set(rank, ceilDiv(next[angularLimit] * spernerFactor(rank, degree), divisor));
      }
      const totalRank = rank + degree;
      if (degree > 0 && rank >= 3 && totalRank % 2 === 1 && totalRank <= 23) {
        tight[i].set(totalRank, weightedAngle(totalRank, degree, next));
      }
    }
    previous = next;
  }

  let weighted = 0n;
  for (let i = 0; i < degrees.length; i++) {
    let sum = 0n;
    for (const [rank, bound] of coarse[i]) {
      const improvement = tight[i].get(rank);
      sum += improvement !== undefined && improvement < bound ? improvement : bound;
    }
    weighted += evenCoefficients[i] * sum;
    if (degrees[i] === 8) {
      console.log("absolute degree-eight odd rank-eleven angle", ceilDiv(tight[i].get(11) * outputScale, scale).toString());
    }
  }
  return ceilDiv(weighted, polynomialDenominator);
}

function negativeWeightPrice() {
  const grid = 100_000;
  const exponentScale = BigInt(2 * grid);
  const mainRough = 14_400n;
  const centerRough = 1_680n;
  const eulerNumerator = 3_562_144_837n;
  const eulerDenominator = 2_000_000_000n;
  const positive = (x) => x > 0n ? x : 0n;
  let price = 0n;
  for (const [first, last, weightDenominator] of [[11600, 25600, 2], [25600, 32483, 4]]) {
    for (let lower = first; lower < last; lower += 20) {
      const upper = Math.min(lower + 20, last);
      const radius = BigInt(49_998 - upper);
      const area = 3n * mainRough * radius ** 2n - positive(radius - mainRough) ** 3n
                 + positive(radius - 2n * mainRough) ** 3n;
      const numerator = scale * BigInt(upper - lower) * eulerNumerator ** 2n
                      * 6n * mainRough ** 2n * centerRough;
      const denominator = BigInt(weightDenominator * lower) * area * eulerDenominator ** 2n;
      price += ceilDiv(numerator, denominator);
    }
  }
  if (exponentScale * 84n !== centerRough * BigInt(angularGrid)) throw new Error("Bad center cutoff.");
  return price;
}

function thinCorrection(inverseRate) {
  const grid = 50_000;
  const gridInt = BigInt(grid);
  const first = 420;
  const width = 50;
  const units = 10n ** 17n;
  if (first * angularGrid !== rough * grid) throw new Error("The thin label cut changed.");

  const harmonic = [];
  for (let lo = first; lo < grid / 2; lo += width) {
    const hi = Math.min(grid / 2, lo + width);
    // The trapezoid overestimates the integral of the convex function 1/x.
    harmonic.push(ceilDiv(units * BigInt(hi - lo) * BigInt(hi + lo), 2n * BigInt(hi) * BigInt(lo)));
  }

  function thinNumerator(sLo, sHi) {
    const zLo = BigInt(grid - 2 * sHi);
    const length = BigInt(2 * (sHi - sLo));
    let polynomialUpper = 0n;
    for (let i = 0; i < polynomial.length; i++) {
      let coefficient = 0n;
      for (let j = i; j < polynomial.length; j++) {
        coefficient += polynomial[j] * choose(j, i) * zLo ** BigInt(j - i) * gridInt ** BigInt(4 - j);
      }
      polynomialUpper += (coefficient >= 0n ? coefficient : -coefficient) * length ** BigInt(i);
    }
    return (gridInt - zLo) * polynomialUpper ** 2n;
  }

  const thinDenominator = gridInt * (polynomialScale * gridInt ** 4n) ** 2n;
  let thin = 0n;
  let previous = [units];
  for (let order = 1; order * first < grid / 2; order++) {
    const top = Math.floor((grid / 2 - order * first) / width);
    const next = Array(top + 1).fill(0n);
    for (let p = 0; p < previous.length && p <= top; p++) {
      for (let q = 0; q < harmonic.length && p + q <= top; q++) next[p + q] += previous[p] * harmonic[q];
    }
    for (let i = 0; i <= top; i++) {
      next[i] = ceilDiv(next[i], BigInt(order) * units);
      if (order % 2 === 1) continue;
      const sLo = order * first + i * width;
      const sHi = Math.min(grid / 2, sLo + order * width);
      if (sLo < sHi) thin += ceilDiv(next[i] * thinNumerator(sLo, sHi), thinDenominator);
    }
    previous = next;
  }
  return ceilDiv(thin * 4n * gridInt * inverseRate, units * 7n * BigInt(first));
}

const negative = ceilDiv(negativeAngle() * negativeWeightPrice() * outputScale, scale ** 2n);
const inverseRate = 61_410_557_492n;
const thin = thinCorrection(inverseRate);
console.log("negative correction, units 10^-12:", negative.toString());
console.log("thin correction, units 10^-12:", thin.toString());
console.log("total correction, units 10^-12:", (negative + thin).toString());
if (negative + thin >= 246_000_000n) throw new Error("The common rate must stay below .000246.");
