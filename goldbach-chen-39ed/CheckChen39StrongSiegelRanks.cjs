'use strict';

const scale = 10n ** 24n;
const terms = 1024;

function fraction(numerator, denominator = 1n) {
  return { numerator: BigInt(numerator), denominator: BigInt(denominator) };
}

function add(a, b) {
  return fraction(
    a.numerator * b.denominator + b.numerator * a.denominator,
    a.denominator * b.denominator,
  );
}

function subtract(a, b) {
  return add(a, fraction(-b.numerator, b.denominator));
}

function multiply(a, b) {
  return fraction(a.numerator * b.numerator, a.denominator * b.denominator);
}

function divide(a, b) {
  return fraction(a.numerator * b.denominator, a.denominator * b.numerator);
}

function ceilDiv(numerator, denominator) {
  return (numerator + denominator - 1n) / denominator;
}

function logBounds(value, termCount = terms) {
  const { numerator, denominator } = value;
  if (numerator < denominator || denominator <= 0n) {
    throw new Error('This certificate uses logarithms of ratios at least one.');
  }

  const difference = numerator - denominator;
  const sum = numerator + denominator;
  const stepNumerator = difference * difference;
  const stepDenominator = sum * sum;
  let lowerPower = difference * scale / sum;
  let upperPower = ceilDiv(difference * scale, sum);
  let lower = 0n;
  let upper = 0n;

  // log(value) = 2 * atanh((value - 1) / (value + 1)).
  for (let index = 0; index < termCount; index += 1) {
    const odd = BigInt(2 * index + 1);
    lower += 2n * lowerPower / odd;
    upper += ceilDiv(2n * upperPower, odd);
    lowerPower = lowerPower * stepNumerator / stepDenominator;
    upperPower = ceilDiv(upperPower * stepNumerator, stepDenominator);
  }

  const firstOmitted = BigInt(2 * termCount + 1);
  upper += ceilDiv(
    2n * upperPower * stepDenominator,
    firstOmitted * (stepDenominator - stepNumerator),
  );
  return { lower: fraction(lower, scale), upper: fraction(upper, scale) };
}

function integralUpper(sieveLevel, cutoff, markerEnd) {
  const one = fraction(1);
  const low = divide(cutoff, sieveLevel);
  const high = divide(markerEnd, sieveLevel);
  const other = subtract(one, high);
  const firstLog = logBounds(divide(high, low)).upper;
  const secondLog = logBounds(divide(subtract(one, low), other)).lower;
  return subtract(multiply(high, firstLog), multiply(other, secondLog));
}

function certify(label, margin, expectedMilli) {
  if (margin.numerator * 1000n <= BigInt(expectedMilli) * margin.denominator) {
    throw new Error(label + ' failed its strict rational lower bound.');
  }
  process.stdout.write(label + ' > ' + (expectedMilli / 1000).toFixed(3) + '\n');
}

function single(markerLevel, markerEnd, rejectedRank, sieveRatio = 3) {
  const cutoff = divide(markerLevel, fraction(sieveRatio));
  const main = divide(logBounds(fraction(sieveRatio - 1)).lower, markerLevel);
  const divisor = subtract(multiply(markerEnd, fraction(rejectedRank)), fraction(1));
  return subtract(main, divide(integralUpper(markerLevel, cutoff, markerEnd), divisor));
}

function joint(markerLevel, markerEnd, rejectedRanks, totalRank = false) {
  const cutoff = divide(markerLevel, fraction(4));
  const main = divide(
    subtract(multiply(fraction(2), logBounds(fraction(9, 2)).lower), fraction(2)),
    markerLevel,
  );
  const integral = integralUpper(markerLevel, cutoff, markerEnd);
  let penalty = fraction(0);
  for (const rank of rejectedRanks) {
    const divisor = subtract(
      multiply(markerEnd, fraction(rank)),
      fraction(totalRank ? 2 : 1),
    );
    penalty = add(penalty, divide(integral, divisor));
  }
  return subtract(main, penalty);
}

function asymmetricJoint(first, second) {
  const main = subtract(multiply(fraction(2), logBounds(fraction(9, 2)).lower), fraction(2));
  let margin = main;
  for (const { level, end, rejectedRank } of [first, second]) {
    const cutoff = divide(level, fraction(4));
    const divisor = subtract(multiply(end, fraction(rejectedRank)), fraction(1));
    margin = subtract(margin, divide(multiply(level, integralUpper(level, cutoff, end)), divisor));
  }
  return margin;
}

certify('Level .130, reject V ranks >= 10', single(fraction(129, 1000), fraction(126, 1000), 10), 1634);
certify('Level .152, reject V ranks >= 8', single(fraction(151, 1000), fraction(150, 1000), 8, 4), 579);
certify('Level .152, reject ranks >= 17 and 16', joint(fraction(755, 10000), fraction(753, 10000), [17, 16]), 1814);
certify('Level .152, reject ranks >= 19 and 14', asymmetricJoint(
  { level: fraction(644, 10000), end: fraction(642, 10000), rejectedRank: 19 },
  { level: fraction(875, 10000), end: fraction(873, 10000), rejectedRank: 14 },
), 70);
certify('Level .160, reject V ranks >= 8', single(fraction(159, 1000), fraction(155, 1000), 8), 344);
certify('Level .160, separate rank thresholds', joint(fraction(79, 1000), fraction(785, 10000), [17, 16]), 3514);
certify('Level .164, separate rank thresholds', joint(fraction(815, 10000), fraction(81, 1000), [15, 16]), 1592);
certify('Level .164, combined rank threshold', joint(fraction(815, 10000), fraction(8, 100), [29, 29], true), 4405);

// Bounds on the common multiplier 2 exp(gamma) from H_N - log(N).
const eulerLower = fraction(71, 20);
const eulerUpper = fraction(143, 40);
let harmonicLower = 0n;
let harmonicUpper = 0n;
for (let n = 1n; n <= 1000n; n++) {
  harmonicLower += scale / n;
  harmonicUpper += ceilDiv(scale, n);
}
const ln10 = logBounds(fraction(10), 160);
const gammaLower = harmonicLower - 3n * ln10.upper.numerator - scale / 1000n;
const gammaUpper = harmonicUpper - 3n * ln10.lower.numerator;
if (gammaLower <= logBounds(divide(eulerLower, fraction(2)), 64).upper.numerator ||
    gammaUpper >= logBounds(divide(eulerUpper, fraction(2)), 64).lower.numerator) {
  throw new Error('The rational Euler-constant bounds failed.');
}

// The integrand log(1+x)/(2+x) is increasing on [0,2].
const innerMesh = 1000n;
const innerLower = [0n];
const innerUpper = [0n];
let previous = logBounds(fraction(1), 64);
for (let j = 1n; j <= 2n * innerMesh; j++) {
  const next = logBounds(fraction(innerMesh + j, innerMesh), 64);
  innerLower.push(innerLower.at(-1) + previous.lower.numerator / (2n * innerMesh + j - 1n));
  innerUpper.push(innerUpper.at(-1) + ceilDiv(next.upper.numerator, 2n * innerMesh + j));
  previous = next;
}

// Lower bound for f(6), using the numerator at the left and denominator at the right.
let lowerIntegral = 0n;
for (let j = 0n; j < 2n * innerMesh; j++) {
  lowerIntegral += innerLower[Number(j)] / (3n * innerMesh + j + 1n);
}
const lowerAtSix = fraction(eulerLower.numerator * (logBounds(fraction(5), 64).lower.numerator + lowerIntegral),
  6n * eulerLower.denominator * scale);

function hybridMarkerCharge(t, a, b, overhead) {
  const markerMesh = 10000n;
  if (t !== 6n * a) throw new Error('The positive part needs sieve ratio 6.');
  let upper = 0n;
  for (let left = a; left < b; left++) {
    const right = left + 1n;
    const integerGap = markerMesh - right - 2n * a - overhead;
    const integerRate = ceilDiv(2n * scale * markerMesh * markerMesh, integerGap * integerGap);
    let rate = integerRate;
    if (right < t) {
      const extra = t > left + 3n * a ? t - left - 3n * a : 0n;
      const innerEnd = ceilDiv(extra * innerMesh, a);
      const directionalRate = ceilDiv(eulerUpper.numerator * a * (scale + innerUpper[Number(innerEnd)]),
        eulerUpper.denominator * (t - right));
      if (directionalRate < rate) rate = directionalRate;
    }
    // The marker weight (b-gamma)/gamma is decreasing.
    upper += ceilDiv(rate * (b - left), left * (6n * b - markerMesh));
  }
  return fraction(upper, scale);
}

certify('Near level .152 with signed integer upper, reject V ranks >= 6',
  subtract(lowerAtSix, hybridMarkerCharge(1518n, 253n, 3260n, 180n)), 25);
certify('Far level .164 with signed integer upper, reject V ranks >= 6',
  subtract(lowerAtSix, hybridMarkerCharge(1638n, 273n, 3190n, 60n)), 96);
