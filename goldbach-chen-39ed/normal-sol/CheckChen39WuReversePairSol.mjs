// Rational lower sums for Wu's true reverse savings in S7-S10 and S13-S14.
const EXP = 1000000n;
const UNIT = 1000000000000000n;
// Bounds independently checked in Chen39InteriorExcisionCertificate.py.
const GAMMA_LO = 1781072417500000n;
const GAMMA_HI = 1781072418500000n;
const SLOT_RESERVE = 3000n;
const EPS = 150n;
const RESERVE = 100n;
const A = 72000n;
const B = 116000n;
const Y1 = 324830n;
const Y2 = 256000n;
const CUT = 327990n;
const HALF_LEVEL = 499980n;

const min = (...values) => values.reduce((a, b) => a < b ? a : b);
const max = (...values) => values.reduce((a, b) => a > b ? a : b);
const ceilRatio = (a, b) => (a + b - 1n) / b;

function logBound(numerator, denominator, upper) {
  const divide = upper ? ceilRatio : (a, b) => a / b;
  const ratio = divide((numerator - denominator) * UNIT, numerator + denominator);
  const square = divide(ratio * ratio, UNIT);
  let power = ratio;
  let sum = 0n;
  for (let k = 1n; k < 32n; k += 2n) {
    sum += divide(2n * power, k);
    power = divide(power * square, UNIT);
  }
  if (upper) sum += ceilRatio(2n * power * UNIT, 33n * (UNIT - square));
  return sum;
}

function linearUpper(kappa, rough) {
  if (kappa <= 3n * rough) return ceilRatio(2n * GAMMA_HI * rough, kappa);
  if (kappa > 5n * rough) throw new Error("linear parameter exceeds five");
  // Right endpoint sum for log(u)/(1+u), increasing on [1,3].
  const cells = 800n;
  const last = kappa - 3n * rough;
  const denominator = cells * rough;
  let integral = 0n;
  for (let i = 1n; i <= cells; ++i) {
    const numerator = denominator + i * last;
    integral += ceilRatio(last * logBound(numerator, denominator, true),
                         numerator + denominator);
  }
  return ceilRatio(2n * GAMMA_HI * rough * (UNIT + integral), UNIT * kappa);
}

function reverseLevel(kappa, low, high) {
  const level = min(
    506000n,
    EXP - high - RESERVE,
    (3n * low - 3n * RESERVE) / 2n,
    (8n * EXP + 3n * low - 22n * kappa - 12n * EPS - RESERVE) / 17n,
    (16n * EXP + 5n * low - 40n * kappa - 24n * EPS - RESERVE) / 34n,
    (8n * EXP - 22n * kappa - 12n * SLOT_RESERVE - 9n * high - RESERVE) / 5n,
    (16n * EXP - 40n * kappa - 24n * SLOT_RESERVE - 19n * high - RESERVE) / 10n
  );
  const r = max(level - low + EPS, SLOT_RESERVE);
  if (5n * kappa + 2n * r >= HALF_LEVEL - RESERVE ||
      2n * r + 3n * (kappa + high) >= 2n * (EXP - RESERVE)) return 0n;
  return level;
}

function angularMass(zLow, zHigh, xLow, xHigh) {
  const left = max(xLow, EXP - 2n * zLow);
  const right = min(xHigh, (EXP - zHigh) / 2n);
  if (right <= left) return 0n;
  const rest = EXP - zLow;
  const log = logBound(right * (rest - left), left * (rest - right), false);
  const reciprocal = zLow <= EXP / 2n && EXP / 2n <= zHigh
    ? EXP * EXP / 4n
    : max(zLow * (EXP - zLow), zHigh * (EXP - zHigh));
  return log * EXP * (zHigh - zLow) / reciprocal;
}

function tripleSaving(rough) {
  const choices = [];
  for (let kappa = 26000n; kappa <= 40000n; kappa += 500n) {
    if (kappa >= 3n * rough && kappa <= 5n * rough) {
      choices.push([kappa, linearUpper(kappa, rough)]);
    }
  }
  const ordinary = UNIT * EXP / (HALF_LEVEL - 2n * rough);
  let total = 0n;
  let boxes = 0;
  const step = 250n;
  for (let lo = 400000n; lo < 600000n; lo += step) {
    const hi = lo + step;
    const nuLow = min(lo, EXP - hi);
    const nuHigh = min(hi, EXP - lo, EXP / 2n);
    let gain = 0n;
    for (const [kappa, upper] of choices) {
      const level = reverseLevel(kappa, nuLow, nuHigh);
      if (level > 0n) {
        gain = max(gain, ordinary - ceilRatio(upper * EXP, level));
      }
    }
    if (!gain) continue;
    const cost7 = 2n * angularMass(lo, hi, Y1, EXP);
    const cost8 = 2n * angularMass(lo, hi, Y2, EXP);
    const cost9 = angularMass(lo, hi, A, min(Y1, EXP - hi - Y1));
    const cost10 = angularMass(lo, hi, B, min(Y2, EXP - hi - Y2));
    const exactSubregion = cost7 + cost8 + cost9 + cost10;
    if (exactSubregion) ++boxes;
    total += gain * exactSubregion / UNIT;
  }
  const lower = 2n * GAMMA_LO * A * total / (4n * UNIT * EXP);
  return { lower, boxes };
}

function fourLabelAngle() {
  const step = 40n;
  let angle = 0n;
  for (let lo = A; lo < B; lo += step) {
    const hi = lo + step;
    const shortLog = logBound(lo, A, false);
    const longLog = logBound(B, hi, false);
    angle += shortLog * longLog ** 2n * step * EXP /
      (2n * UNIT ** 2n * hi ** 2n);
    const first = max(0n, EXP * (lo * UNIT - A * (UNIT + logBound(lo, A, true))) /
      (A * lo));
    const last = logBound(CUT - hi, B, false);
    angle += first * last * step / (UNIT * hi);
  }
  return angle;
}

function buchstabCap() {
  const grid = 50000;
  const last = grid * 479 / 100;
  const upper = new BigUint64Array(last + 1);
  const scale = 1000000000000n;
  upper.fill(scale, grid, 2 * grid + 1);
  for (let i = 2 * grid + 1; i <= last; ++i) {
    upper[i] = upper[i - 1] + ceilRatio(upper[i - grid], BigInt(i - grid - 1));
    if (i > grid * 379 / 100 &&
        upper[i] * BigInt(grid) * 10000n > 5616n * scale * BigInt(i - 1)) {
      throw new Error("Buchstab cap fails on a cell of [3.79,4.79]");
    }
  }
  if ((EXP - CUT - 2n * B) * 100n <= 379n * B) {
    throw new Error("a four-label box falls below the cap's domain");
  }
}

buchstabCap();
const fourAngle = fourLabelAngle();
for (const rough of [8000n, 8400n, 8600n, 8800n, 9000n, 9200n, 10000n]) {
  const { lower, boxes } = tripleSaving(rough);
  const four = 2n * GAMMA_LO * A * fourAngle * (40000n - 7n * 5616n) /
    (4n * UNIT * (HALF_LEVEL - 2n * rough) * 70000n);
  console.log(JSON.stringify({
    rough: rough.toString(),
    tripleUnits: lower.toString(),
    fourUnits: four.toString(),
    combinedUnits: (lower + four).toString(),
    boxes
  }));
}
