// Streaming interval certificate for the forward part of Wu's four-arm weight.
// All Number values in the arithmetic tables are integers, with dividends
// below 2^52; floor/ceil division and the signed recurrence are outward.
const EXP = 1000000;
const UNIT = 2 ** 24;
const HI = 2 ** 35;
const WIDTH = Number(process.argv[3] ?? 20);
const LEVEL = 499980;
const A = 72000;
const B = 116000;
const Y1 = 324830;
const Y2 = 256000;
const CUT = 327990;
const C = Number(process.argv[2] ?? 8400);
const EULER_LO = 17810724175n;
const EULER_HI = 17810724185n;
const EULER_SCALE = 10000000000n;
const RATE = 1000000000000000n;
const EPS = 150;
const S_RESERVE = 3000;
const MARGIN = 30;
const KAPPAS = [25000, 27000, 29000, 30000, 31000, 32000, 33000,
                34000, 35000, 36000, 37000, 38000, 39000, 40000];

const floor = (n, d) => Math.floor(n / d);
const ceil = (n, d) => Math.ceil(n / d);
const ceilBig = (n, d) => (n + d - 1n) / d;
const min = Math.min;
const max = Math.max;
const AS_UNIT = BigInt(UNIT);
const asRate = (value) => BigInt(value) * RATE / AS_UNIT;

function linearTable() {
  const mesh = 10000;
  const size = 16 * mesh;
  const fLow = new Float64Array(size + 1);
  const fHigh = new Float64Array(size + 1);
  const FLo = new Float64Array(size + 1);
  const FHi = new Float64Array(size + 1);
  const lower = new Float64Array(size + 1);
  const upper = new Float64Array(size + 1);
  let aLo = HI;
  let aHi = HI;
  let bLo = 0;
  let bHi = 0;
  let factorial = 6;
  let gap = Math.ceil(4 * UNIT / 24);
  const denominator = BigInt(HI) * EULER_SCALE;
  for (let i = 1; i <= size; ++i) {
    if (i > 3 * mesh) {
      aLo += floor(fLow[i - mesh - 1], mesh);
      aHi += ceil(fHigh[i - mesh], mesh);
    }
    if (i > 2 * mesh) {
      bLo += floor(FLo[i - mesh], mesh);
      bHi += ceil(FHi[i - mesh - 1], mesh);
    }
    fLow[i] = floor(bLo * mesh, i);
    fHigh[i] = ceil(bHi * mesh, i);
    FLo[i] = floor(aLo * mesh, i);
    FHi[i] = ceil(aHi * mesh, i);
    if (i < mesh) continue;
    lower[i] = Number(BigInt(fLow[i]) * 2n * EULER_LO * AS_UNIT / denominator);
    upper[i] = Number(ceilBig(BigInt(FHi[i]) * 2n * EULER_HI * AS_UNIT, denominator));
    if (i >= 4 * mesh) {
      if (i % mesh === 0) {
        factorial *= i / mesh;
        gap = ceil(4 * UNIT, factorial);
      }
      upper[i] = min(upper[i], UNIT + gap);
      lower[i] = max(lower[i], UNIT - gap);
    }
  }
  return {mesh, size, lower, upper};
}

function dickmanTable() {
  const mesh = 20000;
  const size = 6 * mesh;
  const lower = new Float64Array(size + 1);
  const upper = new Float64Array(size + 1);
  const area = new Float64Array(size + 1);
  lower.fill(HI, 0, mesh + 1);
  upper.fill(HI, 0, mesh + 1);
  let integral = 0;
  for (let i = 1; i <= size; ++i) {
    if (i > mesh) {
      lower[i] = max(0, lower[i - 1] - ceil(upper[i - mesh - 1], i - 1));
      upper[i] = max(0, upper[i - 1] - floor(lower[i - mesh], i));
    }
    integral += lower[i];
    area[i] = floor(integral, mesh * (HI / UNIT));
  }
  return {mesh, size, upper, area};
}

function slots(kappa, d, first, second) {
  const labels = first + second;
  if (d - S_RESERVE < labels + MARGIN || d > 499700 ||
      2 * d + EXP > 2 * (EXP - MARGIN) ||
      22 * kappa + 5 * d + 12 * S_RESERVE + 4500000 > 8 * EXP - MARGIN ||
      40 * kappa + 10 * d + 24 * S_RESERVE + 9500000 > 16 * EXP - MARGIN ||
      5 * kappa + 2 * S_RESERVE > LEVEL - MARGIN ||
      max(2 * (d + EPS) + 3 * kappa + EXP / 2,
          2 * S_RESERVE + 3 * (kappa + EXP / 2)) > 2 * (EXP - MARGIN)) return false;
  const nu = max(333434, labels + MARGIN + EPS, ceil(2 * d, 3) + MARGIN,
    ceil(22 * kappa + 17 * d + 12 * EPS - 8 * EXP + MARGIN, 3),
    ceil(40 * kappa + 34 * d + 24 * EPS - 16 * EXP + MARGIN, 5),
    ceil(2 * (d + EPS) - LEVEL + 5 * kappa + MARGIN, 2));
  if (nu > 399900 || EXP - nu < kappa + d + MARGIN) return false;
  const s = min(nu - EPS, d - S_RESERVE);
  const r = d - s;
  if (s <= 4 * kappa + r) return false;
  const twiceSmooth = 3 * (EXP - nu);
  const lower = max(first + MARGIN, 3 * kappa + 4 * d - twiceSmooth + 2 * MARGIN);
  const upper = min(d - second - MARGIN,
    floor(2 * EXP + twiceSmooth - 8 * kappa - 6 * d - 2 * MARGIN, 2),
    2 * twiceSmooth - 7 * kappa - 6 * d - 4 * MARGIN);
  return lower <= upper;
}

function namedLevel(kappa, first, second) {
  let low = first + second + 3100;
  let high = 499700;
  if (!slots(kappa, low, first, second)) return 0;
  if (slots(kappa, high, first, second)) return high;
  while (high - low > 1) {
    const choice = floor(high + low, 2);
    if (slots(kappa, choice, first, second)) low = choice;
    else high = choice;
  }
  return low;
}

function tables() {
  const rows = floor(LEVEL, WIDTH) + 1;
  const leading = A / WIDTH;
  const ending = B / WIDTH;
  const linear = linearTable();
  const dickman = dickmanTable();
  const gamma = Number(ceilBig(EULER_HI * AS_UNIT, EULER_SCALE));
  const model = (s, y) => min(linear.size, floor(s * linear.mesh, y));
  const ordinarySide = Array.from({length: 11}, (_, i) => (i + 8) * C / 2);
  const side = ordinarySide.concat(KAPPAS).map((depth) => ({
    lower: linear.lower[model(depth, C)],
    upper: linear.upper[model(depth, C)],
    depth
  }));
  const slotsForTwo = KAPPAS.map((low) => namedLevel(low, Y2, B));
  const depth = side.map((choice, p) => {
    const profile = new Int32Array(rows);
    for (let k = 0; k < rows; ++k) {
      const tag = LEVEL - k * WIDTH;
      profile[k] = p < ordinarySide.length ? k * WIDTH - choice.depth :
        tag <= B + Y2 ? namedLevel(choice.depth, tag, 0) - tag : -1;
    }
    return profile;
  });
  const plainLower = new Float64Array(rows);
  const plainUpper = new Float64Array(rows);
  let lower = new Float64Array(rows);
  let upper = new Float64Array(rows);
  let nextLower = new Float64Array(rows);
  let nextUpper = new Float64Array(rows);
  const marked = new Float64Array(ending - leading);
  let baseLower;
  let baseUpper;
  for (let j = C / WIDTH; j <= ending; ++j) {
    const cut = j * WIDTH;
    const cutBig = BigInt(cut);
    const cBig = BigInt(C);
    const mean = ceil(C * UNIT, cut - WIDTH);
    const moment2 = Number(ceilBig(3n * cBig ** 2n * AS_UNIT, 4n * (cutBig - BigInt(WIDTH)) ** 2n));
    const moment3 = Number(ceilBig(15n * cBig ** 3n * AS_UNIT, 36n * (cutBig - BigInt(WIDTH)) ** 3n));
    for (let k = 0; k < rows; ++k) {
      const ix = min(dickman.size, floor(k * dickman.mesh, 2 * j));
      const area = dickman.area[ix];
      const correction = ceil(mean * ceil(dickman.upper[ix], HI / UNIT), UNIT) +
        moment2 + (ix > 0 ? ceil(moment3 * dickman.mesh, ix) : 0);
      const room = max(area - mean, ix > dickman.mesh ? area - correction : -1);
      let up = room > 0 ? ceil(gamma * UNIT, room) : Infinity;
      let lo = 0;
      for (let m = 0; m < side.length; ++m) {
        const available = depth[m][k];
        if (available < cut) continue;
        const ii = model(available, cut);
        const f = linear.lower[ii];
        const F = linear.upper[ii];
        const {lower: fSide, upper: FSide} = side[m];
        up = min(up, ceil(F * FSide, UNIT));
        lo = max(lo, floor(f * FSide + F * (fSide - FSide), UNIT));
      }
      plainUpper[k] = max(UNIT, up);
      plainLower[k] = min(UNIT, lo);
    }
    if (j === C / WIDTH) {
      upper.set(plainUpper);
      lower.set(plainLower);
      continue;
    }
    for (let k = 0; k < rows; ++k) {
      let lo = plainLower[k];
      let up = plainUpper[k];
      if (k >= j) {
        const candidateUpper = upper[k] < Infinity
          ? upper[k] + ceil(upper[k] - plainLower[k - j], j - 1) : Infinity;
        const candidateLower = plainUpper[k - j] < Infinity
          ? lower[k] + floor(lower[k] - plainUpper[k - j], j - 1) : 0;
        plainUpper[k] = min(up, max(upper[k], candidateUpper));
        plainLower[k] = max(lo, min(lower[k], candidateLower));
        up = min(up, candidateUpper);
        lo = max(lo, candidateLower);
      }
      nextUpper[k] = max(UNIT, min(up, k ? nextUpper[k - 1] : Infinity));
      nextLower[k] = min(UNIT, max(0, lo, k ? nextLower[k - 1] : 0));
    }
    if (j > leading) marked[j - leading - 1] = plainUpper[floor(LEVEL - cut, WIDTH)];
    [upper, nextUpper] = [nextUpper, upper];
    [lower, nextLower] = [nextLower, lower];
    if (j === leading) {
      baseUpper = upper.slice();
      baseLower = lower.slice();
    }
  }
  function lowerPair(tag) {
    let answer = baseLower[floor(LEVEL - tag, WIDTH)];
    for (let m = 0; m < KAPPAS.length; ++m) {
      const available = slotsForTwo[m] - tag;
      if (available < A) continue;
      const {lower: fSide, upper: FSide} = side[m + ordinarySide.length];
      const ii = model(available, A);
      answer = max(answer, floor(linear.lower[ii] * FSide +
        linear.upper[ii] * (fSide - FSide), UNIT));
    }
    return min(UNIT, answer);
  }
  return {baseUpper, baseLower, marked, lowerPair};
}

function logBound(numerator, denominator, upper) {
  const divide = upper ? ceilBig : (x, y) => x / y;
  const w = divide((numerator - denominator) * RATE, numerator + denominator);
  const square = divide(w * w, RATE);
  let power = w;
  let total = 0n;
  for (let i = 1n; i < 40n; i += 2n) {
    total += divide(2n * power, i);
    power = divide(power * square, RATE);
  }
  if (upper) total += ceilBig(2n * power * RATE, 41n * (RATE - square));
  return total;
}

function integrate(from, to, fn) {
  let sum = 0n;
  for (let lo = from; lo < to; lo += WIDTH) {
    const hi = min(to, lo + WIDTH);
    sum += fn(BigInt(lo), BigInt(hi));
  }
  return sum;
}

function score(tables) {
  const a = BigInt(A);
  const b = BigInt(B);
  const y1 = BigInt(Y1);
  const y2 = BigInt(Y2);
  const one = BigInt(EXP);
  const cutoff = BigInt(CUT);
  const upperMark = (x) => BigInt(tables.baseUpper[floor(LEVEL - Number(x), WIDTH)]);
  const s1 = integrate(A, B, (left, right) => ceilBig(
    BigInt(tables.marked[Number(left - a) / WIDTH]) * RATE * a * (right - left),
    AS_UNIT * left * right));
  const g = (end) => integrate(A, end, (left, right) =>
    ceilBig(upperMark(right) * logBound(right, left, true), AS_UNIT));
  const s2 = g(Y1);
  const s3 = g(Y2);
  const paired = (left, right, log) => BigInt(tables.lowerPair(Number(right))) *
    logBound(right, left, false) * log / (AS_UNIT * RATE);
  const s4 = integrate(2 * A, A + B, (l, h) => paired(l, h, logBound(l - a, a, false))) +
    integrate(A + B, 2 * B, (l, h) => paired(l, h, logBound(b, h - b, false)));
  const s5 = integrate(A + B, 2 * B, (l, h) =>
    paired(l, h, logBound((l - a) * (l - b), a * b, false))) +
    integrate(2 * B, CUT, (l, h) =>
      paired(l, h, logBound(b * (h - a), a * (h - b), false)));
  const triple = (start, stop, bound = 0n) => integrate(start, stop, (l, h) => {
    const y = bound || l;
    return ceilBig((h - l) * one * logBound(one - l - y, y, true), l * (one - l));
  });
  // Round the one-third endpoint upwards. The logarithm upper on its last
  // cell is still evaluated strictly to the left of one third.
  const three = 2n * triple(Y1, 333334) + 2n * triple(Y2, 333334) +
    triple(A, Y1, y1) + triple(B, Y2, y2);
  const four1 = integrate(A, B, (l, h) => ceilBig(logBound(h, a, true) *
    logBound(b, l, true) ** 2n * (h - l) * one, 2n * RATE ** 2n * l ** 2n));
  const four2 = integrate(A, B, (l, h) => {
    const raw = one * (h * RATE - a * (RATE + logBound(h, a, false)));
    const first = ceilBig(raw, a * h);
    return ceilBig(first * logBound(cutoff - l, b, true) * (h - l), RATE * l);
  });
  const angular = three + ceilBig(4n * (four1 + four2), 7n);
  const reverse = ceilBig(angular * EULER_HI * 2n * a,
    EULER_SCALE * BigInt(LEVEL - 2 * C));
  const seed = asRate(tables.baseLower.at(-1));
  const head = seed - ceilBig(reverse + s1 + s2 + s3 - s4 - s5, 4n);
  return {s1, s2, s3, s4, s5, reverse, seed, head};
}

if (C !== 8400 || ![20, 40].includes(WIDTH)) {
  throw new Error("certified cutoff is 8400, with width 20 or 40");
}
const result = score(tables());
console.log(JSON.stringify({rough: C, mesh: WIDTH, scale: RATE.toString(),
  ...Object.fromEntries(Object.entries(result).map(([k, v]) => [k, v.toString()]))}));
