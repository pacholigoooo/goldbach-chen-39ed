// Same-weight positive pair boxes and the true rank-nine angular debit.
const X = 1000000n;
const U = 1000000000000000n;
const GAMMA_LO = 1781072417500000n;
const GAMMA_HI = 1781072418500000n;
const HALF = 499980n;
const A = 72000n;
const B = 116000n;
const Y2 = 256000n;
const C = 8400n;
const OLD_PAIR = 327990n;
const KAPPA = 32000n;
const V_LEVEL = 491500n;
const RATE_LO = 61410n;
const RATE_HI = 61411n;
const CEIL = (a, b) => (a + b - 1n) / b;
const min = (a, b) => a < b ? a : b;

function logBound(n, d, upper) {
  const divide = upper ? CEIL : (a, b) => a / b;
  const w = divide((n - d) * U, n + d);
  const square = divide(w * w, U);
  let power = w;
  let sum = 0n;
  for (let k = 1n; k < 36n; k += 2n) {
    sum += divide(2n * power, k);
    power = divide(power * square, U);
  }
  if (upper) sum += CEIL(2n * power * U, 37n * (U - square));
  return sum;
}

function tUpper() {
  // F(s) for 3 < s < 4, using the rising integrand at right endpoints.
  const cells = 800n;
  const length = KAPPA - 3n * C;
  const d = cells * C;
  let integral = 0n;
  for (let i = 1n; i <= cells; ++i) {
    const n = d + i * length;
    integral += CEIL(length * logBound(n, d, true), n + d);
  }
  return CEIL(2n * GAMMA_HI * C * (U + integral), U * KAPPA);
}

function extraPairBoxes() {
  const F = tUpper();
  const f = 2n * GAMMA_LO * C * logBound(KAPPA - C, C, false) / (U * KAPPA);
  const step = 250n;
  let total = 0n;
  let boxes = 0;
  for (let x = A; x < B; x += step) {
    const xHi = min(x + step, B);
    const massX = logBound(xHi, x, false);
    const shape = CEIL(X * (xHi * U - A * (U + logBound(xHi, A, false))), A * xHi);
    const reverse = CEIL(shape * 2n * GAMMA_HI * A * 4n, U * (HALF - 2n * C) * 7n);
    for (let y = B; y < Y2; y += step) {
      const yHi = min(y + step, Y2);
      if (x + y < OLD_PAIR) continue;
      const room = V_LEVEL - xHi - yHi;
      if (room <= 2n * A) continue;
      const Fv = CEIL(2n * GAMMA_HI * A, room);
      const fv = 2n * GAMMA_LO * A * logBound(room - A, A, false) / (U * room);
      const rate = (fv * F + Fv * (f - F)) / U - reverse;
      if (rate <= 0n) continue;
      total += rate * massX * logBound(yHi, y, false) / (4n * U ** 2n);
      ++boxes;
    }
  }
  return {boxes, saving: total.toString()};
}

function bTables(cutoff) {
  const grid = 4000;
  const end = Number(CEIL(BigInt(grid) * X, cutoff));
  let upper = new BigUint64Array(end + 1);
  let lower = new BigUint64Array(end + 1);
  upper.fill(U, grid, 2 * grid + 1);
  lower.fill(U, grid, 2 * grid + 1);
  for (let i = 2 * grid + 1; i <= end; ++i) {
    upper[i] = upper[i - 1] + CEIL(upper[i - grid], BigInt(i - grid - 1));
    lower[i] = lower[i - 1] + lower[i - grid - 1] / BigInt(i - grid);
  }
  const retained = {};
  for (let rank = 2; rank <= 10; ++rank) {
    const nextUpper = new BigUint64Array(end + 1);
    const nextLower = new BigUint64Array(end + 1);
    for (let i = 2 * grid + 1; i <= end; ++i) {
      nextUpper[i] = nextUpper[i - 1] + CEIL(upper[i - grid], BigInt(i - grid - 1));
      nextLower[i] = nextLower[i - 1] + lower[i - grid - 1] / BigInt(i - grid);
    }
    [upper, lower] = [nextUpper, nextLower];
    if (rank >= 8) retained[rank] = {upper, lower};
  }
  const mass = (rank, from, to) => {
    const left = Number(from * BigInt(grid) / cutoff);
    const right = Number(CEIL(to * BigInt(grid), cutoff));
    return {
      lower: retained[rank].lower[left] - retained[rank + 1].upper[right],
      upper: retained[rank].upper[right] - retained[rank + 1].lower[left]
    };
  };
  return {mass, ninthTail: retained[9].upper[end]};
}

const rankNine = bTables(C);
const exactRank = rankNine.mass(9, X, X);
console.log(JSON.stringify({pair: extraPairBoxes(),
  rankNine: [exactRank.lower, exactRank.upper].map(String),
  onlyRankNineFee: [exactRank.lower * RATE_LO / X, CEIL(exactRank.upper * RATE_HI, X)].map(String),
  roughEightTail: CEIL(rankNine.ninthTail * RATE_HI, X).toString()}));

for (const cutoff of [54000n, 55000n, 56000n, 60000n, 62000n]) {
  const {mass} = bTables(cutoff);
  let angular = mass(9, X, X).upper;
  for (let lo = C; lo < cutoff; lo += 100n) {
    const hi = min(lo + 100n, cutoff);
    const eighth = mass(8, X - hi, X - lo).upper;
    angular += CEIL(eighth * (hi - lo) * X, lo * (X - hi));
  }
  console.log(JSON.stringify({cutoff: cutoff.toString(), atMostOneAngle: angular.toString(),
    fee: CEIL(angular * RATE_HI, X).toString(),
    logModelUpper: logBound(cutoff, C, true).toString()}));
}
