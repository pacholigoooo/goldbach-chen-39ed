// Integer interval calculations for a conditional theta=.130 joint model.
const X = 1000000n;
const U = 1000000000000000n;
const GAMMA_LO = 1781072417500000n;
const GAMMA_HI = 1781072418500000n;
const THETA = 129900n;
const LOG_MESH = 4000;
const RATE_SIZE = LOG_MESH * 10;
const STEP = 20n;
const ceil = (n, d) => (n + d - 1n) / d;
const min = (a, b) => a < b ? a : b;
const max = (a, b) => a > b ? a : b;

function linearTable() {
  const fLow = new BigUint64Array(RATE_SIZE + 1);
  const fHigh = new BigUint64Array(RATE_SIZE + 1);
  const FLow = new BigUint64Array(RATE_SIZE + 1);
  const FHigh = new BigUint64Array(RATE_SIZE + 1);
  let au = U;
  let al = U;
  let bu = 0n;
  let bl = 0n;
  const mesh = BigInt(LOG_MESH);
  for (let i = 1; i <= RATE_SIZE; ++i) {
    if (i > 3 * LOG_MESH) {
      au += ceil(fHigh[i - LOG_MESH], mesh);
      al += fLow[i - LOG_MESH - 1] / mesh;
    }
    if (i > 2 * LOG_MESH) {
      bu += ceil(FHigh[i - LOG_MESH - 1], mesh);
      bl += FLow[i - LOG_MESH] / mesh;
    }
    const denominator = BigInt(i);
    fLow[i] = bl * mesh / denominator;
    fHigh[i] = ceil(bu * mesh, denominator);
    FLow[i] = al * mesh / denominator;
    FHigh[i] = ceil(au * mesh, denominator);
  }
  return {
    lower: (d, a) => 2n * GAMMA_LO * fLow[Number(d * mesh / a)] / U,
    upper(d, a) {
      // If d<a, test the upper sieve at a smaller cutoff of exponent d.
      // F(1) times the density ratio a/d gives the same displayed rate.
      if (d <= 3n * a) return ceil(2n * GAMMA_HI * a, d);
      return ceil(2n * GAMMA_HI * FHigh[Number(d * mesh / a)], U);
    }
  };
}

function logUpper(n, d) {
  const w = ceil((n - d) * U, n + d);
  const square = ceil(w * w, U);
  let power = w;
  let sum = 0n;
  for (let i = 1n; i < 22n; i += 2n) {
    sum += ceil(2n * power, i);
    power = ceil(power * square, U);
  }
  return sum + ceil(2n * power * U, 23n * (U - square));
}

function eightTimesAreaLower(d, a, b) {
  const raised = (x, k) => max(0n, x) ** k;
  const first = ceil(raised(d - 2n * a, 3n) - raised(d - 4n * a, 3n), 6n * a);
  const second = ceil(raised(d - 2n * b, 3n) - raised(d - 4n * b, 3n), 6n * b);
  const joint = (raised(d - 2n * a - 2n * b, 4n) - raised(d - 4n * a - 2n * b, 4n)
    - raised(d - 2n * a - 4n * b, 4n) + raised(d - 4n * a - 4n * b, 4n)) / (48n * a * b);
  return d * d - first - second + joint;
}

const {lower, upper} = linearTable();

function twoColorUpper(d, a, b) {
  const product = ceil(upper(d, a + b) ** 2n, U);
  const areaTimesEight = eightTimesAreaLower(d, a, b);
  if (areaTimesEight <= 0n) return product;
  const joint = ceil(8n * GAMMA_HI ** 2n * a * b, U * areaTimesEight);
  return min(product, joint);
}

function debit(a, b, lambdaHundred, cost) {
  let sum = 0n;
  for (let lo = a; lo < b; lo += STEP) {
    const hi = min(lo + STEP, b);
    sum += ceil(cost(THETA - hi) * (b - lo) * logUpper(hi, lo), b * U);
  }
  return ceil(100n * sum, lambdaHundred);
}

function checkCutoff(b, lambdaHundred, firstBad) {
  if (b >= THETA || lambdaHundred * b >= 100n * (firstBad * b - X)) {
    throw new Error("Richert cutoff has no strict pointwise margin");
  }
}

function single(firstBad, lambdaHundred) {
  const a = 25000n;
  const b = 129600n;
  checkCutoff(b, lambdaHundred, firstBad);
  const base = lower(THETA, a);
  const charge = debit(a, b, lambdaHundred, d => upper(d, a));
  return [base, charge, base - charge].map(String);
}

function pair(config) {
  const [a, b, markA, markB, lambdaA, lambdaB, badA, badB] = config;
  checkCutoff(markA, lambdaA, badA);
  checkCutoff(markB, lambdaB, badB);
  const f = lower(THETA, a + b);
  const F = upper(THETA, a + b);
  const base = (2n * f * F - F * F) / U;
  const chargeA = debit(a, markA, lambdaA, d => twoColorUpper(d, a, b));
  const chargeB = debit(b, markB, lambdaB, d => twoColorUpper(d, a, b));
  const net = base - chargeA - chargeB;
  if (net <= 0n) throw new Error("the selected pair is not certified");
  return {parameters: config.map(String), base: String(base), chargeA: String(chargeA),
    chargeB: String(chargeB), net: String(net)};
}

console.log(JSON.stringify({singleOdd: single(9n, 127n), singleEven: single(10n, 227n)}));
for (const config of [
  [14700n, 7800n, 124100n, 122650n, 294n, 484n, 11n, 13n],
  [10800n, 10800n, 123000n, 123000n, 386n, 386n, 12n, 12n],
  [8200n, 10000n, 120400n, 121600n, 469n, 377n, 13n, 12n],
  [14700n, 6900n, 124500n, 122200n, 296n, 581n, 11n, 14n],
  [3800n, 18400n, 122000n, 127000n, 880n, 212n, 17n, 10n]
]) {
  console.log(JSON.stringify(pair(config)));
}
