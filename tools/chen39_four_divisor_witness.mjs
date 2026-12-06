// An exact arithmetic witness that survives all stated right-branch geometry cuts.
const X = 96544391848804939934173n;
const q = 82062733071484198944047n;
const p = 82062733071484198963997n;
const T = p + q;
const t = q + 6n;
const tFactors = [11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n, 41n, 1009n, 56136217n];
const gFactors = [31374379n, 523119409448609n];

// Each row gives n, a Lucas base and the full prime factorization of n - 1.
const certificates = new Map([
  [104537n, 3n, [2n, 2n, 2n, 73n, 179n]],
  [242399n, 11n, [2n, 13n, 9323n]],
  [297601n, 13n, [2n, 2n, 2n, 2n, 2n, 2n, 2n, 3n, 5n, 5n, 31n]],
  [948533n, 2n, [2n, 2n, 13n, 17n, 29n, 37n]],
  [6322451n, 2n, [2n, 5n, 5n, 31n, 4079n]],
  [7847267n, 2n, [2n, 7n, 19n, 29501n]],
  [30118061n, 2n, [2n, 2n, 5n, 7n, 43n, 5003n]],
  [31374379n, 2n, [2n, 3n, 3n, 3n, 3n, 7n, 73n, 379n]],
  [37934707n, 2n, [2n, 3n, 6322451n]],
  [56136217n, 10n, [2n, 2n, 2n, 3n, 41n, 89n, 641n]],
  [102275323n, 2n, [2n, 3n, 1951n, 8737n]],
  [1144486319n, 7n, [2n, 19n, 30118061n]],
  [82062733071484198944047n, 5n, [2n, 948533n, 43257711155797531n]],
  [43257711155797531n, 2n, [2n, 3n, 3n, 5n, 7n, 7n, 9809004797233n]],
  [9809004797233n, 5n, [2n, 2n, 2n, 2n, 3n, 5387n, 37934707n]],
  [82062733071484198963997n, 2n, [2n, 2n, 11n, 37n, 1144486319n, 44043413503n]],
  [44043413503n, 3n, [2n, 3n, 11n, 2753n, 242399n]],
  [82062733071484198944049n, 11n, [2n, 2n, 2n, 2n, 3n, 6570777673n, 260188421737n]],
  [6570777673n, 5n, [2n, 2n, 2n, 3n, 3n, 3n, 3n, 97n, 104537n]],
  [260188421737n, 5n, [2n, 2n, 2n, 3n, 10841184239n]],
  [10841184239n, 7n, [2n, 53n, 102275323n]],
  [82062733071484198963999n, 3n, [2n, 3n, 3n, 3n, 3n, 3n, 3n, 3n, 68927n, 272193544908851n]],
  [272193544908851n, 2n, [2n, 5n, 5n, 467n, 11657111131n]],
  [11657111131n, 2n, [2n, 3n, 3n, 5n, 7n, 757n, 24443n]],
  [523119409448609n, 3n, [2n, 2n, 2n, 2n, 2n, 7n, 297601n, 7847267n]],
].map(([n, base, factors]) => [n, { base, factors }]));

function check(condition, description) {
  if (!condition) throw new Error(description);
}

function gcd(a, b) {
  a = a < 0n ? -a : a;
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function powMod(base, exponent, modulus) {
  let value = 1n;
  while (exponent !== 0n) {
    if (exponent % 2n === 1n) value = value * base % modulus;
    base = base * base % modulus;
    exponent /= 2n;
  }
  return value;
}

const verified = new Set();
function verifyPrime(n) {
  if (verified.has(n)) return;
  check(n >= 2n, "nonpositive prime input");
  if (n <= 100000n) {
    for (let d = 2n; d * d <= n; d++) check(n % d !== 0n, "small factor");
  } else {
    const { base, factors } = certificates.get(n);
    check(factors.reduce((a, b) => a * b, 1n) === n - 1n, "incomplete factorization");
    check(powMod(base, n - 1n, n) === 1n, "Fermat condition");
    for (const r of new Set(factors)) {
      verifyPrime(r);
      check(gcd(powMod(base, (n - 1n) / r, n) - 1n, n) === 1n, "Lucas condition");
    }
  }
  verified.add(n);
}

const allFactors = [p, p + 2n, q, q + 2n, ...tFactors, 5n, ...gFactors];
for (const factor of allFactors) verifyPrime(factor);
check(new Set(allFactors).size === allFactors.length, "raw product has a repeated factor");
check(tFactors.reduce((a, b) => a * b, 1n) === t, "wrong eleven-factor product");
check(5n * gFactors[0] * gFactors[1] === q + 8n, "wrong stripFive factorization");
check(T % 30n === 4n && T % 7n === 1n && q % 1050n === 347n, "wrong target wheel");
check(X + X / 2n < T && T <= 2n * X, "target outside window");
check(5n * X < 6n * q && 8n * q <= 7n * X, "right outside source window");
check(3n * X / 5n < p && p <= 2n * (3n * X / 5n), "left outside physical window");

// Integer inequalities encode all relevant shape thresholds in the old stock.
const first = tFactors[0];
const last = tFactors[tFactors.length - 1];
const next = tFactors[tFactors.length - 2];
check(X ** 507n < first ** 100000n && first ** 22n < X, "least factor cut");
check(last ** 25n > X ** 8n && last ** 20n < X ** 17n, "old maximum cut");
check(next ** 100n < X ** 33n, "old top pair cut");
check(first ** 1000n > X ** 17n, "old small-factor cuts and sevenfold cut");
check(last ** 100n < t ** 83n && next ** 1000n < t ** 312n, "new pair or maximum cut");

const divisors = [1n];
for (const factor of tFactors) divisors.push(...divisors.map(d => d * factor));
const band = divisors.filter(d => X < d ** 7n && d ** 3n <= X);
check(band.length === 469, "different middle-divisor count");
console.log("Both Chen primes and both adjacent primes certified; eleven-factor right shift retained; 469 middle divisors.");
