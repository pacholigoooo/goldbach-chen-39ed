const assert = require("node:assert/strict");

const x = Number(process.argv[2] ?? 10 ** 11);
assert(Number.isSafeInteger(x) && x >= 10 ** 8 && x <= 10 ** 12);
const low = Math.floor(5 * x / 6);
const high = Math.floor(7 * x / 8);
const labels = [23, 29, 31, 37, 41, 43];
const wheel = 1050;
const rightClass = 647;
const divisions = [11, 13, 17];
const smallWheel = divisions.reduce((m, p) => m * p, 1);
const fineWheel = smallWheel * 19;

function mod(value, modulus) {
    return ((value % modulus) + modulus) % modulus;
}

function inverse(value, prime) {
    let a = mod(value, prime);
    let b = prime;
    let x0 = 1;
    let x1 = 0;
    while (b !== 0) {
        const quotient = Math.floor(a / b);
        [a, b] = [b, a - quotient * b];
        [x0, x1] = [x1, x0 - quotient * x1];
    }
    assert.equal(a, 1);
    return mod(x0, prime);
}

function primesThrough(limit) {
    const marked = new Uint8Array(limit + 1);
    const primes = [];
    for (let prime = 2; prime <= limit; prime += 1) {
        if (marked[prime]) continue;
        primes.push(prime);
        for (let multiple = prime * prime; multiple <= limit; multiple += prime) {
            marked[multiple] = 1;
        }
    }
    return primes;
}

function flags(first, step, size, primes, cutoff) {
    const composite = new Uint8Array(size);
    const bound = Math.min(cutoff, Math.sqrt(first + step * (size - 1)));
    assert(first > bound);
    for (const prime of primes) {
        if (prime > bound) break;
        if (step % prime === 0) {
            if (first % prime === 0) composite.fill(1);
            continue;
        }
        const index = mod(-mod(first, prime) * inverse(step, prime), prime);
        for (let i = index; i < size; i += prime) composite[i] = 1;
    }
    return composite;
}

const primes = primesThrough(Math.max(Math.floor(Math.sqrt(high + 8)), 16384));
const first = low + 1 + mod(rightClass - low - 1, wheel);
const roughLimit = 107;
const stocks = labels.map((s) => {
    const start = first + wheel * mod(-(first + 2) * inverse(wheel, s), s);
    const step = wheel * s;
    const size = 1 + Math.floor((high - start) / step);
    const uComposite = flags((start + 8) / 5, step / 5, size, primes, Infinity);
    const vComposite = flags((start + 2) / s, wheel, size, primes, Infinity);
    const qComposite = flags(start, step, size, primes, Infinity);
    const q6Composite = flags(start + 6, step, size, primes, Infinity);
    const qRough = flags(start, step, size, primes, roughLimit);
    const q6Rough = flags(start + 6, step, size, primes, roughLimit);
    const stock = [];
    for (let i = 0; i < size; i += 1) {
        if (uComposite[i] || vComposite[i] || qRough[i] || q6Rough[i]) continue;
        const q = start + step * i;
        assert.equal((q + 2) % s, 0);
        stock.push([q, Number(!qComposite[i]), Number(!q6Composite[i])]);
    }
    return stock;
});

function cellTotals(stock, modulus) {
    const candidates = new Int32Array(modulus);
    const left = new Int32Array(modulus);
    const right = new Int32Array(modulus);
    for (const [q, a, b] of stock) {
        const index = q % modulus;
        candidates[index] += 1;
        left[index] += a;
        right[index] += b;
    }
    return {candidates, left, right};
}

const f = stocks.reduce((sum, stock) => sum + stock.reduce((t, [, a, b]) => t + a * b, 0), 0);
const c = stocks.reduce((sum, stock) => sum + stock.length, 0);
const forced = new Int32Array(fineWheel);
for (const stock of stocks) {
    const {candidates, left, right} = cellTotals(stock, fineWheel);
    for (let i = 0; i < fineWheel; i += 1) {
        forced[i] += Math.max(0, left[i] + right[i] - candidates[i]);
    }
}
const fineLower = forced.reduce((a, b) => a + b, 0);
let worstTarget = Infinity;
for (let b = 0; b < smallWheel; b += 1) {
    let lower = 0;
    for (let r = 0; r < fineWheel; r += 1) {
        if (forced[r] && divisions.every((p) => ![0, 2].includes(mod(r - b, p)))) {
            lower += forced[r];
        }
    }
    worstTarget = Math.min(worstTarget, lower);
}
if (x === 10 ** 11) assert.deepEqual([f, fineLower, worstTarget], [722, 705, 308]);
if (x === 10 ** 12) assert.deepEqual([f, fineLower, worstTarget], [4989, 3612, 1608]);
console.log(JSON.stringify({x, candidates: c, actual: f, fineLower, worstTarget}));

for (const lower of [128, 512, 2048, 8192]) {
    const moduli = primes.filter((p) => lower < p && p <= 2 * lower);
    let bound = 0;
    let cross = 0;
    let collisions = 0;
    for (const prime of moduli) {
        for (const stock of stocks) {
            const {candidates, left, right} = cellTotals(stock, prime);
            for (let j = 0; j < prime; j += 1) {
                bound += Math.max(0, left[j] + right[j] - candidates[j]);
                cross += left[j] * right[j];
                collisions += candidates[j] * (candidates[j] - 1);
            }
        }
    }
    console.log(JSON.stringify({
        lower, primes: moduli.length,
        meanLower: bound / moduli.length,
        meanOffDiagonal: cross / moduli.length - f,
        meanOtherCandidates: collisions / (moduli.length * c),
    }));
}
