function chenTable(last) {
  const limit = last + 2;
  const prime = new Uint8Array(limit + 1).fill(1, 2);
  for (let p = 2; p * p <= limit; p++) {
    if (prime[p]) {
      for (let multiple = p * p; multiple <= limit; multiple += p) prime[multiple] = 0;
    }
  }
  const primes = [];
  const chen = new Uint8Array(last + 1);
  for (let p = 2; p <= limit; p++) {
    if (prime[p]) {
      primes.push(p);
      if (p <= last) chen[p] = prime[p + 2];
    }
  }
  for (let i = 0; i < primes.length && primes[i] * primes[i] <= limit; i++) {
    const p = primes[i];
    for (let j = i; j < primes.length && p * primes[j] <= limit; j++) {
      const candidate = p * primes[j] - 2;
      if (prime[candidate]) chen[candidate] = 1;
    }
  }
  return chen;
}

function rightEndpoints(chen, top) {
  const right = [];
  for (let q = 5; q <= top; q++) {
    if (chen[q] && chen[q + 6]) right.push(q);
  }
  return right;
}

function bitCount(bits) {
  let count = 0;
  const nibbleCounts = [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4];
  for (const digit of bits.toString(16)) count += nibbleCounts[Number.parseInt(digit, 16)];
  return count;
}

function cover(top, chen, right, cutoffs) {
  const targets = Math.floor((top - 4) / 6) + 1;
  const leftBytes = Buffer.alloc(Math.ceil(targets / 8));
  for (let i = 0, p = 5; p <= top; i++, p += 6) {
    if (chen[p]) leftBytes[i >> 3] |= 1 << (i & 7);
  }
  const left = BigInt(`0x${leftBytes.reverse().toString('hex')}`);
  let missing = (1n << BigInt(targets)) - 1n;
  let witness;
  let next = 0;
  const missingByCutoff = [];
  for (const cutoff of cutoffs) {
    while (next < right.length && right[next] <= cutoff && missing !== 1n) {
      const q = right[next++];
      // If q is 1 modulo 6, p must be 3. Otherwise both p and q are 5 modulo 6.
      const translate = q % 6 === 1
        ? 1n << BigInt((q - 1) / 6)
        : left << BigInt((q - 5) / 6 + 1);
      const newHits = missing & translate;
      if (newHits) {
        const first = (newHits & -newHits).toString(2).length - 1;
        const n = 6 * first + 4;
        witness = { n, p: n - q, q, newTargets: bitCount(newHits) };
        missing ^= newHits;
      }
    }
    missingByCutoff.push({ cutoff, missing: bitCount(missing) });
  }
  return { targets, missing, witness, missingByCutoff };
}

function trialOmega(value) {
  let count = 0;
  for (let d = 2; d * d <= value; d++) {
    while (value % d === 0) {
      count++;
      value /= d;
    }
  }
  return count + Number(value > 1);
}

function trialChen(p) {
  return trialOmega(p) === 1 && trialOmega(p + 2) <= 2;
}

function verifySmall() {
  const top = 2048;
  const chen = chenTable(top + 6);
  for (let p = 0; p < chen.length; p++) {
    if (Boolean(chen[p]) !== trialChen(p)) throw new Error(`Chen mismatch at ${p}`);
  }
  const cutoffs = [5, 11, 29, 79, 500, top];
  const { missingByCutoff } = cover(top, chen, rightEndpoints(chen, top), cutoffs);
  for (const { cutoff, missing } of missingByCutoff) {
    let expected = 0;
    for (let n = 4; n <= top; n += 6) {
      let found = false;
      for (let q = 2; q <= Math.min(n, cutoff); q++) {
        if (trialChen(q) && trialChen(q + 6) && trialChen(n - q)) {
          found = true;
          break;
        }
      }
      if (!found) expected++;
    }
    if (missing !== expected) throw new Error(`Coverage mismatch at cutoff ${cutoff}`);
  }
}

function verifyPrefix(top, chen, right, result) {
  const least = new Uint32Array(chen.length + 2);
  for (let d = 2; d * d < least.length; d++) {
    if (least[d] === 0) {
      for (let multiple = d * d; multiple < least.length; multiple += d) {
        if (least[multiple] === 0) least[multiple] = d;
      }
    }
  }
  for (let p = 2; p < chen.length; p++) {
    const factor = least[p + 2];
    const expected = least[p] === 0 && (factor === 0 || least[(p + 2) / factor] === 0);
    if (Boolean(chen[p]) !== expected) throw new Error(`Least-factor check failed at ${p}`);
  }
  if (result.missing !== 1n || trialChen(2) && trialChen(8)) {
    throw new Error('Expected 4 to be the only missing target');
  }
  const permitted = right.filter(q => q <= (result.witness?.q ?? 0));
  const byCutoff = result.missingByCutoff.map(() => 1);
  let maxMinQ = 0;
  for (let n = 10; n <= top; n += 6) {
    const minimumQ = permitted.find(q => q <= n && chen[n - q]);
    if (minimumQ === undefined) throw new Error(`Direct witness search failed at ${n}`);
    maxMinQ = Math.max(maxMinQ, minimumQ);
    for (const [index, { cutoff }] of result.missingByCutoff.entries()) {
      if (minimumQ > cutoff) byCutoff[index]++;
    }
  }
  if (maxMinQ !== (result.witness?.q ?? 0) ||
      result.missingByCutoff.some(({ missing }, index) => missing !== byCutoff[index])) {
    throw new Error('Direct enumeration and the bitset disagree');
  }
}

verifySmall();
const top = Number(process.argv[2]);
if (!Number.isSafeInteger(top) || top < 4) throw new Error('Pass an integer cutoff of at least 4');
const chen = chenTable(top + 6);
const right = rightEndpoints(chen, top);
const cutoffs = [...new Set([107, 1009, 10009, 100009, top].filter(cutoff => cutoff <= top))];
const result = cover(top, chen, right, cutoffs);
const { targets, missing, witness, missingByCutoff } = result;
if (witness && ![witness.p, witness.q, witness.q + 6].every(trialChen)) {
  throw new Error('Largest minimal-endpoint witness failed trial division');
}
const balanced = Math.floor(3 * Math.floor(top / 2) / 5);
const residueCounts = Object.fromEntries([11, 17, 23].map(residue => [residue,
  right.filter(q => balanced < q && q <= 2 * balanced && q % 30 === residue).length]));
const independentlyVerified = process.argv.includes('--verify');
if (independentlyVerified) verifyPrefix(top, chen, right, result);
console.log(JSON.stringify({ top, targets, totalMissing: bitCount(missing),
  onlyFourMissing: missing === 1n, largestMinimalQ: witness, missingByCutoff,
  balancedN: balanced, residueCounts, independentlyVerified }, null, 2));
