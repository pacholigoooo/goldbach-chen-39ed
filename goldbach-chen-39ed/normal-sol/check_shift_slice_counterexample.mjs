import { createHash } from 'node:crypto';

const firstTarget = 16_384;
const lastTarget = 20_479;
const shiftLimit = 64;
const modulusLimit = 8;
const targetCount = lastTarget - firstTarget + 1;
const targetMask = (1n << BigInt(targetCount)) - 1n;
const bytes = createHash('shake256', {
  outputLength: Math.ceil((lastTarget + shiftLimit + 3) / 8),
}).update('39ed-shift-slice-v1').digest();

const bit = i => (bytes[i >> 3] >> (i & 7)) & 1;
const selected = i => bit(i) === 1 && bit(i + 1) === 0;

for (let i = 0; i <= lastTarget + shiftLimit; i++) {
  if (selected(i) && selected(i + 1)) throw new Error(`Adjacent pair at index ${i}`);
}

let left = 0n;
const leftIndices = [];
for (let i = 0; i <= lastTarget; i++) {
  if (selected(i)) {
    left |= 1n << BigInt(i);
    leftIndices.push(i);
  }
}

const shiftIndices = [0];
for (let h = 2; h <= shiftLimit; h++) shiftIndices.push(h);

for (const shift of shiftIndices) {
  const coverage = Array.from({ length: modulusLimit }, (_, i) => Array(i + 1).fill(0n));
  for (const a of leftIndices) {
    if (!selected(a + shift)) continue;
    const sums = ((left << BigInt(a)) >> BigInt(firstTarget)) & targetMask;
    for (const [i, rows] of coverage.entries()) rows[a % (i + 1)] |= sums;
  }

  for (const [i, rows] of coverage.entries()) {
    for (const [residue, row] of rows.entries()) {
      const missing = targetMask ^ row;
      if (missing) {
        const k = firstTarget + (missing & -missing).toString(2).length - 1;
        throw new Error(`Missing k=${k}, shift=${shift}, row=${residue} mod ${i + 1}`);
      }
    }
  }
}

const rowCount = (modulusLimit * (modulusLimit + 1)) / 2;
console.log(`gap 6: all ${targetCount} targets fail`);
console.log(`all ${targetCount * shiftIndices.length} remaining target-shift pairs succeed`);
console.log(`with modulus and residue specified: ${targetCount * shiftIndices.length * rowCount} certificates`);
