// Stream the upper Buchstab sums using only the last grid+1 cells of each rank.
"use strict";

function lastUpper(grid, length, rank) {
  const scale = 1000000000000n;
  const width = grid + 1;
  const rings = Array.from({ length: rank }, () => new BigInt64Array(width));
  const values = Array(rank).fill(0n);
  for (let i = 0; i < length; i++) {
    const slot = i % width;
    if (i <= 2 * grid) {
      values[0] = i >= grid ? scale : 0n;
      rings[0][slot] = values[0];
      continue;
    }
    const delayed = (i - grid) % width;
    const divisor = BigInt(i - grid - 1);
    for (let j = 0; j < rank; j++) {
      const numer = rings[Math.max(j - 1, 0)][delayed];
      values[j] += (numer + divisor - 1n) / divisor;
      if (values[j] >= 2n ** 63n) throw new Error("64-bit ring overflow");
      rings[j][slot] = values[j];
    }
  }
  return values[rank - 1];
}

// Direct tabulation at a small grid verifies the base layer and the delayed index.
function direct(grid, length, rank) {
  let a = Array(length).fill(0n);
  for (let i = grid; i <= 2 * grid; i++) a[i] = 1000000000000n;
  for (let i = 2 * grid + 1; i < length; i++) {
    const d = BigInt(i - grid - 1);
    a[i] = a[i - 1] + (a[i - grid] + d - 1n) / d;
  }
  for (let j = 2; j <= rank; j++) {
    const b = Array(length).fill(0n);
    for (let i = 2 * grid + 1; i < length; i++) {
      const d = BigInt(i - grid - 1);
      b[i] = b[i - 1] + (a[i - grid] + d - 1n) / d;
    }
    a = b;
  }
  return a[length - 1];
}

for (const rank of [1, 2, 5, 10]) {
  if (lastUpper(7, 127, rank) !== direct(7, 127, rank)) {
    throw new Error("Stream and direct array disagree");
  }
}
const grid = 8000;
const length = Math.ceil(grid * 2500 / 21) + 1; // c=21/2500, i=0,...,ceil(grid/c).
const result = lastUpper(grid, length, 10);
console.log(JSON.stringify({ grid, length, rank: 10, numerator: String(result), denominator: "1000000000000" }));
