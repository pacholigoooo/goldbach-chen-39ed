import assert from 'node:assert/strict';

const mesh = 10_000;
const minCell = 84;
const targetRank = 8;
const kernelScale = 20_000_000;
const massScale = 10_000_000_000;
const angularScale = 10n ** 13n;
const unit = 10n ** 12n;
const buchstabMesh = 8000;
const buchstabScale = 1_000_000_000_000;

function ceilInteger(numerator, denominator) {
  assert(Number.isSafeInteger(numerator) && Number.isSafeInteger(denominator));
  const quotient = Math.floor(numerator / denominator);
  assert(Number.isSafeInteger(quotient * denominator)
    && Number.isSafeInteger((quotient + 1) * denominator));
  assert(quotient * denominator <= numerator && (quotient + 1) * denominator > numerator);
  return quotient + Number(quotient * denominator !== numerator);
}

function ceilBig(numerator, denominator) {
  return (numerator + denominator - 1n) / denominator;
}

function placements(limit, score2) {
  const degree = mesh - 2 * limit;
  const kernel = new Float64Array(Math.min(degree, limit - 1) + 1);
  for (let j = minCell; j < kernel.length; j++) {
    kernel[j] = ceilInteger(kernelScale, j);
  }
  let row = new Float64Array(degree + 1);
  row[0] = massScale;
  const rows = [row];
  for (let k = 1; 2 * k < score2; k++) {
    const next = new Float64Array(row.length);
    for (let j = k * minCell; j <= degree; j++) {
      const stop = Math.min(j - (k - 1) * minCell, kernel.length - 1);
      let numerator = 0;
      for (let s = minCell; s <= stop; s++) {
        numerator += row[j - s] * kernel[s];
      }
      next[j] = ceilInteger(numerator, kernelScale * k);
    }
    rows.push(next);
    row = next;
  }
  return rows;
}

function fact(n) {
  let value = 1n;
  for (let j = 2; j <= n; j++) value *= BigInt(j);
  return value;
}

function reserve(limit, score2) {
  assert(Number.isInteger(limit) && minCell < limit && 2 * limit < mesh);
  assert(Number.isInteger(score2) && score2 > 0 && score2 <= 2 * targetRank);
  const rows = placements(limit, score2);
  let weightedAngle = 0n;
  for (let m = 0; 2 * m < score2; m++) {
    const row = rows[m];
    for (let j = targetRank + 1 - m; j * limit + m * minCell < mesh; j++) {
      const k = BigInt(j - 1);
      const shapeDenominator = BigInt(limit) ** k * fact(j - 1) * fact(j);
      const end = mesh - j * limit;
      for (let s = m * minCell; s < end; s++) {
        if (row[s] === 0) continue;
        const gap = BigInt(end - s);
        const shape = ceilBig(angularScale * BigInt(mesh) * gap ** k,
          shapeDenominator * (gap + BigInt(limit)));
        weightedAngle += BigInt(score2 - 2 * m) * BigInt(row[s]) * shape;
      }
    }
  }
  return ceilBig(weightedAngle * 61411n * unit,
    BigInt(massScale) * angularScale * 1_000_000n * BigInt(score2));
}

function buchstabTails(limit, leastOrder) {
  const length = ceilInteger(buchstabMesh * mesh, limit) + 1;
  let prior = new Float64Array(length);
  prior.fill(buchstabScale, buchstabMesh);
  const tails = new Map();
  for (let order = 2; order * limit < mesh; order++) {
    const next = new Float64Array(length);
    for (let i = 2 * buchstabMesh + 1; i < length; i++) {
      next[i] = next[i - 1] + ceilInteger(prior[i - buchstabMesh], i - buchstabMesh - 1);
    }
    for (let k = leastOrder; k <= order; k++) {
      if (!tails.has(k)) tails.set(k, new Float64Array(length));
      const partial = tails.get(k);
      for (let i = 0; i < length; i++) partial[i] += next[i];
    }
    prior = next;
  }
  return tails;
}

function buchstabReserve(limit, score2) {
  assert(Number.isInteger(limit) && minCell < limit && 2 * limit < mesh);
  assert(Number.isInteger(score2) && score2 > 0 && score2 <= 2 * targetRank);
  const rows = placements(limit, score2);
  const tails = buchstabTails(limit, targetRank + 2 - Math.ceil(score2 / 2));
  let weightedAngle = 0n;
  for (let m = 0; 2 * m < score2; m++) {
    const row = rows[m];
    const order = targetRank + 1 - m;
    if (!tails.has(order)) continue;
    const tail = tails.get(order);
    for (let s = m * minCell; s < mesh - order * limit; s++) {
      if (row[s] === 0) continue;
      const index = ceilInteger(buchstabMesh * (mesh - s), limit);
      assert(Number.isSafeInteger(tail[index]) && mesh - s - m > 0);
      const shape = ceilBig(angularScale * BigInt(mesh) * BigInt(tail[index]),
        BigInt(buchstabScale) * BigInt(mesh - s - m));
      weightedAngle += BigInt(score2 - 2 * m) * BigInt(row[s]) * shape;
    }
  }
  return ceilBig(weightedAngle * 61411n * unit,
    BigInt(massScale) * angularScale * 1_000_000n * BigInt(score2));
}

const argumentsWithoutFlag = process.argv.slice(2).filter(choice => choice !== '--buchstab');
const useBuchstab = process.argv.includes('--buchstab');
const choices = argumentsWithoutFlag.length > 0 ? argumentsWithoutFlag : ['1500', '1750', '2000', '2250', '2500', '2800', '3170', '3240'];
for (const choice of choices) {
  const [rawCutoff, rawScore = String(targetRank)] = choice.split(':');
  const cutoff = Number(rawCutoff);
  const score2 = 2 * Number(rawScore);
  const debit = useBuchstab ? buchstabReserve(cutoff, score2) : reserve(cutoff, score2);
  console.log(`${cutoff}/${mesh} K=${score2}/2`, `debit <= ${debit}/${unit}`);
}
