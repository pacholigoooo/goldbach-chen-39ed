// Outward charge for the joint largest-prime and largest-pair restrictions.
const grid = 1000;
const rough = 8;
const step = 2;
const primeCut = 220;
const pairCut = 414;
const units = 10n ** 16n;
const output = 10n ** 12n;
const inverseRate = 79_330_249_907n;
const rawNet = 8_965_145_992n;
const smallLargest = 5_468_883_011n;
const ceilDiv = (a, b) => (a + b - 1n) / b;

function logUpper(first, last) {
  return ceilDiv(units * BigInt(last - first) * BigInt(last + first), 2n * BigInt(first) * BigInt(last));
}

function pairAngle() {
  let total = 0n;
  // With at most eight smaller factors, y cannot be below (1-pairCut)/8.
  const first = Math.floor((grid - pairCut) / 8);
  const last = Math.min(Math.ceil(pairCut / 2), pairCut - primeCut);
  for (let lowY = first; lowY < last; lowY += step) {
    const highY = Math.min(last, lowY + step);
    const lowMax = Math.max(primeCut, lowY);
    const sumLimit = grid - lowY - lowMax;
    const one = [];
    for (let x = rough; x < highY; x += step) one.push(logUpper(x, Math.min(highY, x + step)));
    const yMass = logUpper(lowY, highY);
    let previous = [units];
    for (let order = 1; order <= 8; order++) {
      const top = Math.floor((sumLimit - order * rough) / step);
      if (top < 0) break;
      const next = Array(top + 1).fill(0n);
      for (let p = 0; p < previous.length && p <= top; p++) {
        for (let q = 0; q < one.length && p + q <= top; q++) next[p + q] += previous[p] * one[q];
      }
      let charge = 0n;
      for (let i = 0; i <= top; i++) {
        next[i] = ceilDiv(next[i], units * BigInt(order));
        const lowSum = order * rough + i * step;
        const highSum = Math.min(sumLimit, lowSum + order * step);
        if (highSum < grid - pairCut) continue;
        const denominator = Math.max(lowMax, grid - highSum - highY);
        charge += ceilDiv(next[i] * BigInt(grid), BigInt(denominator));
      }
      total += ceilDiv(charge * yMass, units);
      previous = next;
    }
  }
  return total;
}

const angle = pairAngle();
const fee = ceilDiv(inverseRate * angle, units);
const margin = rawNet - smallLargest - fee;
console.log("top-pair angle, units 10^-12:", ceilDiv(output * angle, units).toString());
console.log("top-pair fee, units 10^-12:", fee.toString());
console.log("net lower, units 10^-12:", margin.toString());
if (margin < 262_343_338n) throw new Error("The two shape restrictions must keep positive mass.");
