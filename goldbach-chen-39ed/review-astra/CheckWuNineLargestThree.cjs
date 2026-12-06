// An upper Darboux sum for the union of three size restrictions on t=q+6.
// Coefficient j already includes 1/j! for the unordered smaller factors.
const grid = 10000;
const rough = 84;
const unit = 10n ** 15n;
const uintLimit = 2n ** 64n;
const net = 85119669758n;  // in units of 10^-15 M
const reverseNumerator = 61411n;
const reverseDenominator = 1000000n;
const cuts = [
  { largest: 1750, pair: 3350, triple: 4850 },
  { largest: 1700, pair: 3334, triple: 4900 },
];

function ceilDiv(a, b) {
  return (a + b - 1n) / b;
}

function emptyTable() {
  return Array.from({ length: 8 }, () => new BigUint64Array(grid + 1));
}

function certify({ largest, pair, triple }) {
  const masses = emptyTable();
  const capped = emptyTable();
  const byRank = Array(10).fill(0n);
  masses[0][0] = unit;
  const maxSecond = Math.max(largest, Math.floor(pair / 2), Math.floor(triple / 2));

  for (let k = rough; k <= maxSecond; k++) {
    const denominator = [1n];
    for (let l = 1; l <= 7; l++) denominator.push(denominator[l - 1] * BigInt(k * l));

    // Add the [k,k+1] cell for each of the j free exponents.
    for (let j = 7; j >= 1; j--) {
      for (let l = 1; l <= j; l++) {
        const from = masses[j - l];
        const to = masses[j];
        const shift = l * k;
        const last = Math.min((j - l) * (k - 1), grid - shift);
        for (let s = (j - l) * rough; s <= last; s++) {
          const val = from[s];
          if (val === 0n) continue;
          const added = to[s + shift] + ceilDiv(val, denominator[l]);
          if (added >= uintLimit) throw Error("Coefficient exceeds unsigned 64-bit range");
          to[s + shift] = added;
        }
      }
    }

    // For a given sum cell s, the triple restriction caps each free index
    // by s+j-grid+triple.  Only one snapshot per (j,s) is needed.
    for (let j = 0; j <= 7; j++) {
      const s = k - j + grid - triple;
      if (s >= 0 && s <= grid) capped[j][s] = masses[j][s];
    }

    for (let j = 0; j <= 7; j++) {
      const last = Math.min(j * k, grid - 2 * k);
      const largestFrom = k <= largest ? grid - largest - k - 1 - j : grid + 1;
      const pairFrom = 2 * k <= pair ? grid - pair - j : grid + 1;
      const fullFrom = Math.min(largestFrom, pairFrom);
      const first = j === 0 ? fullFrom : Math.min(fullFrom, grid - triple + rough - j);
      let angle = 0n;
      for (let s = Math.max(j * rough, first); s <= last; s++) {
        const allow = s + j - grid + triple;
        let mass = 0n;
        if (s >= fullFrom || (j > 0 && allow >= k)) mass = masses[j][s];
        else if (j > 0) mass = capped[j][s];
        const lastFactorMin = Math.max(k, grid - s - j - k - 1);
        angle += ceilDiv(mass * BigInt(grid), BigInt(lastFactorMin));
      }
      byRank[j + 2] += ceilDiv(angle, BigInt(k));
    }
  }
  const angle = byRank.reduce((a, b) => a + b, 0n);
  const fee = ceilDiv(angle * reverseNumerator, reverseDenominator);
  return { angle, fee, margin: net - fee, byRank: byRank.slice(2) };
}

for (const c of cuts) {
  const result = certify(c);
  if (result.margin <= 0n) throw Error("The joint shape costs more than the available mass");
  console.log([c.largest, c.pair, c.triple], "angle, fee, margin (10^-15)", [
    result.angle, result.fee, result.margin,
  ].map(String).join(" "), "per rank", result.byRank.map(String).join(" "));
}
