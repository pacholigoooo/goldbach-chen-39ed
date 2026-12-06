"use strict";

// Rational lower sums for the Buchstab correction on a true prime-product sequence.
const assert = require("node:assert/strict");
const { readFileSync } = require("node:fs");
const { join } = require("node:path");
const { runInNewContext } = require("node:vm");

const original = readFileSync(join(__dirname, "..", "fast-sol", "chen39_wu_short_margin.cjs"), "utf8");
const end = original.indexOf("const {F, f} = sieveFunctions();");
assert(end > 0);
const arithmetic = original.slice(0,end)
  .replace("const sieveGrid = 65_536;", "const sieveGrid = 131_072;")
  .replaceAll("6 * grid", "8 * grid")
  .replaceAll("6n * scale", "8n * scale");

const calculation = String.raw`
const {F} = sieveFunctions();
const grid = 6000;
const base = 3*grid/5;
const spare = rational(1,1000000);
let total = 0n, count = 0;
for (let b = grid/5; b < 4*grid/15; b++) {
  // A concave minimum of two affine functions takes its minimum at an endpoint.
  const level = sub(rational(Math.min(grid+b, 2*grid-3*(b+1)),2*grid),spare);
  const increment = sub(level,rational(3,5));
  if (increment[0] <= 0n || sub(sub(level,rational(b+1,grid)),rational(1,3))[0] <= spare[1]) continue;
  for (let v = 65*grid/1000; 2*(v+1) < b; v++) {
    if (b+1-v >= grid/5) continue;
    const parameter = rational(base-b,v);
    const advance = mul(increment,rational(grid,v+1));
    // The lower table at s and upper table at s+h give a rigorous difference.
    const difference = sub(F(parameter),F(add(parameter,advance)));
    if (difference[0] <= 0n) continue;
    const densityTimesArea = rational(grid,(b+1-v)*(v+1)*(v+1));
    total += mul([difference[0],difference[0]],densityTimesArea)[0];
    count++;
  }
}
const gain = [total,total];
const r = rational(28035128923,100000000000);
function oddsRatio(x,y) {
  return div(mul(x,sub(one,y)),mul(y,sub(one,x)));
}

// On the triple-prime chamber w>=2/5 the baseline level is also 3/5.
let triple = 0n;
const radial = 20000;
for (let i = 5610; i < 6000; i++) {
  const t = rational(i+1,radial);
  assert(t[0] > r[1]);
  const arg = div(mul(sub(rational(3,5),t),sub(one,mul(two,t))),mul(rational(2,5),t));
  const height = log(arg);
  const term = div(height,mul(t,sub(one,t)));
  triple += mul(term,rational(1,radial))[0];
}
const sourceGains = add(rational(50611868594133066n,2n**60n),
  add(rational(93483774192088n,2n**50n),rational(2500908575633110047n,2n**70n)));
const rigOldBeta = rational(2927368,10000000);
const rawLower = rational(873259,1000000000000);
const hiTriple = rational(1892681573847,10000000000000);
const loInitial = rational(3912387717950,10000000000000);
// Reproducible at --mesh 4200 in CheckTwoForwardPatchSlices.py.
const twoReplayed = rational(2798376999695n + 1480700013435n, 2n**45n);
const values = [];
for (const microunits of [29279500,29279900,29280000,30000000,30040000,30044000,30091000,30091500,30092000]) {
  const beta = rational(microunits,100000000);
  const area = log(oddsRatio(beta,r));
  const increment = mul(gain,add(area,[triple,triple]));
  const ordinary = add(sub(rawLower,mul(rational(10,3),log(oddsRatio(beta,rigOldBeta)))),increment);
  const patched = add(sub(add(sub(loInitial,hiTriple),sourceGains),mul(rational(10,3),area)),increment);
  values.push({beta:microunits/1e8, ordinaryLower:formatBound(ordinary)[0],
    twoReplayedLower:formatBound(add(ordinary,twoReplayed))[0], v4Lower:formatBound(patched)[0]});
}
({cells:count, gainLower:formatBound(gain)[0], tripleMassLower:formatBound([triple,triple])[0], values});
`;
const result = runInNewContext(arithmetic+calculation,{ require });
console.log(JSON.stringify(result,null,2));
