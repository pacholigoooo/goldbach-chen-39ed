"use strict";

// Replay the existing outward-rounded integrals with separate switched levels.
const { readFileSync } = require("node:fs");
const { join } = require("node:path");
const { runInNewContext } = require("node:vm");
const assert = require("node:assert/strict");

const projectRoot = join(__dirname, "..");
const primeBlocks = process.argv.includes("--prime-blocks");
const original = readFileSync(join(projectRoot, "fast-sol", "chen39_wu_short_margin.cjs"), "utf8");
const arithmeticEnd = original.indexOf("const {F, f} = sieveFunctions();");
const ledgerStart = original.indexOf("const G = {};");
const ledgerEnd = original.indexOf("assert(margin[0] > 0n);");
assert(0 < arithmeticEnd && arithmeticEnd < ledgerStart && ledgerStart < ledgerEnd);

const arithmetic = original.slice(0, arithmeticEnd)
  .replace("const sieveGrid = 65_536;", "const sieveGrid = 262_144;")
  .replace("const integrationSteps = 32_768;", "const integrationSteps = 262_144;")
  .replaceAll("6 * grid", "8 * grid")
  .replaceAll("6n * scale", "8n * scale");
const commonLedger = original.slice(ledgerStart, ledgerEnd)
  .replace("G[0] = div(f(rational(6)), kappa);", "G[0] = div(f(div(level, kappa)), kappa);")
  .replace("const fiveEnd = sub(level, twiceK);", "const fiveEnd = cut;");
const ledger = primeBlocks ? commonLedger
  .replace("G[7] = mul(tripleSwitchFactor", "G[7] = mul(sixFactor")
  .replace("G[8] = mul(tripleSwitchFactor", "G[8] = mul(sixFactor")
  .replace("G[13] = mul(mul(fourTagSwitchFactor", "G[13] = mul(mul(sevenFactor")
  : commonLedger;
assert(ledger.includes("const fiveEnd = cut;"));
assert(ledger.includes("f(div(level, kappa))"));
if (primeBlocks) {
  for (const token of ["G[7] = mul(sixFactor", "G[8] = mul(sixFactor", "G[13] = mul(mul(sevenFactor"]) {
    assert(ledger.includes(token));
  }
}

// All entries are millionths. The common majorant holds for u at least 18/5.
const cases = primeBlocks ? [
  [954385, 469587, 471487, 472628, 72808, 114493, 318199, 264129, 318656, 472628, 473388],
  [954460, 469637, 471534, 472673, 74502, 113989, 316163, 264865, 315820, 472673, 473432],
] : [
  [960080, 470057, 470057, 475047, 72772, 114480, 319326, 265701, 319222],
  [960160, 470117, 470117, 475097, 74502, 113955, 317259, 266459, 316327],
];

const proof = String.raw`
const {F, f} = sieveFunctions();
const omegaBound = rational(56155, 100000);
const buchstabGrid = 131072n;
const first = 18n * buchstabGrid / 5n;
const last = first + buchstabGrid + 1n;
const upperOmega = new BigInt64Array(Number(last + 1n));
upperOmega.fill(scale, Number(buchstabGrid), Number(2n * buchstabGrid + 1n));
for (let i = 2n * buchstabGrid; i < last; i++) {
  const j = i - buchstabGrid;
  upperOmega[Number(i+1n)] = upperOmega[Number(i)] + ceilDiv(upperOmega[Number(j+1n)], j);
}
let cap = 0n;
for (let i = first; i < last; i++) {
  const bound = ceilDiv(upperOmega[Number(i+1n)] * buchstabGrid, i);
  if (bound > cap) cap = bound;
}
assert(cap < omegaBound[0]);
const million = 1000000;
const positive = x => assert(x[0] > 0n);
function fac(n) {
  let f = 1;
  for (let i=2; i<=n; i++) f *= i;
  return f;
}
const outputs = [];
for (const numerators of cases) {
  const [theta, level, tripleLevel, fourTagLevel, kappa, kappa2, sigma1, sigma2, cut] =
    numerators.map(n => rational(n, million));
  const sixLevel = primeBlocks ? rational(numerators[9], million) : fourTagLevel;
  const sevenLevel = primeBlocks ? rational(numerators[10], million) : fourTagLevel;
  const tripleSwitchFactor = div(two, tripleLevel);
  const fourTagSwitchFactor = div(two, fourTagLevel);
  const sixFactor = div(two, sixLevel);
  const sevenFactor = div(two, sevenLevel);
  const rho = rational(254, 1000);
  positive(sub(sub(level, mul(two,kappa)), cut));
  positive(sub(cut,mul(two,kappa2)));
  positive(sub(rho,sub(level,mul(rational(3),kappa))));
  positive(sub(rho,sub(cut,kappa)));
  positive(sub(sigma2,rho));
  positive(sub(rho,kappa2));
  positive(sub(sigma1,sigma2));
  positive(sub(rational(1,3),sigma1));
  positive(sub(add(mul(rational(3),sigma1),kappa),one));
  positive(sub(add(add(mul(two,sigma1),sigma2),kappa2),one));
  positive(sub(sub(level,sigma1),mul(two,kappa)));
  positive(sub(div(sub(one,mul(rational(4),kappa2)),kappa2), rational(18,5)));
  positive(sub(div(sub(sub(one,cut),mul(two,kappa2)),kappa2), rational(18,5)));

  const wheel = rational(1,million);
  const slack = rational(1,100000000);
  const short = sub(one,theta);
  const stages = primeBlocks ? [[4,level],[5,tripleLevel],[6,sixLevel],[6,fourTagLevel],[7,sevenLevel]]
    : [[3,tripleLevel],[5,fourTagLevel]];
  if (!primeBlocks) {
    positive(sub(sub(sub(mul(rational(3),theta),one),mul(rational(4),add(wheel,level))),mul(rational(3),slack)));
  }
  for (const [rank,b] of stages) {
    const gap = sub(mul(rational(rank-1),sub(theta,mul(two,add(b,wheel)))),short);
    positive(sub(gap,mul(rational(28),slack)));
  }
  if (primeBlocks) {
    const gamma = rational(262,1000), small = rational(8,10000), qLow = rational(1,1000);
    const time = add(short,slack), conductor = add(wheel,sevenLevel);
    positive(sub(sub(one,mul(two,conductor)),time));
    positive(sub(gamma,mul(rational(101,100),sub(add(conductor,time),gamma))));
    positive(sub(sigma2,add(gamma,mul(two,small))));
    positive(sub(sub(one,mul(rational(4),kappa2)),add(mul(two,gamma),mul(rational(4),small))));
    positive(sub(sub(sub(one,cut),mul(two,kappa2)),add(gamma,mul(two,small))));
    positive(sub(one,add(mul(rational(3),gamma),mul(rational(4),small))));
    positive(sub(mul(rational(2000),small),one));
    positive(sub(qLow,mul(rational(4100),slack)));
    positive(sub(kappa,small));
    positive(sub(sub(mul(rational(5,6),kappa),short),mul(two,qLow)));
    positive(sub(theta,sub(one,kappa)));
  }
  const lastPrime = rational(9990,100000), thinTop = rational(9997,100000);
  const matomaki = rational(6002,10000), smallQ = rational(1,1000);
  if (!primeBlocks) positive(sub(sub(one,div(short,lastPrime)),matomaki));
  positive(sub(mul(lastPrime,sub(matomaki,rational(1,2))),smallQ));
  positive(sub(smallQ,mul(rational(41),slack)));
  positive(sub(thinTop,lastPrime));
  positive(sub(one,mul(rational(10),thinTop)));
  positive(sub(mul(rational(14),kappa),one));
  positive(sub(kappa,rational(1,40)));
  const minLength = rational(328,10000);
  if (!primeBlocks) positive(sub(sub(sub(kappa,short),wheel),minLength));
  const band = rational(32,100);
  positive(sub(band,log(div(thinTop,kappa))));
  let tail = rational(0);
  for (let j=11; j<=13; j++) {
    let term = rational((j-2)*(j-3)/2,fac(j));
    for (let i=0; i<j-1; i++) term = mul(term,band);
    tail = add(tail,term);
  }
  const thinCost = div(mul(rational(100),tail),mul(minLength,minLength));
`;
const report = String.raw`
  const net = primeBlocks ? div(margin,two) : sub(div(margin,two),thinCost);
  positive(net);
  outputs.push({window:formatBound(theta), roughness:formatBound(kappa),
    ledger:formatBound(margin),thinCost:primeBlocks ? "covered by the two-prime mean" : formatBound(thinCost),
    net:formatBound(net)});
}
({buchstabCap:formatBound([cap,cap]),cases:outputs});
`;
const result = runInNewContext(arithmetic + proof + ledger + report, { require, cases, primeBlocks, console });
console.log(JSON.stringify(result, null, 2));
