"use strict";

const {readFileSync} = require("node:fs");
const {join} = require("node:path");

// Keep the established outward-rounded recurrences and integrands.
let source = readFileSync(join(__dirname, "fast-sol", "chen39_wu_short_margin.cjs"), "utf8");
const options = process.argv.slice(2);
if (options.length && (options.length !== 1 || options[0] !== "--split")) {
  throw new Error("Usage: node CheckChen39ShortProductMomentImprovement.cjs [--split]");
}
const splitLevels = options.length === 1;
function replace(before, after) {
  if (!source.includes(before)) throw new Error("Missing certificate fragment: " + before);
  source = source.replace(before, after);
}

replace("const sieveGrid = 65_536;", "const sieveGrid = 131_072;");
replace("const integrationSteps = 32_768;", "const integrationSteps = 131_072;");
source = source.replaceAll("6 * grid", "8 * grid").replaceAll("6n * scale", "8n * scale");

const parameterStart = source.indexOf("const options =");
const parameterEnd = source.indexOf("const G = {};");
if (parameterStart === -1 || parameterEnd <= parameterStart) {
  throw new Error("Missing certificate parameter block");
}
source = source.slice(0, parameterStart) + `
const averaged = true;
const splitLevels = ${splitLevels};
const theta = rational(splitLevels ? 95400 : 95515, 100_000);
const level = rational(splitLevels ? 469325 : 470092, 1_000_000);
const tripleLevel = level;
const nearTripleLevel = rational(splitLevels ? 465492 : 466354, 1_000_000);
const fourTagLevel = rational(splitLevels ? 474117 : 474763, 1_000_000);
const kappa = rational(splitLevels ? 73300 : 72950, 1_000_000);
const kappa2 = rational(splitLevels ? 113900 : 113880, 1_000_000);
const sigma1 = rational(splitLevels ? 318140 : 319250, 1_000_000);
const sigma2 = rational(splitLevels ? 264960 : 266255, 1_000_000);
const rho = rational(252, 1000);
const cut = rational(324, 1000);
const floorFactor = rational(splitLevels ? 732 : 729, 10_000);
const fiveEnd = rational(splitLevels ? 318780 : 318890, 1_000_000);
const tripleSwitchFactor = div(two, tripleLevel);
const tripleNearFactor = div(two, nearTripleLevel);
const fourTagSwitchFactor = div(two, fourTagLevel);
const omegaBound = rational(351, 625);

function greater(x, y) {
  assert(sub(x, y)[0] > 0n);
}
const shortness = sub(one, theta);
const betaAt = b => sub(theta, mul(two, b));
greater(betaAt(level), div(shortness, rational(3)));
greater(betaAt(tripleLevel), div(shortness, rational(3)));
greater(betaAt(nearTripleLevel), div(shortness, two));
greater(betaAt(fourTagLevel), div(shortness, rational(8)));
const conductorSpare = rational(1, 10_000);
greater(sub(one, add(div(shortness, two), conductorSpare)), mul(rational(3), cut));
greater(sub(one, add(div(shortness, rational(4)), conductorSpare)), mul(rational(8), kappa2));
greater(kappa, floorFactor);
greater(floorFactor, mul(rational(6, 5), shortness));
greater(cut, sigma1);
greater(rational(1, 3), cut);
greater(sigma1, sigma2);
greater(sigma2, rational(1, 4));
greater(sigma2, rho);
greater(rho, kappa2);
greater(kappa2, kappa);
greater(rho, sub(level, mul(rational(3), kappa)));
greater(add(mul(rational(3), sigma1), kappa), one);
greater(add(add(mul(two, sigma1), sigma2), kappa2), one);
greater(sub(level, sigma1), mul(two, kappa));
greater(fiveEnd, mul(two, kappa2));
greater(sub(level, mul(two, kappa)), fiveEnd);
greater(rho, sub(fiveEnd, kappa));

const ladder = [];
if (splitLevels) {
  const margin = rational(8, 1_000_000);
  for (let power = 3n; power <= 13n; power++) {
    const ticks = ((power - 1n) * 999_880n - 46_000n) / (power * (power - 1n));
    const endpoint = rational(ticks, 1_000_000);
    const localLevel = sub(div(sub(theta, div(shortness, rational(power))), two), margin);
    greater(betaAt(localLevel), add(div(shortness, rational(power)), margin));
    greater(sub(one, add(div(shortness, rational(power - 1n)), conductorSpare)),
      mul(rational(power), endpoint));
    if (ladder.length) greater(ladder.at(-1).endpoint, endpoint);
    ladder.push({power, endpoint, localLevel});
  }
}

function varying(integrand, start, end, lowestPower) {
  let result = rational(0);
  let left = start;
  for (const {power, endpoint, localLevel} of ladder.slice().reverse()) {
    if (power < lowestPower) break;
    const right = endpoint[0] < end[0] ? endpoint : end;
    if (right[0] <= left[0]) continue;
    result = add(result, mul(div(two, localLevel), integral(integrand, left, right)));
    left = right;
  }
  if (left[0] < end[0]) {
    if (lowestPower !== 3n) throw new Error("Missing four-label interval in the ladder");
    result = add(result, mul(tripleNearFactor, integral(integrand, left, end)));
  }
  return result;
}

const buchstabStart = rational(199, 50);
greater(div(sub(one, add(fiveEnd, mul(two, kappa2))), kappa2), buchstabStart);
greater(div(sub(one, mul(rational(4), kappa2)), kappa2), buchstabStart);

// u*omega(u) is one on [1,2]; its derivative is omega(u-1) above 2.
const buchstabGrid = 65_536n;
const firstCell = buchstabGrid * 199n / 50n;
const lastCell = firstCell + buchstabGrid;
const upper = new BigInt64Array(Number(lastCell) + 1);
upper.fill(scale, Number(buchstabGrid), Number(2n * buchstabGrid) + 1);
for (let i = 2n * buchstabGrid; i < lastCell; i++) {
  const previous = i - buchstabGrid;
  upper[Number(i + 1n)] = upper[Number(i)] + ceilDiv(upper[Number(previous + 1n)], previous);
}
let maxOmega = 0n;
for (let i = firstCell; i < lastCell; i++) {
  const cap = ceilDiv(upper[Number(i + 1n)] * buchstabGrid, i);
  assert(cap <= omegaBound[0]);
  if (cap > maxOmega) maxOmega = cap;
}
console.log("Buchstab bound on the unit interval:", formatBound([maxOmega, maxOmega]));

` + source.slice(parameterEnd);

replace("G[0] = div(f(rational(6)), kappa);", "G[0] = div(f(div(level, kappa)), kappa);");
replace("const fiveEnd = sub(level, twiceK);", "");
replace(
  "G[7] = mul(tripleSwitchFactor, integral(t => thirdPrime(t, t), sigma1, rational(1, 3)));\n" +
  "G[8] = mul(tripleSwitchFactor, integral(t => thirdPrime(t, t), sigma2, rational(1, 3)));",
  splitLevels
    ? `G[7] = varying(t => thirdPrime(t, t), sigma1, rational(1, 3), 3n);
G[8] = varying(t => thirdPrime(t, t), sigma2, rational(1, 3), 3n);`
    : `const nearTripleCharge = mul(tripleNearFactor, integral(t => thirdPrime(t, t), cut, rational(1, 3)));
G[7] = add(mul(tripleSwitchFactor, integral(t => thirdPrime(t, t), sigma1, cut)), nearTripleCharge);
G[8] = add(mul(tripleSwitchFactor, integral(t => thirdPrime(t, t), sigma2, cut)), nearTripleCharge);`,
);
if (splitLevels) {
  replace("mul(tripleSwitchFactor, integral(t => thirdPrime(t, sigma1), kappa, sigma1))",
    "varying(t => thirdPrime(t, sigma1), kappa, sigma1, 3n)");
  replace("mul(tripleSwitchFactor, integral(t => thirdPrime(t, sigma2), kappa2, sigma2))",
    "varying(t => thirdPrime(t, sigma2), kappa2, sigma2, 3n)");
  replace("G[13] = mul(mul(fourTagSwitchFactor, div(omegaBound, two)), integral(t => {",
    "G[13] = mul(div(omegaBound, two), varying(t => {");
  replace("G[14] = mul(mul(fourTagSwitchFactor, omegaBound), integral(t => {",
    "G[14] = mul(omegaBound, varying(t => {");
  replace("}, kappa, kappa2));\n\nG[14]", "}, kappa, kappa2, 5n));\n\nG[14]");
  replace("}, kappa, kappa2));\n\nconst gross", "}, kappa, kappa2, 5n));\n\nconst gross");
}
replace("fourTagLevel: formatBound(fourTagLevel)", `nearTripleLevel: formatBound(nearTripleLevel),
    ...(splitLevels ? {bands: ladder.map(({power, endpoint, localLevel}) =>
      [Number(power), formatBound(endpoint), formatBound(localLevel)])} : {fourTagLevel: formatBound(fourTagLevel)})`);

eval(source);
