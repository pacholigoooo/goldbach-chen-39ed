"use strict";

const { readFileSync } = require("node:fs");
const { join } = require("node:path");

// Use the existing outward-rounded formulas with the retuned constants.
let source = readFileSync(join(__dirname, "fast-sol", "chen39_wu_short_margin.cjs"), "utf8");
const trimmed = process.argv.includes("--trimmed");

function replace(before, after) {
  if (!source.includes(before)) throw new Error("Missing certificate fragment: " + before);
  source = source.replace(before, after);
}

replace("const sieveGrid = 65_536;", "const sieveGrid = 131_072;");
replace("const integrationSteps = 32_768;", "const integrationSteps = 131_072;");
source = source.replaceAll("6 * grid", "8 * grid").replaceAll("6n * scale", "8n * scale");
replace("const options = process.argv.slice(2);", 'const options = process.argv.slice(2).filter(option => option !== "--trimmed");');
replace("rational(9707, 10_000)", trimmed ? "rational(97018, 100_000)" : "rational(97024, 100_000)");
replace("rational(958, 1000)", trimmed ? "rational(95650, 100_000)" : "rational(95660, 100_000)");
replace("sub(theta, rational(1, 2));", trimmed ? "rational(47016, 100_000);" : "rational(47022, 100_000);");
replace("rational(4719, 10_000)", trimmed ? "rational(470994, 1_000_000)" : "rational(471055, 1_000_000)");
replace("rational(4684, 10_000)", trimmed ? "rational(467369, 1_000_000)" : "rational(467440, 1_000_000)");
replace("rational(9473, 20_000)", trimmed ? "rational(472806, 1_000_000)" : "rational(472865, 1_000_000)");
replace("const kappa = div(level, rational(6));", trimmed
  ? "const kappa = rational(averaged ? 73287 : 74563, 1_000_000);"
  : "const kappa = rational(averaged ? 73347 : 74540, 1_000_000);");
replace("rational(averaged ? 112 : 111, 1000)", trimmed
  ? "rational(averaged ? 112970 : 113527, 1_000_000)" : "rational(averaged ? 112970 : 113317, 1_000_000)");
replace("rational(averaged ? 314 : 313, 1000)", trimmed
  ? "rational(averaged ? 320750 : 317201, 1_000_000)" : "rational(averaged ? 320750 : 317282, 1_000_000)");
replace("rational(averaged ? 272 : 271, 1000)", trimmed
  ? "rational(averaged ? 270078 : 267085, 1_000_000)" : "rational(averaged ? 270165 : 267385, 1_000_000)");
if (trimmed) {
  replace("const fiveEnd = sub(level, twiceK);", "const fiveEnd = rational(averaged ? 319500 : 316260, 1_000_000);\nassert(sub(sub(level, twiceK), fiveEnd)[0] > 0n && sub(fiveEnd, twiceK2)[0] > 0n);");
}
replace("G[0] = div(f(rational(6)), kappa);", "G[0] = div(f(div(level, kappa)), kappa);");
replace("const omegaBound = rational(4, 7);\nassert(log(rational(7, 4))[1] < omegaBound[0]);", `
const omegaBound = rational(351, 625);
const buchstabGrid = 65_536n;
const firstCell = buchstabGrid * 199n / 50n;
const lastCell = firstCell + buchstabGrid;
const upper = new BigInt64Array(Number(lastCell) + 1);

// u*omega(u) is 1 on [1,2], with derivative (u-1)*omega(u-1)/(u-1) above 2.
// The numerator is increasing. Use its right endpoint and the left denominator.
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

// Both four-label regions have their Buchstab argument above 199/50.
const fourTagCap = sub(level, mul(two, kappa));
const minimumArgument14 = div(sub(one, add(fourTagCap, mul(two, kappa2))), kappa2);
const minimumArgument13 = div(sub(one, mul(rational(4), kappa2)), kappa2);
assert(sub(minimumArgument14, rational(199, 50))[0] > 0n);
assert(sub(minimumArgument13, rational(199, 50))[0] > 0n);

// Check the strict analytic margins in the retuning.
const rho = rational(averaged ? 252 : 247, 1000);
assert(sub(rho, sub(level, mul(rational(3), kappa)))[0] > 0n);
assert(sub(rho, kappa2)[0] > 0n && sub(sigma2, rho)[0] > 0n);
assert(sub(add(mul(rational(3), sigma1), kappa), one)[0] > 0n);
assert(sub(add(add(mul(two, sigma1), sigma2), kappa2), one)[0] > 0n);
assert(sub(sub(level, sigma1), mul(two, kappa))[0] > 0n);
if (averaged) {
  assert(sub(kappa, mul(rational(6, 5), sub(one, theta)))[0] > 0n);
  assert(sub(theta, sub(one, kappa))[0] > 0n);
} else {
  assert(sub(sub(theta, rational(1, 2)), level)[0] > 0n);
  const wuCofactorLimit = sub(div(sub(mul(rational(5), theta), rational(3)), two), rational(1, 10_000));
  assert(sub(wuCofactorLimit, sub(one, kappa))[0] > 0n);
  assert(sub(rational(94050, 100_000), mul(two, level))[0] > 0n);
}
console.log("Buchstab bound on the unit interval:", formatBound([maxOmega, maxOmega]));
`);

if (trimmed) {
  replace("rational(1, 10_000));\n  assert(sub(wuCofactorLimit", "rational(5, 1_000_000));\n  assert(sub(wuCofactorLimit");
  replace("rational(94050, 100_000)", "rational(94036, 100_000)");
}
eval(source);
