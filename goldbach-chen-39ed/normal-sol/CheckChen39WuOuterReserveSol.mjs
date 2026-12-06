// Run the existing outward Wu quadratures with an enlarged outer shallow slot.
import fs from "node:fs";

const extra = Number(process.argv[2] ?? "50");
const mesh = Number(process.argv[3] ?? "20");
const part = process.argv[4] ?? "forward";
const [base, middle, rough, pairMesh] = JSON.parse(process.argv[5] ?? "[72000,116000,8400,40]");
const cut = Math.min(327990, 1000000 - Math.ceil(579 * middle / 100));
if (!Number.isSafeInteger(extra) || extra < 0 || extra > 300 ||
    ![20, 40, 100, 200, 250].includes(mesh) || ![40, 100, 200, 250].includes(pairMesh) ||
    !(0 < rough && rough < base && base < middle && 2 * middle <= cut) ||
    [rough, base, middle].some((edge) => !Number.isSafeInteger(edge) || edge % mesh) ||
    (middle - base) % pairMesh) {
  throw new Error("Invalid sieve cutoffs, extra budget, or mesh");
}

function edit(text, before, after) {
  if (!text.includes(before)) throw new Error(`Original certificate changed at ${before}`);
  return text.replace(before, after);
}

const physical = 499980 - extra;

function run(source) {
  return import(`data:text/javascript;base64,${Buffer.from(source).toString("base64")}`);
}

const matchedPairCalculation = `
function matchedPairLower(prices) {
  const step = ${pairMesh};
  const a = BigInt(A);
  const cut = BigInt(LEVEL - 2 * C);
  const baseRate = ceilBig(2n * EULER_HI * a * RATE, EULER_SCALE * cut);
  const harmonicMass = new Map();
  const pairPrice = new Map();
  for (let left = A; left < Y2; left += step) {
    harmonicMass.set(left, logBound(BigInt(min(left + step, Y2)), BigInt(left), false));
  }
  let answer = 0n;
  let accepted = 0;
  for (let x = A; x < B; x += step) {
    const xHigh = min(x + step, B);
    const right = BigInt(xHigh);
    const massX = harmonicMass.get(x);
    const shape = ceilBig(BigInt(EXP) * (right * RATE - a * (RATE + logBound(right, a, false))),
                          a * right);
    for (const [start, stop] of [[x, B], [B, Y2]]) {
      for (let y = start; y < stop; y += step) {
        const yHigh = min(y + step, stop);
        const tag = xHigh + yHigh;
        const buchstab = tag <= CUT ? ceilBig(5616n * RATE, 10000n) : ceilBig(4n * RATE, 7n);
        const inverse = ceilBig(baseRate * shape * buchstab, RATE ** 2n);
        if (!pairPrice.has(tag)) pairPrice.set(tag, asRate(prices.lowerPair(tag)));
        const gain = pairPrice.get(tag) - inverse;
        if (gain <= 0n) continue;
        const symmetry = y === x ? 2n : 1n;
        const massY = harmonicMass.get(y);
        answer += massX * massY * gain / (4n * symmetry * RATE ** 2n);
        ++accepted;
      }
    }
  }
  return {accepted, answer};
}
`;

if (part === "forward") {
  const original = new URL("./CheckChen39WuStreamingSol.mjs", import.meta.url);
  let source = fs.readFileSync(original, "utf8");
  source = edit(source, "const WIDTH = Number(process.argv[3] ?? 20);", `const WIDTH = ${mesh};`);
  source = edit(source, "const C = Number(process.argv[2] ?? 8400);", `const C = ${rough};`);
  source = edit(source, "const A = 72000;", `const A = ${base};`);
  source = edit(source, "const B = 116000;", `const B = ${middle};`);
  source = edit(source, "const CUT = 327990;", `const CUT = ${cut};`);
  source = edit(source, "C !== 8400 || ![20, 40].includes(WIDTH)", "false");
  source = edit(source, "const LEVEL = 499980;", `const LEVEL = ${physical};`);
  source = edit(source, "const EPS = 150;", "const EPS = 12;");
  source = edit(source, "const S_RESERVE = 3000;", "const S_RESERVE = 1500;");
  source = edit(source, "function slots(kappa, d, first, second) {",
    `function slots(kappa, d, first, second) {\n  kappa += ${extra};`);
  source = edit(source, "2 * S_RESERVE > LEVEL - MARGIN", "2 * S_RESERVE > 499980 - MARGIN");
  source = edit(source, "(d + EPS) - LEVEL + 5 * kappa", "(d + EPS) - 499980 + 5 * kappa");
  source = edit(source, "return {s1, s2, s3, s4, s5, reverse, seed, head};",
    "const tripleOnly = ceilBig(three * EULER_HI * 2n * a, EULER_SCALE * BigInt(LEVEL - 2 * C));\n" +
    "  return {s1, s2, s3, s4, s5, reverse, tripleOnly, seed, head};");
  source = edit(source, "const result = score(tables());", matchedPairCalculation +
    `console.log(JSON.stringify({extra:${extra}, physical:${physical}, ` +
    "doubleMarkerLevel:namedLevel(32000,Y2,B)}));\nconst prices = tables();\n" +
    "const result = score(prices);\nconst matched = matchedPairLower(prices);\n" +
    "const matchedHead = result.seed - ceilBig(result.tripleOnly + result.s1 + result.s2 + result.s3, 4n) + matched.answer;\n" +
    "console.log(JSON.stringify({matchedBoxes:matched.accepted, matchedPairs:matched.answer.toString(), matchedHead:matchedHead.toString()}));");
  await run(source);
} else if (part === "reverse") {
  const original = new URL("./CheckChen39WuReversePairSol.mjs", import.meta.url);
  let source = fs.readFileSync(original, "utf8");
  source = edit(source, "const A = 72000n;", `const A = ${base}n;`);
  source = edit(source, "const B = 116000n;", `const B = ${middle}n;`);
  source = edit(source, "const CUT = 327990n;", `const CUT = ${cut}n;`);
  source = edit(source, "const SLOT_RESERVE = 3000n;", "const SLOT_RESERVE = 1500n;");
  source = edit(source, "const EPS = 150n;", "const EPS = 12n;");
  source = edit(source, "function reverseLevel(kappa, low, high) {",
    `function reverseLevel(kappa, low, high) {\n  kappa += ${extra}n;`);
  source = edit(source, "HALF_LEVEL - 2n * rough", `${physical}n - 2n * rough`);
  source = edit(source, "(HALF_LEVEL - 2n * rough)", `(${physical}n - 2n * rough)`);
  source = edit(source, "[8000n, 8400n, 8600n, 8800n, 9000n, 9200n, 10000n]", `[${rough}n]`);
  await run(source);
} else if (part === "short") {
  const original = new URL("../CheckChen39NineFactorShape.cjs", import.meta.url);
  let source = fs.readFileSync(original, "utf8");
  const reports = source.indexOf("const originalMargin");
  if (reports < 0) throw new Error("Cannot locate the original shape harness");
  source = edit(source.slice(0, reports), "const assert = require('node:assert/strict');",
    "import assert from 'node:assert/strict';");
  source += `
    for (const [rank, cutoff] of [[5,400],[6,510],[7,715],[5,425],[6,555]]) {
      const angle = shapeUpper(0, 0, cutoff, rank);
      const fee = (61439714n * angle + 999999999n) / 1000000000n;
      console.log(JSON.stringify({rank, cutoff:cutoff/grid, fee:printDecimal(fee)}));
    }
  `;
  await run(source);
} else {
  throw new Error("Choose forward, reverse or short");
}
