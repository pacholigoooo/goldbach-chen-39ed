// Outward Wu head prices with a nonnegative attenuation of genuine short t factors.
import fs from "node:fs";

const [edge, numerator, denominator, mesh] = process.argv.slice(2).map(Number);
if (![20, 40, 100, 200].includes(mesh) || edge <= 8400 || edge > 40000 ||
    edge % mesh || !Number.isInteger(numerator) || !Number.isInteger(denominator) ||
    numerator <= 0 || numerator >= denominator) throw new Error("Invalid soft-sieve parameters");

function edit(text, before, after) {
  if (!text.includes(before)) throw new Error(`Original certificate changed at ${before}`);
  return text.replace(before, after);
}

const original = new URL("./CheckChen39WuStreamingSol.mjs", import.meta.url);
let source = fs.readFileSync(original, "utf8");
source = edit(source, "const WIDTH = Number(process.argv[3] ?? 20);", `const WIDTH = ${mesh};`);
source = edit(source, "const C = Number(process.argv[2] ?? 8400);", "const C = 8400;");
source = edit(source, "C !== 8400 || ![20, 40].includes(WIDTH)", "false");
source = edit(source, "const EPS = 150;", "const EPS = 12;");
source = edit(source, "const S_RESERVE = 3000;", "const S_RESERVE = 1500;");

// Rates returned here have been divided by the common soft/ordinary Euler factor.
const softTable = `
function softTable(linear) {
  const edge = ${edge};
  const grid = WIDTH;
  const p = ${numerator};
  const q = ${denominator};
  const scale = 10n ** 12n;
  const rhs = BigInt(C) ** BigInt(p) * scale ** BigInt(q);
  const outer = BigInt(edge) ** BigInt(p);
  let massLow = 0n, massHigh = scale + 1n;
  while (massHigh - massLow > 1n) {
    const probe = (massHigh + massLow) / 2n;
    if (probe ** BigInt(q) * outer <= rhs) massLow = probe;
    else massHigh = probe;
  }
  const height = (edge - C) / grid;
  const length = 80000 / grid;
  const lower = Array.from({length: length + 1}, () => new Float64Array(height + 1));
  const upper = Array.from({length: length + 1}, () => new Float64Array(height + 1));
  const mass = Array.from({length: height}, (_, j) => {
    const left = BigInt(C + j * grid);
    const right = left + BigInt(grid);
    return [Number(logBound(right, left, false) * BigInt(p) * AS_UNIT / (BigInt(q) * RATE)),
            Number(ceilBig(logBound(right, left, true) * BigInt(p) * AS_UNIT, BigInt(q) * RATE))];
  });
  for (let level = 0; level <= length; ++level) {
    const budget = level * grid;
    if (budget >= C) {
      const s = min(linear.size, floor(budget * linear.mesh, C));
      lower[level][0] = linear.lower[s];
      upper[level][0] = linear.upper[s];
    } else if (budget > 0) {
      upper[level][0] = Number(ceilBig(2n * EULER_HI * BigInt(C) * AS_UNIT,
        EULER_SCALE * BigInt(budget)));
    } else {
      upper[level][0] = Infinity;
    }
    for (let j = 0; j < height; ++j) {
      const residual = level - (C / grid + j + 1);
      const debit = residual > 0 ? ceil(upper[residual][j] * mass[j][1], UNIT) : Infinity;
      const credit = residual > 0 ? floor(lower[residual][j + 1] * mass[j][0], UNIT) : 0;
      lower[level][j + 1] = max(0, lower[level][j] - debit);
      upper[level][j + 1] = max(0, upper[level][j] - credit);
    }
  }
  const side = budget => {
    const level = floor(budget, grid);
    const lo = lower[level][height];
    const hi = upper[level][height];
    return {lower: Number(BigInt(lo) * scale / massHigh),
            upper: Number(ceilBig(BigInt(hi) * scale, massLow)), depth: budget};
  };
  let reverse = null;
  let reverseBudget = null;
  for (let budget = 22000; budget <= 69000; budget += 500) {
    const ratio = ceilBig(2n * EULER_HI * BigInt(A) * BigInt(side(budget).upper) * RATE,
      EULER_SCALE * BigInt(LEVEL - budget) * AS_UNIT);
    if (reverse === null || ratio < reverse) {
      reverse = ratio;
      reverseBudget = budget;
    }
  }
  return {side, reverse, reverseBudget, massLow, massHigh, scale};
}
`;

source = edit(source, "function tables() {", softTable + "\nfunction tables() {");
source = edit(source, "const dickman = dickmanTable();", "const dickman = dickmanTable();\n  const soft = softTable(linear);");
source = edit(source,
  "ordinarySide.concat(KAPPAS).map((depth) => ({\n    lower: linear.lower[model(depth, C)],\n    upper: linear.upper[model(depth, C)],\n    depth\n  }))",
  "ordinarySide.concat(KAPPAS).map(soft.side)");
source = edit(source, "let up = room > 0 ? ceil(gamma * UNIT, room) : Infinity;",
  "let up = room > 0 ? Number(ceilBig(BigInt(ceil(gamma * UNIT, room)) * soft.scale, soft.massLow)) : Infinity;");
source = edit(source, "return {baseUpper, baseLower, marked, lowerPair};",
  "return {baseUpper, baseLower, marked, lowerPair, soft};");
source = edit(source,
  "const reverse = ceilBig(angular * EULER_HI * 2n * a,\n    EULER_SCALE * BigInt(LEVEL - 2 * C));",
  "const reverse = ceilBig(angular * tables.soft.reverse, RATE);");
source = edit(source, "const result = score(tables());",
  "const prices = tables();\nconst result = score(prices);\n" +
  "console.log(JSON.stringify({softLower:prices.soft.massLow.toString(),softUpper:prices.soft.massHigh.toString()," +
  "reversePrice:prices.soft.reverse.toString(),reverseBudget:prices.soft.reverseBudget}));");

try {
  await import(`data:text/javascript;base64,${Buffer.from(source).toString("base64")}`);
} catch (error) {
  console.error(error.stack.replace(/data:text\/javascript;base64,[^:]+/g, original.pathname));
  process.exitCode = 1;
}
