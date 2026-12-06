"""Write the small witness sheet whose arithmetic is checked by the Lean kernel."""

from ast import literal_eval
from math import isqrt
from pathlib import Path

from FourClusterAnchors import factors


def main():
    root = Path(__file__).resolve().parent
    data = (root / "shared-left-spectrum.txt").read_bytes()
    text = data.decode("utf-16" if data.startswith(b"\xff\xfe") else "ascii")
    starts = [[q for _, q in literal_eval(s.split(" ", 1)[1])]
              for s in text.splitlines() if s.startswith("first_by_residue ")]
    centers = sorted({q + 6 * i for k, qs in enumerate(starts, 1)
                      for q in qs for i in range(k + 1)})
    lines = ["import Init", "", "namespace Chen39SpectrumData", "",
             "structure Certificate where", "  value : Nat", "  bound : Nat",
             "  f : Nat", "  fBound : Nat", "  g : Nat", "  gBound : Nat", "",
             "def sheet : List Certificate := ["]
    rows = []
    for q in centers:
        fs = factors(q + 2)
        f, g = (1, fs[0]) if len(fs) == 1 else fs
        rows.append(f"  ⟨{q}, {isqrt(q)}, {f}, {isqrt(f)}, {g}, {isqrt(g)}⟩")
    lines.extend([",\n".join(rows) + "]", "", "def starts : Nat → List Nat"])
    for k, qs in enumerate(starts, 1):
        if qs:
            lines.append(f"  | {k} => [" + ", ".join(map(str, qs)) + "]")
    lines.extend(["  | _ => []", "", "end Chen39SpectrumData", ""])
    (root / "SharedLeftSpectrumData.lean").write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    main()
