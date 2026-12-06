"""Small, deterministic checks for the published archive. No external packages."""
import csv
import hashlib
import json
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
E = ROOT / "evidence/small-right"
F = ROOT / "goldbach-chen-39ed/finite-recheck"


def check(test, description):
    if not test:
        raise ValueError(description)


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        path = ROOT / name
        check(path.resolve().is_relative_to(ROOT) and name not in seen, name)
        check(digest(path) == expected, "SHA-256 mismatch for " + name)
        seen.add(name)
    check({"README.md", "LICENSE", "docs/catalogue.tsv", "scripts/verify.py"} <= seen,
          "incomplete checksum list")
    print(f"SHA-256 hashes match for {len(seen)} listed files.")


def factors(n):
    check(n >= 1, "positive factorization input required")
    values = []
    k = 2
    while k * k <= n:
        while n % k == 0:
            values.append(k)
            n //= k
        k = 3 if k == 2 else k + 2
    if n > 1:
        values.append(n)
    return values


def chen(p):
    return p >= 2 and factors(p) == [p] and len(factors(p + 2)) <= 2


def anchors():
    choices = (5, 11, 17, 23, 41, 107)
    check(all(chen(q) and chen(q + 6) for q in choices), "bad endpoint")
    rows = Counter()
    for b in range(4, 1050, 6):
        q = next(q for q in choices if gcd((b - q) * (b - q + 2), 1050) == 1)
        rows[q] += 1
    check([rows[q] for q in choices] == [75, 60, 20, 10, 5, 5], "row counts")
    print("All six right endpoints and the 175 residue assignments match.")


def prefix():
    for n, expected in [(4, []), (10, [5, 7]), (226, [47])]:
        found = [q for q in range(n + 1) if chen(q) and chen(q + 6) and chen(n - q)]
        check(found == expected, f"unexpected q at {n}")
    a = read(F / "twenty-billion-prefix.json")
    b = read(F / "twenty-billion-independent.json")
    for key in ("top", "targets", "seed_count", "capped_counts"):
        check(a[key] == b[key], key)
    check(a["top"] == 20_000_000_000, "prefix end")
    check(a["targets"] == (a["top"] - 4) // 6 + 1 == sum(a["capped_counts"]), "total")
    check(a["capped_counts"] == [1, 1, 1, 3_333_333_330], "saturated counts")
    check(a["last_below_three"] == 226 and a["last_zero"] == 4, "last exceptions")
    check(digest(F / "twenty-billion-windows.csv") ==
          "bc10e2a30a60fd0bece93a0566755657879814181b2798285884dede37371da8", "segments")
    print("Small witnesses and both stored 20-billion summaries match. No full rescan.")


def fermat():
    p, q = 658636756469, 841363243997
    check(p + q == 1500000000466 and (p + q) % 1050 == 16 and chen(p), "left side")
    check(factors(p + 2) == [977, 674142023], "left companion")
    check(factors(q + 2) == [47, 44101, 405917], "three factors")
    check(factors(q + 8) == [5, 168272648801], "other companion")
    ts = (q, q + 6, (q + 8) // 5, (q + 2) // 47)
    check(all(factors(t) == [t] for t in ts[:3]), "first three centers")
    check(pow(2, prod(t - 1 for t in ts), prod(ts)) == 1, "joint Fermat test")
    check(pow(2, ts[3] - 1, ts[3]) != 1, "single Fermat test")
    print("Joint Fermat false positive confirmed with exact trial division.")


def receipts():
    meta = read(E / "source-digests.json")
    for name, fields in meta.items():
        check(digest(E / (name + ".json")) == fields["certificate_sha256"], name)
    for name, bound in (("wuRectangle96732", "0.00165604"),
                        ("wuRectangleAlmost95232", "0.00119693")):
        record = read(E / (name + ".json"))
        pars = record["pars"]
        level = Fraction(pars.get("b6", pars["a"]), 1_000_000)
        result = (Fraction(record["sieve"]["forwardAndThree"][0])
                  - Fraction(record["volumeUpper"]) / (2 * level))
        check(result == Fraction(record["marginLower"]) > Fraction(bound), name)
    print("Certificate digests and the two rational margin subtractions match.")


def samples():
    bank = defaultdict(set)
    with (E / "tables/consecutive_right_hits.csv").open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            e, j, i, q = (int(row[key]) for key in ("e", "j", "i", "q"))
            check(e in (256, 1024) and 0 <= j < {256: 17500, 1024: 1750}[e], "index")
            check(q == 6 * (i + j) + 5 and q not in bank[e, j], "duplicate or offset")
            bank[e, j].add(q)
    for e, seen, total, triples in [(256, 17500, 52500, 17500), (1024, 1520, 3529, 836)]:
        values = [len(qs) for (bits, _), qs in bank.items() if bits == e]
        check((len(values), sum(values), sum(v >= 3 for v in values)) ==
              (seen, total, triples), f"{e} sample statistics")
    print("56,029 large-sample rows have consistent offsets and counts. Primality not replayed.")


if __name__ == "__main__":
    manifest()
    anchors()
    prefix()
    fermat()
    receipts()
    samples()

