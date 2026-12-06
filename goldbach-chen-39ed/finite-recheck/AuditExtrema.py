"""Re-enumerate the exact minimum target(s) in each window by four prime sieves and trial division."""

from argparse import ArgumentParser
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STEP = 1050


def primes_to(limit):
    table = bytearray(b"\x01") * (limit + 1)
    table[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            first = p * p
            table[first::p] = bytes((limit - first) // p + 1)
    return [i for i, flag in enumerate(table) if flag]


def factor(n, primes):
    result = []
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            result.append(p)
            n //= p
    if n != 1:
        result.append(n)
    return result


def edge_audit(n, qlo, qhi, primes, q_bound, p_bound):
    count = (qhi - qlo) // STEP + 1
    forms = [(qlo, STEP), (qlo + 6, STEP), ((qlo + 8) // 5, STEP // 5), (n - qlo, -STEP)]
    flags = bytearray(b"\x01") * count
    for first, stride in forms:
        end = first + (count - 1) * stride
        assert min(first, end) > isqrt(max(first, end))
        for prime in primes:
            if prime * prime > max(first, end):
                break
            if stride % prime == 0:
                assert first % prime
                continue
            k = -first * pow(stride, -1, prime) % prime
            if k < count:
                flags[k::prime] = bytes((count - 1 - k) // prime + 1)
    result = []
    for k, flag in enumerate(flags):
        if not flag:
            continue
        q = qlo + k * STEP
        p = n - q
        q2, p2 = factor(q + 2, primes), factor(p + 2, primes)
        if max(len(q2), len(p2)) > 2:
            continue
        assert gcd(q, STEP) == 1
        assert factor(q, primes) == [q] and factor(q + 6, primes) == [q + 6]
        assert factor((q + 8) // 5, primes) == [(q + 8) // 5]
        assert factor(p, primes) == [p]
        restricted = (len(q2) < 2 or q2[-1] > q_bound) and (len(p2) < 2 or p2[-1] > p_bound)
        result.append((n, p, q, "*".join(map(str, p2)), "*".join(map(str, q2)),
                       f"5*{(q + 8) // 5}", int(restricted)))
    return result


def aggregate(path):
    lines = path.read_text(encoding="utf-8-sig").splitlines()
    header = dict(s.split("=") for s in lines[0].split() if "=" in s)
    meta = {k: int(v) for k, v in header.items()}
    cols = [k.strip("# ") for k in lines[1].split("\t")]
    records = [dict(zip(cols, map_value(line.split("\t")))) for line in lines[2:]]
    *slabs, summary = records
    assert summary["section"] == "summary" and summary["count"] == meta["targets"]
    assert all(s["section"] == "slab" and s["slab"] == i for i, s in enumerate(slabs))
    offset = 0
    for s in slabs:
        assert s["first_n"] == meta["first_n"] + offset * STEP
        assert s["count"] > 0
        offset += s["count"]
    assert offset == meta["targets"]
    assert meta["last_n"] == meta["first_n"] + (offset - 1) * STEP
    for mode in ("exact", "restricted"):
        for key in ("total", "below8", "below32"):
            label = f"{mode}_{key}"
            assert sum(s[label] for s in slabs) == summary[label]
        for key, operation in (("min", min), ("max", max)):
            label = f"{mode}_{key}"
            assert operation(s[label] for s in slabs) == summary[label]
        attaining = [s for s in slabs if s[f"{mode}_min"] == summary[f"{mode}_min"]]
        assert sum(s[f"{mode}_min_count"] for s in attaining) == summary[f"{mode}_min_count"]
        assert attaining[0][f"{mode}_min_n"] == summary[f"{mode}_min_n"]
    return meta, summary, slabs


def map_value(row):
    yield row[0]
    yield from map(int, row[1:])


def run(scale, out):
    meta, s, slabs = aggregate(ROOT / f"{scale}-cert.tsv")
    x, qlo, qhi = (meta[key] for key in ("X", "qlo", "qhi"))
    primes = primes_to(isqrt(2 * x + 8) + 1)
    q_bound = isqrt(7 * x // 8 - 4)
    p_bound = isqrt(meta["last_n"] - qlo + 2)
    checked_minima = {
        (key, slab[f"{key}_min_n"])
        for key in ("exact", "restricted") for slab in slabs
        if slab[f"{key}_min"] == s[f"{key}_min"]
    }
    for n in sorted({target for _, target in checked_minima}):
        rows = edge_audit(n, qlo, qhi, primes, q_bound, p_bound)
        for key, count in (("exact", len(rows)), ("restricted", sum(row[-1] for row in rows))):
            assert count >= s[f"{key}_min"]
            if (key, n) in checked_minima:
                assert count == s[f"{key}_min"], f"{key} mismatch for n={n}"
        for row in rows:
            out.write("\t".join(map(str, (x, *row))) + "\n")
        print(f"X={x} n={n} exact={len(rows)} restricted={sum(row[-1] for row in rows)}")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("scales", nargs="+", choices=("small", "large"))
    parser.add_argument("--output", type=Path, default=ROOT / "extrema-witnesses.tsv")
    args = parser.parse_args()
    with args.output.open("w", encoding="utf-8") as out:
        out.write("X\tn\tp\tq\tp_plus_2\tq_plus_2\tq_plus_8\trestricted\n")
        for scale in args.scales:
            run(scale, out)

