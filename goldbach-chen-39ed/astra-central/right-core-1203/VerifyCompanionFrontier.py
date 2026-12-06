"""Verify a companion frontier witness from its integer input tables, without a flow solver."""

import argparse
import json
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROFILE = "allbig:7+bigranks:13+maxlow:10+barelow:8"
PEEL_PREFIX = "peel:8,2,"
CAP = 12
UNIT = 10**18
PRE = 8640275888 + 1249175349 + 4398674542 + 1439253


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load(path):
    return json.loads(path.read_bytes())


def angular_rows(rows, rank):
    require(len(rows) == rank + 1, "wrong angular rank")
    for low, row in enumerate(rows):
        require(len(row) == rank - low + 1, "wrong angular row length")
        require(all(type(v) is int and v >= 0 for v in row), "invalid angular mass")
    return rows


@cache
def peel_fails(rank, low, middle, peel):
    # Exponents in units of 1/2000. Maximize the shortest-prefix sum by first
    # raising the average exponent of the earliest nonempty bin.
    counts = (low, middle, rank - low - middle)
    bounds = ((9, 49), (49, 163), (163, 2000))
    spare = 2000 - sum(n * a for n, (a, _) in zip(counts, bounds))
    remaining, drop, budget = peel
    take = rank - remaining
    if take > drop:
        return True
    if take <= 0 or spare <= 0:
        return False
    prefix = 0
    for n, (a, b) in zip(counts, bounds):
        if not n:
            continue
        added = min(spare, n * (b - a))
        total = n * a + added
        if take <= n:
            return n * prefix + take * total > budget * n
        prefix += total
        take -= n
        spare -= added
    raise ValueError("invalid peel rank")


def forbidden(peel, state_r, state_s, l, m, i, j):
    r, s = state_r % 100, state_s % 100
    if r + s > 21:
        return True
    if peel is not None:
        return (state_r != 110 and state_s != 110 and
                peel_fails(r, l, i, peel) and peel_fails(s, m, j, peel))
    a, b = r - l - i, s - m - j
    return max(a, b) > 7 or a + b > 13 or max(r-l, s-m) > 10 or min(r-l, s-m) > 8


def endpoint_prices(low, ranks, base, tables):
    n = CAP - low + 1
    tail = base[low].copy()
    for table in tables:
        if "other_upper" in table:
            tail = [min(x, y) for x, y in zip(tail, table["other_upper"][low])]
    single = tail[:-1]
    require(len(single) == n and tail[-1] == 0, "invalid suffix table")
    for j, rank in enumerate(ranks):
        if rank > CAP:
            single[j] = 0
        for table in tables:
            if "other_exact" in table:
                v = table["other_exact"][low][j]
                if v is not None:
                    single[j] = min(single[j], v)
            for level, group in table["orders"].items():
                unrestricted = group["unrestricted"]
                global_price = unrestricted[low] if low < len(unrestricted) else None
                if int(level) <= rank:
                    for v in (group["exact"][low][j], global_price):
                        if v is not None:
                            single[j] = min(single[j], v)
                if int(level) <= min(ranks[j:]):
                    v = global_price
                    if v is not None:
                        tail[j] = min(tail[j], v)
    for j in reversed(range(n)):
        tail[j] = min(tail[j], single[j] + tail[j+1])
    for j in range(1, n):
        tail[j] = min(tail[j], tail[j-1])
    return single, tail


def verify(path):
    cert = load(path)
    mode = cert["mode"]
    peel = None
    single_prime = mode == "peel:9,1,32"
    chain = mode == "chain:90,40"
    if chain:
        # For the ordinary states only rank 9 can pass by removing one
        # prime. The separate state 110 already satisfies the two-factor leg.
        peel = (8, 1, 90)
    elif single_prime:
        peel = (9, 1, 32)
    elif mode != PROFILE:
        require(mode.startswith(PEEL_PREFIX), "unsupported profile")
        digits = mode[len(PEEL_PREFIX):]
        require(digits.isascii() and digits.isdigit() and int(digits) > 0, "invalid peel budget")
        peel = (8, 2, int(digits))
    require(cert["extra"], "missing extra mother orders")
    require(bool(cert["smallest"]) == (peel is not None and not single_prime and not chain),
            "unexpected smallest-factor flag")
    split = "split_mother" in cert
    require(split if single_prime or chain else split == bool(cert.get("smallpair")), "missing split angles")
    require(not split or peel is not None, "unexpected split mother data")
    require(not cert["exact"], "standalone exact-middle input not supplied")
    data = load(ROOT.parent / "evening-1202" / "Total21Cells.json")
    extra = load(ROOT / "ExtraCompanionAngles.json")
    masses = {}
    for t in (data, extra):
        require(t["units"] == UNIT and t["mesh"] == 4000, "wrong angular scale")
        for rank, rows in zip(t["orders"], t["mother_upper"], strict=True):
            masses[rank] = angular_rows(rows, rank)
    require(set(masses) == set(range(6, 13)), "missing angular ranks")
    if cert["smallest"] or chain:
        budget = peel[2]
        rows = cert["restricted_mother"]
        if isinstance(rows, dict):
            rows = rows["9"]
        rows = angular_rows(rows, 9)
        if budget >= 49:
            require(all(not any(row) for row in rows[1:]), "restricted mother has a low factor")
        if budget >= 163:
            require(not any(rows[0][1:]), "restricted mother has a middle factor")
        masses[9] = [[min(x,y) for x,y in zip(u,v)] for u,v in zip(masses[9], rows)]
    states = list(range(1, CAP+1))
    all_ten = masses[10]
    if split:
        partition = cert["split_mother"]
        require(set(partition) == {"10","110"}, "unexpected split ranks")
        masses[10] = angular_rows(partition["10"], 10)
        masses[110] = angular_rows(partition["110"], 10)
        if single_prime:
            require(not any(masses[110][0]), "small prime requires a low label")
        if chain:
            for low in (0, 1):
                require(not any(masses[110][low]) and masses[10][low] == all_ten[low],
                        "chain success requires two low labels")
        states.append(110)
    names = cert["prices"]
    require(len(names) == 2 and set(names) == {"SharpCompanionCaps.json", "BuchstabCaps.json"},
            "unexpected endpoint inputs")
    tables = [load(ROOT / name) for name in names]
    for t in (data, extra, *tables):
        require(t["units"] == UNIT and (t["c"],t["B"],t["Y"]) ==
                ("9/2000","49/2000","163/2000"), "wrong input parameters")
    total = checks = 0
    groups = set()
    for l, m, entries in cert["groups"]:
        require(0 <= l <= m <= CAP and (l,m) not in groups, "duplicate or invalid group")
        groups.add((l,m))
        edges = [(r,s,i,j) for r in states for s in states
                 for i in range(r%100-l+1) for j in range(s%100-m+1)
                 if forbidden(peel,r,s,l,m,i,j)]
        checks += len(edges)
        need = {}
        for r,s,i,j in edges:
            for key, rank in (((0,r,i,j),s), ((1,s,j,i),r)):
                need[key] = min(rank % 100, need.get(key,CAP+1))
        paid = {}
        split_prices = {}
        group_fee = 0
        for side,r,i,h,extra_j,unit_cost in entries:
            require(side in (0,1) and r in masses, "invalid endpoint")
            own, other = (l,m) if side == 0 else (m,l)
            key = (side,r,i)
            n = CAP-other+1
            require(key not in paid and 0 <= i <= r%100-own and 0 <= h <= n, "invalid endpoint row")
            require(extra_j == sorted(set(extra_j)) and all(0 <= j < h for j in extra_j),
                    "invalid exact endpoint")
            ranks = [need.get((*key,j),CAP+1) for j in range(n)]
            single, tail = endpoint_prices(other,ranks,data["other_upper"],tables)
            require(unit_cost == tail[h] + sum(single[j] for j in extra_j), "endpoint price mismatch")
            group_fee += masses[r][own][i]*unit_cost
            if split and r in (10,110):
                split_prices[side,r,i] = unit_cost
            paid[key] = set(extra_j).union(range(h,n))
        if split:
            for side,own in enumerate((l,m)):
                for i in range(11-own):
                    prices = [split_prices.get((side,r,i), 0) for r in (10,110)]
                    excess = masses[10][own][i] + masses[110][own][i] - all_ten[own][i]
                    # The two classes partition actual mass. Their common unit
                    # price may therefore be bounded using the unsplit mother.
                    group_fee -= min(prices) * max(excess, 0)
        total += (1 if l == m else 2)*group_fee
        for r,s,i,j in edges:
            require(j in paid.get((0,r,i),()) or i in paid.get((1,s,j),()),
                    f"uncovered group {(l,m)} cell {(r,s,i,j)}")
    require(len(groups) == 91, "missing low-count groups")
    require(cert["den"] == UNIT**2 and cert["numerator"] == total, "total price mismatch")
    net = PRE - (total*10**12 + UNIT**2-1)//UNIT**2
    require(net > 0, "nonpositive certified margin")
    print(f"{mode}: {checks} cells, fee {total}/{UNIT**2}, net >= {net}/10^12")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", nargs="+", type=Path)
    for filename in parser.parse_args().certificates:
        verify(filename)
