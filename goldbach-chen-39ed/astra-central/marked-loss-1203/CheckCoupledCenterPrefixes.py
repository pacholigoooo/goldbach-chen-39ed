from fractions import Fraction as Q
from functools import cache, lru_cache
from math import ceil, factorial, floor, prod
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parent / "right-core-1203"
sys.path.insert(0, str(HERE / "weight"))
sys.path.insert(0, str(CORE))
from CheckInteriorMinimumFees import MESH, SCALE, lower_rank_curve
from Chen39CompanionInverseCertificate import ratio_log_upper
from VerifyCompanionFrontier import angular_rows, endpoint_prices

GRID = 1000
HARMONIC = 10**12
UNITS = 10**18
C = Q(".0045")
B = Q(".0245")
LOW_UP = Q(".02451")
PIVOT_MIN = 25
THRESHOLDS = range(155, 333)
BASE_NUM = 8640275888 + 1249175349 + 4398674542 + 1439253
RANK_FEE_UP = 12840006293
BASE_DOWN = Q(BASE_NUM - RANK_FEE_UP, 10**12)


def verify_rank_bank():
    cert = json.loads((HERE / "CoupledCenterRank21.json").read_bytes())
    base = json.loads((CORE.parent / "evening-1202/Total21Cells.json").read_bytes())
    extra = json.loads((CORE / "ExtraCompanionAngles.json").read_bytes())
    assert cert["mode"] == "total21" and cert["extra"] and not cert["smallest"]
    assert not cert["exact"] and "split_mother" not in cert
    assert cert["prices"] == ["SharpCompanionCaps.json", "BuchstabCaps.json"]
    tables = [json.loads((CORE / name).read_bytes()) for name in cert["prices"]]
    for table in (base, extra, *tables):
        assert table["units"] == UNITS
        assert tuple(Q(table[k]) for k in ("c", "B", "Y")) == (C, B, Q(".0815"))
    masses = {k: angular_rows(xs, k) for table in (base, extra)
              for k, xs in zip(table["orders"], table["mother_upper"], strict=True)}
    paid_total = checks = 0
    seen = set()
    for low1, low2, entries in cert["groups"]:
        assert 0 <= low1 <= low2 <= 12 and (low1, low2) not in seen
        seen.add((low1, low2))
        edges = [(r, s, i, j) for r in range(max(low1, 1), 13)
                 for s in range(max(low2, 1), 13) if r+s > 21
                 for i in range(r-low1+1) for j in range(s-low2+1)]
        lowest, paid = {}, {}
        for r, s, i, j in edges:
            for key, rank in (((0,r,i,j),s), ((1,s,j,i),r)):
                lowest[key] = min(lowest.get(key, 13), rank)
        subtotal = 0
        for side, rank, i, h, singles, price in entries:
            assert side in (0, 1) and rank in masses
            low, other = (low1, low2) if side == 0 else (low2, low1)
            n = 13-other
            key = side, rank, i
            assert key not in paid and 0 <= i <= rank-low and 0 <= h <= n
            assert singles == sorted(set(singles)) and all(0 <= j < h for j in singles)
            needed = [lowest.get((*key, j), 13) for j in range(n)]
            exact, tail = endpoint_prices(other, needed, base["other_upper"], tables)
            assert price == sum(exact[j] for j in singles) + tail[h]
            subtotal += masses[rank][low][i] * price
            paid[key] = set(singles).union(range(h,n))
        for r,s,i,j in edges:
            assert j in paid.get((0,r,i), ()) or i in paid.get((1,s,j), ())
        checks += len(edges)
        paid_total += (1 if low1 == low2 else 2)*subtotal
    assert len(seen) == 91 and checks == 22387
    assert cert["den"] == UNITS**2 and cert["numerator"] == paid_total
    assert ceil(Q(10**12*paid_total, UNITS**2)) == RANK_FEE_UP
    print("rank21 physical cells", checks, "fee up / 1e12", RANK_FEE_UP)


@cache
def cap_rows(rank):
    """Reverse price for a physical axis of exact rank and exact low count."""
    tables = [json.loads((CORE / name).read_text(encoding="utf8")) for name in
              ("SharpCompanionCaps.json", "ConditionalCaps.json", "BuchstabCaps.json")]
    rows = []
    for low in range(rank + 1):
        choices = []
        for table in tables:
            assert table["units"] == UNITS
            assert Q(table["B"]) == B and Q(table["c"]) == C
            for lower_order in range(7, rank + 1):
                row = table["orders"].get(str(lower_order))
                if not row:
                    continue
                if low < len(row["unrestricted"]):
                    bound = row["unrestricted"][low]
                    if bound is not None:
                        choices.append(bound)
                if low < len(row["exact"]):
                    exact = row["exact"][low][:rank-low+1]
                    if len(exact) == rank-low+1 and None not in exact:
                        choices.append(sum(exact))
            if "other_upper" in table:
                choices.append(table["other_upper"][low][0])
        rows.append(min(choices))
    return rows


@cache
def cell(i, lower, upper):
    lo, hi = max(lower, Q(i, GRID)), min(upper, Q(i + 1, GRID))
    return ceil(HARMONIC * ratio_log_upper(hi / lo)) if lo < hi else 0


def pack(poly, width):
    return int.from_bytes(b"".join(c.to_bytes(width, "little") for c in poly), "little")


@lru_cache(maxsize=128)
def mixed_coefficients(pivot, low, high):
    """Two labelled colors. Coefficients have no factorial denominator yet."""
    small = [cell(i, C, LOW_UP) for i in range(ceil(LOW_UP * GRID))]
    large = [cell(i, B, Q(pivot + 1, GRID)) for i in range(pivot + 1)]
    cap = sum(small)**low * sum(large)**high
    width = max(1, (cap.bit_length() + 7)//8)
    length = low*(len(small)-1) + high*(len(large)-1) + 1
    small_int = pack(small, width)**low if low else 1
    large_int = pack(large, width)**high if high else 1
    raw = (small_int*large_int).to_bytes(width*length, "little")
    return tuple(int.from_bytes(raw[i:i+width], "little") for i in range(0, len(raw), width))


@cache
def axis_prices(rank, tail):
    """Integer upper for every exact low count and each strict prefix threshold."""
    prefix = rank-tail
    assert 1 <= prefix and LOW_UP < Q(PIVOT_MIN, GRID)
    hist = [[0]*(GRID+1) for _ in range(rank+1)]
    curve = lower_rank_curve(tail+1, ceil(Q(MESH*GRID, PIVOT_MIN)))
    for i in range(PIVOT_MIN, (GRID+tail-1)//tail):
        pivot_mass = cell(i, Q(i, GRID), Q(i+1, GRID))
        for low in range(prefix):
            high = prefix-low-1
            denominator = SCALE * HARMONIC**prefix * factorial(low) * factorial(high)
            for j, coefficient in enumerate(mixed_coefficients(i, low, high)):
                if not coefficient:
                    continue
                lower = i+j
                upper = min(GRID-tail*i, lower+prefix)
                if lower > upper or upper < PIVOT_MIN*prefix:
                    continue
                curve_index = (MESH*(GRID-lower) + i-1)//i
                numerator = UNITS*pivot_mass*coefficient*curve[curve_index]*GRID
                bot = denominator*(GRID-upper)
                hist[low][upper] += (numerator+bot-1)//bot
    for row in hist:
        for i in range(GRID-1, -1, -1):
            row[i] += row[i+1]
    return hist


def joint_bound(rank1, rank2, tail1, tail2, level, choices):
    """One oriented rank pair, counting the 10/10 symmetric direction just once."""
    caps1, caps2 = cap_rows(rank1), cap_rows(rank2)
    a, b = axis_prices(rank1, tail1), axis_prices(rank2, tail2)
    symmetric = rank1 == rank2 and tail1 == tail2
    cost = 0
    for low1 in range(rank1+1):
        start = low1 if symmetric else 0
        for low2 in range(start, rank2+1):
            use = (v for v in choices if level-v in THRESHOLDS)
            best = min(a[low1][v]*caps2[low2] + b[low2][level-v]*caps1[low1]
                       for v in use)
            cost += (2 if symmetric and low1 != low2 else 1)*best
    return Q(cost, UNITS**2)


@cache
def maximum_prefix(rank, tail, low):
    prefix = max(0, rank-tail)
    if prefix <= low:
        return prefix*B
    return low*B + (prefix-low)*(1-low*B)/(rank-low)


def price_for_assignment(rank1, rank2, low1, low2, tail1, tail2, level):
    """Upper on one actual low-count pair, either mother for its own prefix."""
    maximum1 = maximum_prefix(rank1, tail1, low1)*GRID
    maximum2 = maximum_prefix(rank2, tail2, low2)*GRID
    if maximum1 + maximum2 <= level:
        return 0
    m1, m2 = max(0, rank1-tail1), max(0, rank2-tail2)
    a = axis_prices(rank1, tail1)[low1] if m1 else ()
    b = axis_prices(rank2, tail2)[low2] if m2 else ()
    p1, p2 = cap_rows(rank1)[low1], cap_rows(rank2)[low2]
    # A threshold at or beyond the physical maximum has zero debit.
    return min((a[v]*p2 if m1 and v < maximum1 else 0)
               + (b[level-v]*p1 if m2 and level-v < maximum2 else 0)
               for v in range(26*m1, level-26*m2+1))


def full_rank_pair(rank1, rank2, level):
    tails = [(5, 5)] if rank1 >= 10 else [(5, 6), (6, 5)]
    cost = 0
    for low1 in range(rank1+1):
        start = low1 if rank1 == rank2 else 0
        for low2 in range(start, rank2+1):
            best = min(price_for_assignment(rank1,rank2,low1,low2,t,u,level)
                       for t,u in tails)
            multiplicity = 1 if (rank1,low1) == (rank2,low2) else 2
            cost += multiplicity*best
    return Q(cost, UNITS**2)


def all_ranks(level):
    # If one rank is at most five, only the other rank twelve can exceed the cap.
    terminal_angle = sum(row[level] for row in axis_prices(12,6))
    small = 2*Q(".05")*Q(terminal_angle, UNITS)
    costs = [small]
    for r in range(6,11):
        costs.append(sum(full_rank_pair(r,s,level) for s in range(r,min(21-r,12)+1)))
    fee = sum(costs)
    print(f"all ranks level {level}/1000, minimum ranks <=5,6,7,8,9,10,"
          " debits up / 1e18", *(ceil(v*UNITS) for v in costs))
    print("all ranks total up and net down / 1e18",
          ceil(fee*UNITS), floor((BASE_DOWN-fee)*UNITS), flush=True)
    assert fee < BASE_DOWN


def verify_existing_examples():
    data = json.loads((CORE / "ActualCenterSupport.json").read_bytes())
    checked = 0
    for target in data["targets"]:
        for point in target["rights"]:
            left, right = sorted(point["factor_q"]), sorted(point["factor_q6"])
            assert prod(left) == point["q"] and prod(right) == point["q"] + 6
            tails = [(5,5)] if min(len(left),len(right)) >= 10 else [(5,6),(6,5)]
            modulus = min(prod(left[:max(0,len(left)-t)])*prod(right[:max(0,len(right)-u)])
                          for t,u in tails)
            assert modulus**500 < data["X"]**143
            checked += 1
    print("existing physical factor lists with joint exponent < .286", checked)


def main():
    verify_rank_bank()
    for level in (499, 490):
        equal = joint_bound(10, 10, 5, 5, level, THRESHOLDS)
        unequal = 2*joint_bound(10, 11, 5, 5, level, THRESHOLDS)
        fee = equal + unequal
        print(f"level {level}/1000  10/10 up {ceil(UNITS*equal)}"
              f"  10/11 incl reverse up {ceil(UNITS*unequal)}"
              f"  total up {ceil(UNITS*fee)}  net down {floor(UNITS*(BASE_DOWN-fee))}"
              "  (units 1e-18)", flush=True)
        if level == 499:
            assert fee < BASE_DOWN
    print("rank21 base down", BASE_DOWN)
    for level in (499,490):
        all_ranks(level)
    verify_existing_examples()


if __name__ == "__main__":
    main()

