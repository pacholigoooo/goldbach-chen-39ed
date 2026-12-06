"""Check the short-modulus budget, the folded kernels and the rank certificates."""

from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from pathlib import Path
import json
import sys


HERE = Path(__file__).resolve().parent
CORE = HERE.parent / "right-core-1203"
sys.path.insert(0, str(CORE))
import CheckCoupledCenterPrefixes as prefix
from CheckInteriorBase import score


def verify_dispersion_parameters():
    c, eta, hb_epsilon, tau = Q(".0045"), Q(1, 5000), Q(1, 1000), Q(1, 250000)
    conductor_power = Q(1, 5) + 2*hb_epsilon + Q(4, 5)*eta/c
    assert conductor_power < Q(1, 4)
    assert max(2-Q(3, 4)*c, 2-c, Q(3, 2), 1) < 2-Q(".0032")
    assert Q(489, 1000) + eta < Q(490, 1000)
    assert eta/10 - 2*tau > tau
    checked = 0
    for size in range(1, 15):
        for negatives in range(size+1):
            polynomial = [1]
            for bit in [1]*(size-negatives) + [-1]*negatives:
                polynomial = [a+bit*b for a, b in zip(polynomial+[0], [0]+polynomial)]
            signed_sum = size-2*negatives
            for j in range(1, size):
                assert ((j+1)*polynomial[j+1]
                        == signed_sum*polynomial[j] - (size-j+1)*polynomial[j-1])
                checked += 1
    print("character moment recurrences", checked, "conductor exponent ceiling", conductor_power)


def verify_budget():
    prefix.verify_rank_bank()
    unit = 10**18
    before = Q(score(100000, True) - prefix.RANK_FEE_UP, 10**12)
    assert before == Q(1665469265, 10**12)
    level = 489
    terminal = sum(row[level] for row in prefix.axis_prices(12, 6))
    cost = 2 * Q(".05") * Q(terminal, unit)
    for r in range(6, 11):
        for s in range(r, min(21 - r, 12) + 1):
            cost += prefix.full_rank_pair(r, s, level)
    price = (cost * unit).__ceil__()
    lower = before - Q(price, unit)
    assert price == 1427799302965320
    assert lower == Q(237669962034680, unit)
    assert lower / 4 == Q(59417490508670, unit)
    print("coarse-left units 1e-18, prefix fee / bank / quarter",
          price, int(lower * unit), int(lower * unit / 4))


def statistics(x, y):
    """The two inputs count negative Legendre symbols among the actual prefixes."""
    joint = (2 * (x + y) - 11)**2 - 11
    minimum = (2 * x - 6)**2 + (2 * y - 6)**2 - 12
    total = ((4*x*x - 2*x) * (4*y*y - 2*y)
             - 180*x*y + 1044 - 108*(x + y))
    return joint, minimum, total


def verify_ranks():
    cases = set()
    for r, s in product(range(1, 13), repeat=2):
        if r + s > 21:
            continue
        tails = [(5, 5)] if min(r, s) >= 10 else [(5, 6), (6, 5)]
        for h, k in tails:
            i, j = max(0, r-h), max(0, s-k)
            cases.add((r, s, i, j))
    ranges = [[], [], []]
    edges = set()
    for r, s, i, j in sorted(cases):
        K = i + j
        residue_sign = (-1)**(r+s-i-j)
        assert residue_sign == (-1)**(r+s) * (-1)**K
        assert residue_sign >= 1 - 2*int(min(r, s) <= 9)
        if 6 <= min(r, s) <= 9:
            assert residue_sign == -1
        values = ((K-10)*(K-11), (i-5)*(i-6) + (j-5)*(j-6),
                  (i*j-21)*(i*j-24) + 54*(10-K))
        wanted = (min(r, s) <= 9 and r+s <= 20, min(r, s) <= 9, r+s <= 20)
        if K >= 10:
            edges.add((*sorted((r, s)), *sorted((i, j))))
        numerators = [0, 0, 0]
        for x, y in product(range(i+1), range(j+1)):
            multiplicity = comb(i, x) * comb(j, y)
            for index, statistic in enumerate(statistics(x, y)):
                numerators[index] += multiplicity * statistic
        assert tuple(numerators) == tuple((1 << K) * v for v in values)
        for index, (value, present) in enumerate(zip(values, wanted)):
            assert (value > 0) == present and value >= 0
            if present:
                ranges[index].append(value)
    assert edges == {(9, 12, 3, 7), (9, 12, 4, 6),
                     (10, 10, 5, 5), (10, 11, 5, 6)}
    bounds = [(min(row), max(row)) for row in ranges]
    assert bounds == [(2, 110), (2, 60), (4, 1044)]
    print("real rank and prefix configurations", len(cases), "positive ranges", bounds)


def divisor_rows(primes):
    # Rational positive exponents suffice for the exact algebraic test. Divisor
    # selection below uses the actual integer square-root and original X.
    norms = [p.bit_length() for p in primes]
    denominator = sum(norms)
    rows = [(1, 0, 0)]
    for i, (p, norm) in enumerate(zip(primes, norms)):
        rows += [(a*p, mask | (1 << i), weight+norm) for a, mask, weight in rows]
    m = prod(primes)
    return [(a, mask, Q(denominator-2*weight, denominator))
            for a, mask, weight in rows if a*a < m]


def verify_kernels(h, k, de, cutoff):
    hs, ks = divisor_rows(h), divisor_rows(k)
    full = {}
    short = {}
    all_h, all_k = (1 << len(h))-1, (1 << len(k))-1
    for a, mask_h, weight_h in hs:
        for b, mask_k, weight_k in ks:
            weight = weight_h * weight_k / 4
            for flip_h, flip_k in product((0, 1), repeat=2):
                bit_h = mask_h ^ (all_h if flip_h else 0)
                bit_k = mask_k ^ (all_k if flip_k else 0)
                key = bit_h, bit_k
                assert key not in full
                full[key] = (-1)**(flip_h+flip_k) * weight
                if de*a*b <= cutoff:
                    short[key] = full[key]
    assert full[0, 0] == short[0, 0] == Q(1, 4)
    def square_mass(primes):
        norms = [p.bit_length() for p in primes]
        return Q(2**(len(primes)-1) * sum(v*v for v in norms), sum(norms)**2)
    assert sum(v*v for v in full.values()) == square_mass(h) * square_mass(k) / 4
    # Check the positive interpretation on an actual small prime modulus,
    # distinct from every factor used in this particular physical row.
    ell = next(l for l in (1009, 1013, 1021) if all(p % l for p in h+k))
    def inert(primes):
        return sum(1 << i for i, p in enumerate(primes) if pow(p, (ell-1)//2, ell) == ell-1)
    neg_h, neg_k = inert(h), inert(k)
    value = sum(v * (-1)**((a & neg_h).bit_count() + (b & neg_k).bit_count())
                for (a, b), v in full.items())
    def unique_value(primes, negative):
        if negative.bit_count() != 1:
            return Q(0)
        norms = [p.bit_length() for p in primes]
        return Q(2**(len(primes)-1) * norms[negative.bit_length()-1], sum(norms))
    assert value == unique_value(h, neg_h) * unique_value(k, neg_k)
    return len(short) < len(full)


def integer_root(value, degree):
    lo = 0
    hi = 1 << ((value.bit_length() + degree-1)//degree)
    while lo + 1 < hi:
        mid = (lo + hi)//2
        if mid**degree <= value:
            lo = mid
        else:
            hi = mid
    return lo


def verify_physical_rows():
    data = json.loads((CORE / "ActualCenterSupport.json").read_bytes())
    cutoff = integer_root(data["X"]**489, 1000)
    count = trimmed = 0
    for target in data["targets"]:
        for point in target["rights"]:
            left, right = sorted(point["factor_q"]), sorted(point["factor_q6"])
            assert prod(left) == point["q"] and prod(right) == point["q"]+6
            tails = [(5, 5)] if min(len(left), len(right)) >= 10 else [(5, 6), (6, 5)]
            choices = []
            for th, tk in tails:
                i, j = max(0, len(left)-th), max(0, len(right)-tk)
                choices.append((prod(left[:i])*prod(right[:j]), i, j))
            de, i, j = min(choices)
            assert de <= cutoff
            trimmed += verify_kernels(left[i:], right[j:], de, cutoff)
            count += 1
    assert count == 10 and trimmed > 0
    print("saved physical rights / genuinely truncated Fourier supports", count, trimmed)


if __name__ == "__main__":
    verify_dispersion_parameters()
    verify_budget()
    verify_ranks()
    verify_physical_rows()
