"""Integer checks of the short-divisor majorant and its conditional CRT mean."""

from array import array
from fractions import Fraction
from itertools import accumulate, product
from math import comb, isqrt, prod
from pathlib import Path
from runpy import run_path

from CheckChen39LowMarginal import hit_probability, physical_rights, subsets


LOW, MIDDLE, DIVISOR = (11, 13), (17,), (19, 23)
SMALL_PERIOD = prod(LOW)
HIGH_PERIOD = prod(MIDDLE + DIVISOR)
PERIOD = SMALL_PERIOD * HIGH_PERIOD
SUPPORT = subsets(LOW + MIDDLE + DIVISOR)
DIVISOR_WEIGHT = 3


def hits(m, primes):
    return sum(m % p in (0, p - 2) for p in primes)


def upper(count, depth):
    return sum((-1) ** j * comb(count, j) for j in range(depth + 1))


def short_divisors(cap):
    return [s for s in subsets(DIVISOR) if prod(s) <= cap]


def raw_weights(depth, cap):
    # An integer modulus uniquely determines its three prime-factor labels.
    weights = {}
    for lo, mid, large in product(subsets(LOW), subsets(MIDDLE), short_divisors(cap)):
        if len(lo) > depth:
            continue
        support = lo | mid | large
        assert support not in weights
        weights[support] = (-1) ** (len(lo) + len(mid)) * DIVISOR_WEIGHT ** len(large)
        assert abs(weights[support]) <= DIVISOR_WEIGHT ** len(support)
    return weights


def spectrum(weights):
    coeffs = {}
    for k in SUPPORT:
        lifted = sum(v * hit_probability(d - k) for d, v in weights.items() if k <= d)
        scaled = Fraction(PERIOD, prod(k)) * lifted
        assert scaled.denominator == 1
        coeffs[k] = int(scaled)
    return coeffs


def value(m, coeffs):
    return sum(a * prod(p * int(m % p in (0, p - 2)) - 2 for p in k)
               for k, a in coeffs.items())


def check_case(depth, cap, actual):
    coeffs = spectrum(raw_weights(depth, cap))
    modes_low = {k: a for k, a in coeffs.items() if k.issubset(LOW)}
    allowed = short_divisors(cap)

    def high_value(m):
        divisor_sum = sum(DIVISOR_WEIGHT ** len(d) for d in allowed if hits(m, d) == len(d))
        return int(hits(m, MIDDLE) == 0) * divisor_sum

    mean = prod(1 - Fraction(2, p) for p in MIDDLE) * sum(
        DIVISOR_WEIGHT ** len(d) * hit_probability(d) for d in allowed)
    high_values = [high_value(i) for i in range(HIGH_PERIOD)]
    assert sum(high_values) == HIGH_PERIOD * mean
    small_values = [upper(hits(i, LOW), depth) for i in range(SMALL_PERIOD)]
    for r, u in enumerate(small_values):
        # Directly visit the lifted residues, independently of the Fourier coefficients.
        direct = u * sum(high_values[m % HIGH_PERIOD] for m in range(r, PERIOD, SMALL_PERIOD))
        assert Fraction(direct, HIGH_PERIOD) == u * mean
        assert value(r, modes_low) == SMALL_PERIOD * direct

    for n, stock in actual:
        physical = sum(small_values[(n-q) % SMALL_PERIOD] * high_values[(n-q) % HIGH_PERIOD]
                       for q in stock)
        assert sum(value(n-q, coeffs) for q in stock) == PERIOD * physical
        assert sum(value(n-q, modes_low) for q in stock) == (
            PERIOD * mean * sum(small_values[(n-q) % SMALL_PERIOD] for q in stock))
    return mean


def check_divisor_extraction():
    cases = 0
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
    for tags in subsets(primes):
        number = prod(tags)
        for limit, budget in product((3, 5, 7, 11, 13), (2, 3, 4)):
            if number > limit**budget:
                continue
            long = [p for p in tags if p > limit]
            short = sorted(tags - set(long))
            constant = 16 ** (budget + 1)
            candidates = [d for d in subsets(short) if prod(d) <= limit**2]
            direct = sum(constant ** len(d) for d in candidates)
            for ordered in (short, short[::-1]):
                groups = []
                for prime in ordered:
                    if not groups or prod(groups[-1]) * prime > limit**2:
                        groups.append([])
                    groups[-1].append(prime)
                assert all(limit < prod(g) <= limit**2 for g in groups[:-1])
                assert len(long) <= budget and len(groups) <= budget + 1
                richest = max(groups, key=len, default=[])
                assert frozenset(richest) in candidates
                assert 16**len(tags) <= 16**len(long) * constant**len(richest)
            assert 16**len(tags) <= 16**budget * direct
            cases += 1
    # Independently check both branches of the square removal on odd physical inputs.
    spf = list(range(10004))
    for p in range(2, 101):
        if spf[p] == p:
            for m in range(p*p, len(spf), p):
                if spf[m] == m:
                    spf[m] = p

    def factors(m):
        counts = {}
        while m > 1:
            p = spf[m]
            counts[p] = counts.get(p, 0) + 1
            m //= p
        return counts

    squarefree = has_square = 0
    for m in range(3, 10002, 2):
        left, right = factors(m), factors(m + 2)
        assert left.keys().isdisjoint(right)
        factors_pair = left | right
        if any(e > 1 for e in factors_pair.values()):
            for p in factors_pair:
                assert (m * (m+2) % (p*p) == 0) == (m % (p*p) == 0 or (m+2) % (p*p) == 0)
            has_square += 1
        else:
            tau_product = prod(e+1 for e in left.values()) * prod(e+1 for e in right.values())
            assert tau_product**4 == 16**len(factors_pair)
            squarefree += 1
    assert squarefree and has_square
    print(f"{cases} divisor grouping examples in both orders; "
          f"{squarefree} squarefree pairs and {has_square} pairs with a square")


def check_target_moments(stocks):
    primes = LOW + MIDDLE
    period = prod(primes)
    clean = [hits(m, primes) == 0 for m in range(period)]
    concentrated = [1 + prod(LOW)*i for i in range(MIDDLE[0])]
    for stock in [*stocks, concentrated]:
        counts = [sum(clean[(r-q) % period] for q in stock) for r in range(period)]
        assert sum(counts) == len(stock) * prod(p-2 for p in primes)
        pair_count = 0
        for q in stock:
            for other in stock:
                h = q-other
                pair_count += prod(p - len({0, -2 % p, h % p, (h-2) % p}) for p in primes)
        assert sum(k*k for k in counts) == pair_count
        if stock is concentrated:
            assert sum(k > 0 for k in counts) == MIDDLE[0] * prod(p-2 for p in LOW)
            assert set(counts) == {0, MIDDLE[0]-2}
    print(f"Exact target moments for 4 stocks across all {period} residues, including one concentrated stock")


def check_actual_chen(scale, restricted):
    limit = isqrt(2*scale+8)
    sieve = bytearray(b"\x01")*(limit+1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            for v in range(p*p, limit+1, p):
                sieve[v] = 0
    primes = [p for p in range(2, limit+1) if sieve[p]]

    def omega_multiplicity(v):
        count = 0
        for p in primes:
            if p*p > v:
                break
            while v % p == 0:
                count += 1
                v //= p
        return count + int(v > 1)

    def is_chen(v):
        return v > 1 and omega_multiplicity(v) == 1 and omega_multiplicity(v+2) <= 2

    first_q = 5*scale//6+1
    first_q += (347-first_q) % 1050
    complete = [q for q in range(first_q, 7*scale//8+1, 1050) if is_chen(q) and is_chen(q+6)]
    assert set(restricted) <= set(complete)
    first_n = scale+scale//2+1
    first_n += (754-first_n) % 1050
    counts = [sum(is_chen(n-q) for q in complete) for n in range(first_n, 2*scale+1, 1050)]
    assert sum(counts) > 0
    print(f"X={scale}, right row 347, interval (5X/6,7X/8]: {len(complete)} genuinely double-Chen rights; "
          f"target row 754: {sum(k>0 for k in counts)}/{len(counts)} targets hit, "
          f"{sum(counts)} distinct (n,q) pairs, maximum {max(counts)} per target")
    return complete, counts


def check_whole_physical_window(scale, row_right, row_counts):
    # Use the project's independent prime-product sieve, which retains prime squares.
    project = Path(__file__).resolve().parents[1] / "goldbach-chen-39ed"
    existing = run_path(str(project / "check_chen_window.py"))
    chen_table, trial = existing["chen_table"], existing["trial_factors"]
    lower_q, upper_q = 5*scale//6+1, 7*scale//8
    first_n, last_n = scale+scale//2+1, 2*scale
    first_n += (4-first_n) % 6
    last_n -= (last_n-4) % 6
    chen = chen_table(max(upper_q+6, last_n-lower_q))
    existing["check_factor_table"](chen)
    right = [q for q in range(lower_q + (5-lower_q) % 6, upper_q+1, 6) if chen[q] and chen[q+6]]
    assert [q for q in right if q % 1050 == 347] == row_right
    first_row = first_n + (754-first_n) % 1050
    assert [sum(chen[n-q] for q in row_right) for n in range(first_row, last_n+1, 1050)] == row_counts
    target_count = (last_n-first_n)//6+1
    first_p, last_p = first_n-right[-1], last_n-right[0]
    slots = (last_p-first_p)//6+1
    packed = bytearray((slots+7)//8)
    for i in range(slots):
        if chen[first_p+6*i]:
            packed[i//8] |= 1 << (i%8)
    left = int.from_bytes(packed, "little")
    all_targets = (1 << target_count)-1
    covered = pairs = 0
    used = []
    for q in right:
        offset = (first_n-q-first_p)//6
        hits_at_q = (left >> offset) & all_targets
        pairs += hits_at_q.bit_count()
        if hits_at_q & ~covered:
            used.append(q)
            covered |= hits_at_q
    packed_coverage = covered.to_bytes((target_count+7)//8, "little")
    for i in range(target_count):
        n = first_n+6*i
        witnessed = any(chen[n-q] for q in used)
        assert witnessed == bool(packed_coverage[i//8] & (1 << (i%8)))
        if not witnessed:
            assert not any(chen[n-q] for q in right)
    prefix = array("I", accumulate((chen[p] for p in range(first_p, last_p+1, 6)), initial=0))
    offsets = ((first_n-q-first_p)//6 for q in right)
    assert pairs == sum(prefix[offset+target_count]-prefix[offset] for offset in offsets)
    print(f"All physical right rows together: {len(right)} genuine q, {covered.bit_count()}/{target_count} "
          f"eligible targets hit, {pairs} genuine ordered (n,q) pairs; {len(used)} right endpoints "
          f"suffice for that union, largest used {used[-1]}")
    missing = all_targets ^ covered
    while missing:
        bit = missing & -missing
        n = first_n + 6*(bit.bit_length()-1)
        missing ^= bit
        prime_lefts = [n-q for q in right if len(trial(n-q)) == 1]
        assert all(len(trial(p+2)) > 2 for p in prime_lefts)
        # Extend below the physical interval and verify the unrestricted witness by trial division.
        q = lower_q-1-((lower_q-1-5) % 6)
        while q > 3:
            if all(len(trial(t)) == 1 and len(trial(t+2)) <= 2 for t in (n-q, q, q+6)):
                break
            q -= 6
        assert q > 3
        print(f"Restricted miss n={n}; {len(prime_lefts)} in-window prime lefts all have "
              f"Omega(p+2)>2. Outside the interval: p={n-q}, q={q}, q+6={q+6}; "
              f"companion factorizations {trial(n-q+2)}, {trial(q+2)}, {trial(q+8)}")


def main():
    scale = 10**7
    stocks = physical_rights(scale)
    start = 3 * scale // 2 + 1
    start += (754 - start) % 1050
    actual = [(n, stock) for n in range(start, start + 10 * 1050, 1050) for stock in stocks]
    assert all(stocks) and set(stocks[2]) < set(stocks[1]) < set(stocks[0])
    for depth in (0, 2):
        means = [check_case(depth, cap, actual) for cap in (1, 19, 23, 19 * 23)]
        assert means == sorted(set(means))
    print(f"CRT period {PERIOD}; 8 weights, {8*SMALL_PERIOD} lifted means; "
          f"{8*len(actual)} physical convolutions and their smooth projections")
    print(f"X={scale}; actual broad, prime and terminal stock sizes {tuple(map(len, stocks))}")
    check_divisor_extraction()
    check_target_moments(stocks)
    row_right, row_counts = check_actual_chen(scale, stocks[2])
    check_whole_physical_window(scale, row_right, row_counts)


if __name__ == "__main__":
    main()
