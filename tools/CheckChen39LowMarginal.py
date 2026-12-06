"""Exact finite checks of the block marginal used in the 39ed low-mode bound."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt, prod


def subsets(items):
    return [frozenset(s) for n in range(len(items) + 1) for s in combinations(items, n)]


def coefficient(tags, blocks, lower):
    excess = [len(tags.intersection(block)) - cap for block, cap in blocks]
    upper_term = all(e <= 0 for e in excess)
    marked_term = lower and max(excess, default=0) <= 1 and excess.count(1) == 1
    return (-1) ** len(tags) if upper_term or marked_term else 0


def hit_probability(tags):
    return prod((Fraction(2, p) for p in tags), start=Fraction(1))


def high_expectations(blocks):
    primes = tuple(p for block, _ in blocks for p in block)
    expected_upper = expected_marked = Fraction(0)
    for hits in subsets(primes):
        probability = hit_probability(hits) * prod(1 - Fraction(2, p) for p in primes if p not in hits)
        counts = [len(hits.intersection(block)) for block, _ in blocks]
        uppers = [sum((-1) ** j * comb(n, j) for j in range(cap + 1))
                  for n, (_, cap) in zip(counts, blocks)]
        marked = sum(comb(n, cap + 1) * prod(uppers[:i] + uppers[i + 1:])
                     for i, (n, (_, cap)) in enumerate(zip(counts, blocks)))
        expected_upper += probability * prod(uppers)
        expected_marked += probability * marked
    return expected_upper, expected_marked


def check_split(blocks, split):
    low, high = blocks[:split], blocks[split:]
    low_primes = tuple(p for block, _ in low for p in block)
    high_primes = tuple(p for block, _ in high for p in block)
    low_sets, high_sets = subsets(low_primes), subsets(high_primes)
    all_sets = [s | h for s in low_sets for h in high_sets]
    direct = {d: coefficient(d, blocks, lower=True) for d in all_sets}
    upper, marked = high_expectations(high)
    assert upper >= 0 and marked >= 0

    marginal = {}
    for s in low_sets:
        marginal[s] = sum(direct[s | h] * hit_probability(h) for h in high_sets)
        expected = upper * coefficient(s, low, lower=True) - marked * coefficient(s, low, lower=False)
        assert marginal[s] == expected and abs(marginal[s]) <= upper + marked

    for k in low_sets:
        full = sum(direct[d] * hit_probability(d - k) for d in all_sets if k <= d)
        folded = sum(marginal[d] * hit_probability(d - k) for d in low_sets if k <= d)
        point_bound = (upper + marked) * prod(1 + Fraction(2, p) for p in low_primes if p not in k)
        assert full == folded and abs(full) <= point_bound
    return len(low_sets)


def physical_rights(scale):
    """Return the total-21 library, its prime branch and the true terminal branch."""
    assert scale**9 < 2**2000
    upper = 7 * scale // 8
    assert 10 * (upper + 6) <= 9 * scale and 9**25000 * scale < 10**25000
    primes = []
    for p in range(2, isqrt(upper + 8) + 1):
        if all(p % r for r in primes if r * r <= p):
            primes.append(p)

    def factor(n):
        out = []
        for p in primes:
            if p * p > n:
                break
            while n % p == 0:
                out.append(p)
                n //= p
        if n > 1:
            out.append(n)
        return out

    broad, prime, terminal = [], [], []
    first = 5 * scale // 6 + 1
    for q in range(first + (347 - first) % 1050, upper + 1, 1050):
        qf, v, t, u5 = (factor(q + shift) for shift in (0, 2, 6, 8))
        all_tags = qf + v + t + u5
        if len(qf) != 1 or 5 not in u5 or len(set(all_tags)) != len(all_tags):
            continue
        if len(v) > 12 or len(u5) - 1 > 12 or len(v) + len(u5) - 1 > 21:
            continue
        if len(t) > 2 or t[0] ** 250 <= scale**23:
            continue
        broad.append(q)
        if len(t) == 1:
            prime.append(q)
            if len(v) <= 2 and len(u5) <= 2:
                terminal.append(q)
    return broad, prime, terminal


def check_smooth_projection():
    low, high = (11, 13, 17), (19, 23)
    blocks = [(low, 2), (high, 0)]
    low_period, high_period = prod(low), prod(high)
    period = low_period * high_period
    supports = subsets(low + high)
    def scaled_coefficients(lower):
        weights = {d: coefficient(d, blocks, lower) for d in supports}
        scaled = {}
        for k in supports:
            ak = sum(weights[d] * hit_probability(d - k) for d in supports if k <= d) / prod(k)
            assert (period * ak).denominator == 1
            scaled[k] = int(period * ak)
        return scaled

    lower_modes = scaled_coefficients(True)
    upper_modes = scaled_coefficients(False)
    smooth = [k for k in supports if k.isdisjoint(high)]
    small_integer = [k for k in supports if prod(k) <= max(low)]

    def spectrum(m, modes, scaled=lower_modes):
        return sum(scaled[k] * prod(p * int(m * (m + 2) % p == 0) - 2 for p in k)
                   for k in modes)

    def block_values(m):
        tags = sum(m * (m + 2) % p == 0 for p in low)
        return 1 - tags + comb(tags, 2), comb(tags, 3)

    def physical(m):
        upper, marked = block_values(m)
        high_hits = sum(m * (m + 2) % p == 0 for p in high)
        return upper * (1 - high_hits) - marked

    upper_high, marked_high = high_expectations([blocks[1]])
    assert upper_high > marked_high >= 0
    differ = negative = 0
    projected = []
    for residue in range(low_period):
        upper, marked = block_values(residue)
        val = (upper_high - marked_high) * upper - upper_high * marked
        direct = sum(physical(m) for m in range(residue, period, low_period))
        assert val == Fraction(direct, high_period)
        assert spectrum(residue, smooth) == period * val
        clean_low = int(all(residue * (residue + 2) % p for p in low))
        assert clean_low <= upper <= clean_low + marked
        assert spectrum(residue, smooth, upper_modes) == period * upper_high * upper
        assert val >= (upper_high - marked_high) * clean_low - upper_high * marked
        differ += spectrum(residue, small_integer) != period * val
        negative += val < 0
        projected.append(int(period * val))
    assert differ and negative

    scale = 10**7
    stocks = physical_rights(scale)
    assert all(stocks) and set(stocks[2]) < set(stocks[1]) < set(stocks[0])
    first = 3 * scale // 2 + 1
    first += (754 - first) % 1050
    checks = 0
    for n in range(first, first + 10 * 1050, 1050):
        for stock in stocks:
            phys_sum = sum(physical(n - q) for q in stock)
            smooth_sum = sum(projected[(n-q) % low_period] for q in stock)
            assert period * phys_sum == sum(spectrum(n-q, supports) for q in stock)
            assert smooth_sum == sum(spectrum(n-q, smooth) for q in stock)
            checks += 1
    print(f"CRT period {period}, {low_period} conditional means, {negative} negative residues,"
          f" {differ} differ from a numerical denominator cutoff")
    print(f"X={scale}, actual right stocks (total-21, prime, terminal) {tuple(map(len, stocks))},"
          f" {checks} physical same-target sums")


if __name__ == "__main__":
    prime_blocks = ((11, 13, 17), (19, 23), (29, 31, 37))
    cases = identities = 0
    for depths in product((0, 2, 4), repeat=len(prime_blocks)):
        blocks = list(zip(prime_blocks, depths))
        for split in range(len(blocks) + 1):
            identities += check_split(blocks, split)
            cases += 1
    print(f"{cases} block splits, {identities} marginal coefficients, {identities} folded coefficients verified")
    check_smooth_projection()
