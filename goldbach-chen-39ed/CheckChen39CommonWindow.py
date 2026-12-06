"""Count genuine 39ed representations in a right window shared by every scale in a range."""

from argparse import ArgumentParser
from array import array
from itertools import accumulate
from math import isqrt

from CheckChen39FiniteCenteredCoverage import prime_and_p2_tables


def packed_flags(flags):
    packed = bytearray((len(flags) + 7) // 8)
    for bit in range(8):
        for index, flag in enumerate(flags[bit::8]):
            packed[index] |= flag << bit
    return int.from_bytes(packed, "little")


def add_hits(columns, hits):
    """Each column stores up to two masks. At each bit position, three ones become one plus a carry."""
    level = 0
    while level < len(columns) and len(columns[level]) == 2:
        a, b = columns[level]
        paired = a ^ b
        columns[level] = [paired ^ hits]
        hits = (a & b) | (paired & hits)
        level += 1
    if level == len(columns):
        columns.append([])
    columns[level].append(hits)


def binary_counts(columns):
    digits = []
    carry = 0
    for entries in columns:
        a = entries[0]
        b = entries[1] if len(entries) == 2 else 0
        paired = a ^ b
        digits.append(paired ^ carry)
        carry = (a & b) | (paired & carry)
    if carry:
        digits.append(carry)
    return digits


def extreme(digits, full, maximum):
    remaining = full
    value = 0
    for bit in reversed(range(len(digits))):
        preferred = digits[bit] if maximum else full ^ digits[bit]
        keep = remaining & preferred
        if keep:
            remaining = keep
        if bool(keep) == maximum:
            value += 1 << bit
    first = (remaining & -remaining).bit_length() - 1
    return value, first, remaining.bit_count()


def trial_prime_table(limit):
    return [p for p in range(2, isqrt(limit) + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def odd_quotient_primes(limit, divisors):
    flags = bytearray(b"\x01") * ((limit + 1) // 2)
    flags[0] = 0
    for d in divisors:
        if d == 2:
            continue
        if d * d > limit:
            break
        first = d * d // 2
        flags[first::d] = bytes((len(flags) - 1 - first) // d + 1)
    return flags


def independent_chen_lane(first, last, divisors, quotient_primes):
    """Check the companion by its divisors through the cube root, including repetitions."""
    assert 5 <= first <= last and first % 6 == last % 6 == 5
    length = (last - first) // 6 + 1
    prime = bytearray(b"\x01") * length
    at_most_two = prime.copy()
    for d in divisors:
        if d < 5:
            continue
        inverse = pow(6, -1, d)
        start = -first * inverse % d
        if first + 6 * start == d:
            start += d
        if start < length:
            prime[start::d] = bytes((length - start - 1) // d + 1)
        if d**3 > last + 2:
            continue
        start = -(first + 2) * inverse % d
        if first + 6 * start + 2 == d:
            start += d
        if start >= length:
            continue
        slots = (length - start - 1) // d + 1
        quotient = (first + 6 * start + 2) // d
        index = quotient // 2
        # Every small prime divisor yields the same decision about Omega <= 2.
        at_most_two[start::d] = quotient_primes[index:index + 3 * slots:3]
    return bytes(a & b for a, b in zip(prime, at_most_two))


def check(scale_low=100_000_000, scale_high=101_000_000):
    assert 12 <= scale_low <= scale_high
    low_q = 5 * scale_high // 6 + 1
    high_q = 7 * scale_low // 8 - 8
    assert low_q <= high_q
    first_n = scale_low + scale_low // 2 + 1
    first_n += (4 - first_n) % 6
    last_n = 2 * scale_high
    last_n -= (last_n - 4) % 6
    target_count = (last_n - first_n) // 6 + 1
    full = (1 << target_count) - 1

    limit = max(high_q + 8, last_n - low_q + 2)
    primes, p2 = prime_and_p2_tables(limit)
    first_q = low_q + (5 - low_q) % 6
    rights = [
        q for q in range(first_q, high_q + 1, 6)
        if primes[q] and primes[q + 6] and p2[q + 2] and p2[q + 8]
    ]
    assert rights
    first_p, last_p = first_n - rights[-1], last_n - rights[0]
    assert first_p > 3 and first_p % 6 == last_p % 6 == 5
    flags = bytes(
        a & b for a, b in zip(primes[first_p:last_p + 1:6], p2[first_p + 2:last_p + 3:6])
    )
    assert len(flags) == (last_p - first_p) // 6 + 1
    left = packed_flags(flags)
    prefix = array("I", accumulate(flags, initial=0))
    del primes, p2
    trial_primes = trial_prime_table(limit)
    quotient_primes = odd_quotient_primes(limit // 5, trial_primes)
    assert flags == independent_chen_lane(first_p, last_p, trial_primes, quotient_primes)
    last_q = high_q - (high_q - 5) % 6
    right_flags = independent_chen_lane(first_q, last_q + 6, trial_primes, quotient_primes)
    assert rights == [first_q + 6 * i for i in range(len(right_flags) - 1)
                      if right_flags[i] and right_flags[i + 1]]

    def omega(number):
        count = 0
        for d in trial_primes:
            if d * d > number:
                break
            while number % d == 0:
                number //= d
                count += 1
        return count + (number > 1)

    def chen(number):
        return omega(number) == 1 and omega(number + 2) <= 2

    assert all(chen(q) and chen(q + 6) for q in rights)
    columns = []
    independent_total = 0
    for q in rights:
        start = (first_n - q - first_p) // 6
        add_hits(columns, (left >> start) & full)
        independent_total += prefix[start + target_count] - prefix[start]
    digits = binary_counts(columns)
    assert sum(mask.bit_count() << bit for bit, mask in enumerate(digits)) == independent_total
    least = extreme(digits, full, maximum=False)
    most = extreme(digits, full, maximum=True)
    for i in {0, target_count - 1, target_count // 2, least[1], most[1]}:
        n = first_n + 6 * i
        table_count = sum(((mask >> i) & 1) << bit for bit, mask in enumerate(digits))
        assert table_count == sum(chen(n - q) for q in rights)
    assert least[0] > 0
    print("scale interval", scale_low, scale_high, "shared q interval", low_q, high_q)
    print("target interval", first_n, last_n, "target count", target_count, "genuine right endpoints", len(rights))
    print("ordered representations", independent_total)
    print("minimum", least[0], "first target", first_n + 6 * least[1], "multiplicity", least[2])
    print("maximum", most[0], "first target", first_n + 6 * most[1], "multiplicity", most[2])
    return (target_count, len(rights), independent_total, least[0], first_n + 6 * least[1],
            least[2], most[0], first_n + 6 * most[1], most[2])


def unrestricted_prefix(limit, small_limit=100_000):
    """Find every failure with n = 4 mod 6, allowing the entire original right range."""
    assert 10 <= small_limit < limit
    last_p = limit - (limit - 5) % 6
    primes, p2 = prime_and_p2_tables(last_p + 2)
    flags = bytes(a & b for a, b in zip(primes[5:last_p + 1:6], p2[7:last_p + 3:6]))
    del primes, p2
    divisors = trial_prime_table(last_p + 2)
    quotient_primes = odd_quotient_primes((last_p + 2) // 5, divisors)
    assert flags == independent_chen_lane(5, last_p, divisors, quotient_primes)
    left = packed_flags(flags)
    target_count = (limit - 4) // 6 + 1
    small_count = (small_limit - 4) // 6 + 1
    missing = (1 << target_count) - 1
    used = 0
    for j in range(len(flags) - 1):
        if not (flags[j] and flags[j + 1]):
            continue
        # p = 5+6i and q = 5+6j give n = 4+6(i+j+1).
        missing &= ~(left << (j + 1))
        used += 1
        if missing.bit_length() <= small_count:
            break
    assert missing.bit_length() <= small_count
    last_q = 5 + 6 * j
    small_primes, small_p2 = prime_and_p2_tables(small_limit + 8)
    chen = bytes(p and q for p, q in zip(small_primes, small_p2[2:]))
    full_rights = [q for q in range(2, small_limit - 1) if chen[q] and chen[q + 6]]
    failures = []
    while missing:
        bit = missing & -missing
        n = 4 + 6 * (bit.bit_length() - 1)
        missing ^= bit
        if not any(chen[n - q] for q in full_rights if q <= n - 2):
            failures.append(n)
    print("unrestricted prefix through", limit, "targets", target_count,
          "short rights used", used, "largest used", last_q, "failures", failures)
    return failures


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--prefix", action="store_true", help="also check all original targets up to 202 million")
    arguments = parser.parse_args()
    assert check() == (8_666_667, 2_037, 1_403_538_407, 10, 165_654_106, 1, 452, 185_777_590, 1)
    if arguments.prefix:
        assert unrestricted_prefix(202_000_000) == [4]
