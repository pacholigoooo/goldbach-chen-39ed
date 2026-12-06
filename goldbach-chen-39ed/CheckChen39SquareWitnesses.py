"""Classify genuine representations lost by individual squarefree companions."""

import argparse
import json


def prime_data(limit):
    omega = bytearray(limit + 1)
    primes = bytearray(limit + 1)
    prime_squares = bytearray(limit + 1)
    for p in range(2, limit + 1):
        if omega[p]:
            continue
        primes[p] = 1
        if p * p <= limit:
            prime_squares[p * p] = 1
        power = p
        while power <= limit:
            for multiple in range(power, limit + 1, power):
                omega[multiple] += 1
            power *= p
    return primes, prime_squares, omega


def members(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def classify(limit):
    if limit < 4:
        raise ValueError("The interval must include the first target 4.")
    prime, square, omega = prime_data(limit + 8)
    chen = bytearray(limit + 7)
    left = bytearray(limit // 8 + 1)
    clean_left = bytearray(len(left))
    for p in range(2, len(chen)):
        if prime[p] and omega[p + 2] <= 2:
            chen[p] = 1
            if p <= limit:
                byte, bit = divmod(p, 8)
                left[byte] |= 1 << bit
                if not square[p + 2]:
                    clean_left[byte] |= 1 << bit
    left_bits = int.from_bytes(left, "little")
    clean_bits = int.from_bytes(clean_left, "little")
    count = (limit - 4) // 6 + 1
    targets = (((1 << (6 * count)) - 1) // 63) << 4
    missing, missing_clean = targets, targets
    last_q = right_count = 0
    for q in range(2, limit + 1):
        if not (chen[q] and chen[q + 6]):
            continue
        last_q = q
        right_count += 1
        missing &= ~(left_bits << q)
        if not (square[q + 2] or square[q + 8]):
            missing_clean &= ~(clean_bits << q)
        # Every later right endpoint exceeds every remaining target.
        if missing_clean.bit_length() <= q + 1:
            break
    assert missing & ~missing_clean == 0
    essential = {}
    for n in members(missing_clean ^ missing):
        essential[n] = [q for q in range(2, n) if chen[n - q] and chen[q] and chen[q + 6]]
    return {
        "largest_target_allowed": limit,
        "admissible_targets": count,
        "last_right_endpoint_tested": last_q,
        "right_endpoints_tested": right_count,
        "without_any_representation": list(members(missing)),
        "square_required_and_all_right_endpoints": essential,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    options = parser.parse_args()
    print(json.dumps(classify(options.limit), indent=2))
