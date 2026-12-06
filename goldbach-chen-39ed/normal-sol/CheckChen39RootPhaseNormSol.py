"""Export exact finite checks for the adjacent-root phase identities."""

import argparse
import json
from math import gcd
from pathlib import Path


def prime_factors(value):
    factors = []
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            factors.append(divisor)
            value //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if value > 1:
        factors.append(value)
    return factors


def roots_of_one(modulus):
    prime_powers = {}
    for prime in prime_factors(modulus):
        prime_powers[prime] = prime_powers.get(prime, 1) * prime
    roots = [0]
    for prime_power in prime_powers.values():
        complement = modulus // prime_power
        idempotent = complement * pow(complement, -1, prime_power)
        roots = [
            (root + sign * idempotent) % modulus
            for root in roots
            for sign in (-1, 1)
        ]
    return sorted(roots)


def centered(value, modulus):
    residue = value % modulus
    return residue - modulus if 2 * residue > modulus else residue


def phase_norm(m, c, x, y, a=1, b=1):
    t = m + c
    k = centered(a * x * t - b * y * m, m * t)
    linear = c * (a**2 - b**2)
    numerator = k**2 - linear * m - c**2 * a**2
    parameter, remainder = divmod(numerator, m * t)
    assert remainder == 0 and parameter >= 0
    assert (2 * parameter * m + c * parameter + linear) ** 2 - 4 * parameter * k**2 == (
        c**2 * (parameter - (a + b) ** 2) * (parameter - (a - b) ** 2)
    )
    if a == b == 1:
        assert 4 * k**2 - parameter * (2 * m + c) ** 2 == c**2 * (4 - parameter)
    return k, parameter


def certify_equal_coefficients(limit):
    report = {}
    cached_roots = {
        m: roots_of_one(m) for m in range(5, limit + 9, 2)
    }
    for m in range(5, min(limit, 199) + 1, 2):
        assert cached_roots[m] == [x for x in range(m) if (x * x - 1) % m == 0]

    for c in (2, 4, 6, 8):
        root_pairs = 0
        nontrivial_pairs = 0
        moduli = 0
        for m in range(5, limit + 1, 2):
            if gcd(m, c) != 1:
                continue
            t = m + c
            moduli += 1
            for x in cached_roots[m]:
                for y in cached_roots[t]:
                    k, parameter = phase_norm(m, c, x, y)
                    root_pairs += 1
                    both_trivial = x in (1, m - 1) and y in (1, t - 1)
                    assert (parameter in (0, 4)) == both_trivial
                    if not both_trivial:
                        nontrivial_pairs += 1
                        assert k * k >= m * t + c * c
        report[str(c)] = {
            "checked_modulus_pairs": moduli,
            "checked_root_pairs": root_pairs,
            "root_pairs_with_a_nontrivial_root": nontrivial_pairs,
        }
    return report


def certify_unequal_coefficients_witness():
    scale = 28_209_591
    n = 56_409_262
    q = 23_978_153
    t = q + 6
    p = n - q
    u = (q + 2) // 5
    v = q + 8
    assert scale + scale // 2 < n <= 2 * scale
    assert q % 1050 == 353 and n % 1050 == 112
    assert n % 30 == 22 and n % 7 not in (1, 3)
    assert 5 * scale // 6 < q - 6 and t <= 7 * scale // 8
    assert 5 * u == q + 2
    assert prime_factors(p) == [p] and prime_factors(p + 2) == [p + 2]
    assert prime_factors(u) == [u]
    assert prime_factors(q) == [41, 239, 2447]
    assert prime_factors(t) == [31, 79, 9791]
    assert prime_factors(v) == [67, 357883] and 67**400 > scale**69

    a = 11
    b = 5
    x = 8_721_109
    y = 9_595_181
    assert gcd(6 * a * b, q * t) == 1
    assert (x * x - 1) % q == (y * y - 1) % t == 0
    assert x not in (1, q - 1) and y not in (1, t - 1)
    k, parameter = phase_norm(q, 6, x, y, a, b)
    assert k == 117_522 and parameter == 0
    return {
        "scale": scale,
        "n": n,
        "p": p,
        "p_plus_2": p + 2,
        "q": q,
        "q_plus_6": t,
        "U": u,
        "V": v,
        "a": a,
        "b": b,
        "root_q": x,
        "root_q_plus_6": y,
        "centered_numerator": k,
        "parameter": parameter,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=12000)
    parser.add_argument("--output", type=Path)
    arguments = parser.parse_args()
    if arguments.limit < 5:
        parser.error("--limit must be at least 5")
    report = {
        "status": "finite exact integer checks passed",
        "largest_first_modulus": arguments.limit,
        "equal_coefficients_by_shift": certify_equal_coefficients(arguments.limit),
        "unequal_coefficients_original_B353_witness": certify_unequal_coefficients_witness(),
    }
    encoded = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if arguments.output is not None:
        arguments.output.write_text(encoded, encoding="utf-8", newline="\n")
    print(encoded, end="")


if __name__ == "__main__":
    main()
