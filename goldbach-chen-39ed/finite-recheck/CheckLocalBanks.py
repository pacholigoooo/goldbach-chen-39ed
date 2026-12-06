"""Verify primality by Lucas certificates, then check simultaneous wheel compatibility."""

from functools import cache
from math import gcd, prod
from pathlib import Path

from sympy import factorint

ROOT = Path(__file__).resolve().parent
FILES = {347: "right347.txt", 353: "right353.txt", 647: "hard-rights.txt", 653: "right653.txt"}
max_generator = 0


@cache
def factors(n):
    proposed = {int(p): int(e) for p, e in factorint(n).items()}
    if any(p < 2 or e < 1 for p, e in proposed.items()) or prod(p**e for p, e in proposed.items()) != n:
        raise ArithmeticError(f"Product mismatch for {n}")
    return proposed


@cache
def prove_prime(n):
    global max_generator
    if n == 2:
        return
    if n < 2 or not n % 2:
        raise ArithmeticError(f"Composite input {n}")
    f = factors(n - 1)
    for p in f:
        prove_prime(p)
    for base in range(2, min(n, 10000)):
        if pow(base, n - 1, n) == 1 and all(gcd(pow(base, (n - 1) // p, n) - 1, n) == 1 for p in f):
            max_generator = max(base, max_generator)
            return
    raise ArithmeticError(f"Could not certify {n}")


def main():
    for row, name in FILES.items():
        rights = [int(q) for q in (ROOT / name).read_text(encoding="ascii").splitlines()]
        assert rights == sorted(set(rights)) and all(q % 1050 == row for q in rights)
        assert all(2500000648547 <= q <= 2501313218897 for q in rights)
        for q in rights:
            prove_prime(q)
            prove_prime(q + 6)
            for n in (q + 2, q + 8):
                f = factors(n)
                if sum(f.values()) > 2:
                    raise ArithmeticError(f"Too many factors in {n}")
                for p in f:
                    prove_prime(p)
        print(f"row={row} rights={len(rights)} q_min={rights[0]} q_max={rights[-1]}")
    count = {row: 0 for row in FILES}
    patterns = {}
    for a in range(4, 1050, 6):
        eligible = tuple(row for row in FILES if gcd((a - row) * (a - row + 2), 1050) == 1)
        assert eligible
        for row in eligible:
            count[row] += 1
        patterns[eligible] = patterns.get(eligible, 0) + 1
    assert sum(patterns.values()) == 175
    print("compatible_target_rows", count)
    print("wheel_patterns", sorted(patterns.items()))
    print(f"distinct_primes_proved={prove_prime.cache_info().currsize} max_Lucas_base={max_generator}")


if __name__ == "__main__":
    main()

