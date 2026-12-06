"""Check common elliptic orders for the two centers in actual 39ed examples."""

from fractions import Fraction
from functools import cache
from math import gcd, isqrt
from random import Random


def factors(n):
    result = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            result.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        result.append(n)
    return result


def is_chen(n):
    return factors(n) == [n] and len(factors(n + 2)) <= 2


def curve_test(modulus, order, triple):
    """The coefficients are (a,x,y), with b determined by the affine point."""
    a, x, y = triple
    b = (y * y - x**3 - a * x) % modulus
    if gcd(2 * y * (4 * a**3 + 27 * b * b), modulus) != 1:
        return False
    inverse = pow(2 * y, -1, modulus)

    @cache
    def psi(n):
        if n <= 2:
            return (0, 1, 2 * y)[n] % modulus
        if n == 3:
            return (3 * x**4 + 6 * a * x*x + 12 * b * x - a*a) % modulus
        if n == 4:
            value = x**6 + 5 * a * x**4 + 20 * b * x**3
            value -= 5 * a*a * x*x + 4 * a * b * x + 8 * b*b + a**3
            return 4 * y * value % modulus
        k = n // 2
        if n % 2:
            return (psi(k + 2) * psi(k)**3 - psi(k - 1) * psi(k + 1)**3) % modulus
        difference = psi(k + 2) * psi(k - 1)**2 - psi(k - 2) * psi(k + 1)**2
        return psi(k) * inverse * difference % modulus

    return psi(order) == 0 and all(
        gcd(psi(order // prime), modulus) == 1 for prime in set(factors(order))
    )


def local_point(modulus, order):
    rng = Random(1009 * modulus + order)
    for _ in range(100000):
        triple = tuple(rng.randrange(modulus) for _ in range(3))
        if curve_test(modulus, order, triple):
            return triple
    raise AssertionError((modulus, order))


def combined_point(q, order):
    left = local_point(q, order)
    right = local_point(q + 6, order)
    modulus = q * (q + 6)
    triple = tuple(
        (x + q * ((y - x) * pow(q, -1, q + 6) % (q + 6))) % modulus
        for x, y in zip(left, right)
    )
    assert curve_test(modulus, order, triple)
    return triple


def primitive_class_number(discriminant):
    result = 0
    for a in range(1, isqrt(-discriminant // 3) + 1):
        for b in range(-a, a + 1):
            top = b*b - discriminant
            if top % (4 * a):
                continue
            c = top // (4 * a)
            if a > c or (b < 0 and (a == c or -b == a)):
                continue
            if gcd(gcd(a, b), c) == 1:
                result += 1
    return result


def weighted_class_number(discriminant):
    result = Fraction(0)
    for f in range(1, isqrt(-discriminant) + 1):
        if discriminant % (f*f):
            continue
        d = discriminant // (f*f)
        if d % 4 not in (0, 1):
            continue
        units = {-3: 6, -4: 4}.get(d, 2)
        result += Fraction(primitive_class_number(d), units)
    return result


def number_of_models(prime, order):
    """Count every nonsingular short Weierstrass equation by its actual points."""
    import numpy as np

    residues = np.arange(prime, dtype=np.int64)
    character = -np.ones(prime, dtype=np.int64)
    character[residues**2 % prime] = 1
    character[0] = 0
    cube = residues**3
    result = 0
    for a in range(prime):
        values = (cube + a * residues + residues[:, None]) % prime
        curve_orders = prime + 1 + character[values].sum(axis=1)
        nonsingular = (4 * a**3 + 27 * residues**2) % prime != 0
        result += int(np.count_nonzero(nonsingular & (curve_orders == order)))
    return result


def phi(n):
    value = n
    for p in set(factors(n)):
        value = value // p * (p - 1)
    return value


def principal_count(q, norm):
    """Enumerate generators x+y*alpha, identifying the two unit multiples."""
    solutions = 0
    ymax = isqrt(4 * norm // (4 * q - 1))
    for y in range(-ymax, ymax + 1):
        square = 4 * norm - (4 * q - 1) * y*y
        z = isqrt(square)
        if z*z == square and (z - y) % 2 == 0:
            solutions += 2 if z else 1
    return solutions // 2


def check_moments(start, stop):
    shifts = ((0, 0), (0, 6), (6, 6))
    exceptional = set()
    direct = set()
    total = 0
    real_example = None
    for q in range(start, stop + 1):
        if q % 6 != 5 or gcd(q * (q + 6), 5) != 1:
            continue
        total += 1
        counts = tuple(principal_count(q, (q+c)*(q+d)) for c, d in shifts)
        assert all(found >= basic for found, basic in zip(counts, (3, 4, 3)))
        if counts != (3, 4, 3):
            direct.add(q)
        elif (real_example is None and q % 30 in (17, 23)
              and len(set(factors(q))) >= 2 and len(set(factors(q + 6))) >= 2
              and all(len(factors(v)) <= 2 for v in (q + 2, q + 8))):
            scale = 7 * q // 6
            low = scale + scale//2 - q + 1
            first = low + (16 - q - low) % 1050
            p = next((x for x in range(first, 2*scale - q + 1, 1050) if is_chen(x)), None)
            if (p is not None and 6 * q > 5 * scale and 8 * (q+6) <= 7 * scale
                    and scale + scale//2 < p+q <= 2 * scale):
                real_example = (scale, q+p, p, q, factors(q), factors(q + 6))

    for c, d in shifts:
        ymax = isqrt(4 * (stop + 6)**2 // (4 * start - 1))
        for y in range(ymax + 1):
            f = y**4 - (2*c + 2*d + 1)*y*y + (c-d)**2
            if f == 0:
                continue
            for small in range(1, isqrt(abs(f)) + 1):
                if f % small:
                    continue
                for u in (small, -small):
                    v = f // u
                    numerator = u + v + 2*y*y - 2*(c+d)
                    if numerator % 4 or (v-u-2*y) % 4:
                        continue
                    q = numerator // 4
                    if start <= q <= stop and q % 6 == 5 and gcd(q*(q+6), 5) == 1:
                        exceptional.add(q)
    assert exceptional == direct
    assert real_example is not None
    print("CM check on", (start, stop), "admissible", total, "exceptional", len(direct),
          "first exceptions", sorted(direct)[:10])
    print("two composite centers with generic class counts (X,n,p,q,factors)", real_example)


def main():
    for q in (17, 23, 47, 53, 347, 353):
        order = q + 2
        assert factors(q) == [q] and factors(q + 6) == [q + 6]
        discriminant = 1 - 4 * q
        hurwitz = weighted_class_number(discriminant)
        models = tuple(number_of_models(p, order) for p in (q, q + 6))
        assert models == ((q - 1) * hurwitz, (q + 5) * hurwitz)
        triple = combined_point(q, order)
        total = models[0] * models[1] * phi(order)**2
        print("q", q, "order", order, "H", hurwitz, "models", models,
              "curve-point certificates", total, "(a,x,y)", triple)

    for q in (347, 353):
        assert is_chen(616 - q) and is_chen(q) and is_chen(q + 6)
        assert 5 * 71 in (q + 2, q + 8)
        print("n", 616, "q", q, "prime order", 71, "(a,x,y)", combined_point(q, 71))

    examples = []
    for q in range(47, 610, 6):
        if q % 30 not in (17, 23) or not is_chen(616 - q):
            continue
        if any(len(factors(v)) > 2 for v in (q + 2, q + 8)):
            continue
        for center in (q, q + 6):
            parts = factors(center)
            if len(parts) < 2:
                continue
            r = parts[0]
            assert r + 1 + isqrt(4 * r) < q + 2
            examples.append((q, center, r, q + 2))
    assert examples
    print("false centers excluded by Hasse at n=616", examples)
    check_moments(6000, 12000)
    scale, q, p = 85279, 73097, 58169
    assert q % 1050 == 647 and (q+p) % 1050 == 16
    assert 6*q > 5*scale and 8*(q+6) <= 7*scale and scale+scale//2 < p+q <= 2*scale
    assert is_chen(p) and factors(q+2) == [13, 5623] and factors(q+8) == [5, 14621]
    assert (factors(q), factors(q+6)) == ([67, 1091], [41, 1783])
    assert tuple(principal_count(q, t) for t in (q*q, q*(q+6), (q+6)**2)) == (3, 4, 3)
    print("hard-row counterexample to the zero-covariance test", scale, q+p, q, p)


if __name__ == "__main__":
    main()
