"""Small, independent enumeration of three primitive norms and two class parities."""

from math import gcd, isqrt


def prime_factors(n):
    result = []
    ell = 2
    while ell * ell <= n:
        if n % ell == 0:
            result.append(ell)
            while n % ell == 0:
                n //= ell
        ell += 1
    if n > 1:
        result.append(n)
    return result


def primitive_representations(m):
    count = 0
    for y in range(1, isqrt(m) + 1):
        if m % 4 == 1:
            square = m - 4 * y * y
        elif m % 8 == 3:
            square = m - 2 * y * y
        else:
            square = m + 2 * y * y
        if square <= 0:
            continue
        x = isqrt(square)
        if x * x == square and gcd(x, y) == 1 and (m % 8 != 7 or x > 2 * y):
            count += 1
    return count


def order_class_number(d):
    count = 0
    for a in range(1, isqrt((-d) // 3) + 1):
        for b in range(-a + (a + 1) % 2, a + 1, 2):
            numerator = b * b - d
            if numerator % (4 * a):
                continue
            c = numerator // (4 * a)
            if a > c or b < 0 and (abs(b) == a or a == c):
                continue
            if gcd(gcd(a, abs(b)), c) == 1:
                count += 1
    return count


def check(limit=12000):
    tested = 0
    for m in range(3, limit + 1, 2):
        primes = prime_factors(m)
        allowed = {1, 5} if m % 4 == 1 else {1, 3} if m % 8 == 3 else {1, 7}
        expected = 2**(len(primes) - 1) if all(p % 8 in allowed for p in primes) else 0
        assert primitive_representations(m) == expected, ('norm', m)
        if m % 6 != 5:
            continue
        h = order_class_number(-m if m % 4 == 3 else -3 * m)
        if m % 4 == 1:
            assert h % 2 == 0
            h //= 2
        assert h % 2 == expected % 2 == (len(primes) == 1), ('class', m, h)
        tested += 1
    print(f'All {(limit - 1) // 2} odd m from 3 to {limit} have the predicted primitive '
          f'norm count; all {tested} relevant order-class parities equal prime-power support.')


if __name__ == '__main__':
    check()
