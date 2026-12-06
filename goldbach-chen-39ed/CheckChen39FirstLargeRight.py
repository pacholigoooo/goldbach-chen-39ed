"""Certify the least true right endpoint for one hard-row target, using exact integers."""

from math import gcd, prod

from CheckChen39RightEnergy import factors, primes_up_to


TARGET = 100_218_289_739_447_266
FIRST_RIGHT = 554_627
PRIMES = primes_up_to(FIRST_RIGHT + 8)
PRIME_SET = set(PRIMES)

# Each tuple gives a Lucas witness and the full prime factorization of p - 1.
LUCAS = {
    100_218_289_738_892_639: (13, (2, 50_109_144_869_446_319)),
    50_109_144_869_446_319: (13, (2, 17, 149, 273253, 36198191)),
    36198191: (7, (2, 5, 7, 181, 2857)),
    3_232_848_056_093_311: (3, (2, 3, 5, 613, 175793804029)),
    175793804029: (10, (2, 2, 3, 3, 4363, 1119221)),
    1119221: (2, (2, 2, 5, 107, 523)),
}


def certified_prime(n):
    if n <= FIRST_RIGHT + 8:
        return n in PRIME_SET
    a, divisors = LUCAS[n]
    return (prod(divisors) == n - 1 and all(certified_prime(p) for p in divisors)
            and pow(a, n - 1, n) == 1 and all(
                gcd(pow(a, (n - 1) // p, n) - 1, n) == 1 for p in set(divisors)))


def proved_composite(n):
    """Only a witness rejecting primality is used in this routine."""
    if n % 2 == 0:
        return n > 2
    d = n - 1
    while d % 2 == 0:
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17):
        if n <= a:
            break
        x = pow(a, d, n)
        if x == 1:
            continue
        e = d
        while e < n - 1 and x != n - 1:
            x = x*x % n
            e *= 2
        if x != n - 1:
            return True
    return False


def has_three_factors(m):
    for p in PRIMES:
        if p**3 > m:
            break
        if m % p == 0:
            return proved_composite(m // p)
    return False


def isolating_class(small):
    """Use one CRT class to exclude every smaller genuine right, keeping the anchor admissible."""
    residue, modulus = 16, 1050
    survivors = [(q, sum((residue-q+2) % d == 0 for d in (5, 25, 7)))
                 for q in small if q < FIRST_RIGHT and gcd(residue-q, modulus) == 1]
    survivors = [(q, count) for q, count in survivors if count < 2]
    for prime in PRIMES:
        if prime <= 7:
            continue
        if not survivors:
            break
        def cost(a):
            return sum((5 if count == 0 else 1) if (a-q+2) % prime else int(count == 0)
                       for q, count in survivors if (a-q) % prime)
        allowed = (a for a in range(prime) if (a-FIRST_RIGHT) % prime and (a-FIRST_RIGHT+2) % prime)
        a = min(allowed, key=cost)
        residue += modulus * ((a-residue)*pow(modulus, -1, prime) % prime)
        modulus *= prime
        survivors = [(q, count + int((a-q+2) % prime == 0)) for q, count in survivors
                     if (a-q) % prime and count + int((a-q+2) % prime == 0) < 2]
    assert not survivors and gcd((residue-FIRST_RIGHT)*(residue-FIRST_RIGHT+2), modulus) == 1
    for q in small:
        if q == FIRST_RIGHT or gcd(residue - q, modulus) > 1:
            continue
        g = gcd(residue - q + 2, modulus)
        assert g > 1 and any(g % p == 0 and p < g for p in PRIMES if p <= prime)
    return residue, modulus


def check():
    assert TARGET % 1050 == 16 and TARGET // 2 + TARGET // 4 < TARGET <= 2 * (TARGET // 2)
    small = [q for q in PRIMES if q <= FIRST_RIGHT and q + 6 in PRIME_SET
             and len(factors(q + 2, PRIMES)) <= 2 and len(factors(q + 8, PRIMES)) <= 2]
    negative = [0, 0, 0]
    for q in small:
        if q == FIRST_RIGHT:
            continue
        p = TARGET - q
        if p > 3 and p % 3 == 0:
            negative[0] += 1
        elif proved_composite(p):
            negative[1] += 1
        elif has_three_factors(p + 2):
            negative[2] += 1
        else:
            raise ValueError(f'Uncertified candidate {q}')
    p = TARGET - FIRST_RIGHT
    assert FIRST_RIGHT in small and certified_prime(p)
    assert p + 2 == 31 * 3_232_848_056_093_311 and certified_prime(3_232_848_056_093_311)
    assert factors(FIRST_RIGHT + 2, PRIMES) == [19, 29191]
    assert factors(FIRST_RIGHT + 8, PRIMES) == [5, 110927]
    assert sum(negative) + 1 == len(small)
    assert sum(q % 6 == 5 and q <= 513047 for q in small) == 1370
    print('right endpoints tested:', len(small), 'negative by 3, other composite, companion:', negative)
    print('least genuine right:', FIRST_RIGHT, 'left:', p)
    print('isolating class, modulus:', *isolating_class(small))


if __name__ == '__main__':
    check()
