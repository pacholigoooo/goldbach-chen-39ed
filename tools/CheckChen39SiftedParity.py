"""Compare direct residue-class densities and the proposed local Fourier coefficients.

Rational marks stand for log(prime). Both formulae are linear in these marks.
The checker uses Ramanujan sums to keep every equality exact, including for
denominators divisible by a prime square.
"""

from fractions import Fraction
from functools import cache
from math import comb, factorial, gcd, lcm, prod


W = 210
B = 11
BASE = Fraction(-7, 5)


@cache
def factors(n):
    result = []
    p = 2
    while p * p <= n:
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent:
            result.append((p, exponent))
        p += 1
    if n != 1:
        result.append((n, 1))
    return tuple(result)


@cache
def phi(n):
    return prod((p - 1) * p ** (a - 1) for p, a in factors(n))


def mark(p):
    return 2 * p.bit_length() + p % 7


@cache
def principal(m):
    return BASE - sum(Fraction(mark(p), p) for p, _ in factors(m) if W % p)


def root(period, left):
    slope, offset = (W, B) if left else (5 * W, 5 * B - 2)
    return (-offset * pow(slope, -1, period)) % period if period > 1 else 0


def local_ramanujan(p, a, k):
    return (p**a if k % p**a == 0 else 0) - (
        p ** (a - 1) if k % p ** (a - 1) == 0 else 0
    )


def ramanujan(n, k):
    return prod(local_ramanujan(p, a, k) for p, a in factors(n))


@cache
def densities(e, r):
    """Compute AP masses before any Fourier decomposition, including nonunits."""
    period = lcm(e, r)
    m = W * period
    rows = [Fraction(0)] * r
    for i in range(root(e, False), period, e):
        common = gcd(B + W * i, m)
        if common == 1:
            value = 2 * principal(m) / phi(m)
        elif factors(common) == ((common, 1),):
            value = Fraction(2 * mark(common), common * phi(m // common))
        else:
            value = Fraction(0)
        rows[i % r] += value
    return rows


def direct_frame(e, r, k):
    return sum(weight * ramanujan(r, k - i)
               for i, weight in enumerate(densities(e, r)) if weight)


def predicted_frame(e, r, k):
    fs = factors(r)
    squares = [p for p, a in fs if a == 2]
    if gcd(r, W) != 1 or any(a > 2 for _, a in fs) or len(squares) > 1:
        return Fraction(0)
    if squares and e % squares[0] == 0:
        return Fraction(0)

    h = r // (squares[0] ** 2) if squares else r
    u = h // gcd(e, h)
    phase_sum = 1
    for p, _ in factors(h):
        natural = e % p != 0
        phase_sum *= (-1 if natural else 1) * local_ramanujan(
            p, 1, k - root(p, natural)
        )
    scale = Fraction(2 * phase_sum, phi(W * e) * phi(u))
    if squares:
        p = squares[0]
        sq_phase = local_ramanujan(p, 2, k - root(p * p, True))
        return -scale * Fraction(mark(p) * sq_phase, p * (p - 1))
    return scale * (principal(W * e) - sum(mark(p) for p, _ in factors(u)))


def dickman_interval(step, endpoint, scale):
    """Monotone left/right Riemann bounds from u*rho(u) = integral_(u-1)^u rho."""
    lower = [scale] * (step + 1)
    upper = [scale] * (step + 1)
    lower_sum = (step - 1) * scale
    upper_sum = step * scale
    location = Fraction(endpoint) * step
    left, right = location.__floor__(), location.__ceil__()
    for k in range(step + 1, right + 1):
        lower.append(lower_sum // (k - 1))
        upper.append((upper_sum + k - 1) // k)
        lower_sum += lower[k] - lower[k - step + 1]
        upper_sum += upper[k] - upper[k - step]
    return Fraction(lower[right], scale), Fraction(upper[left], scale)


def simplex_harmonic_upper(a, width, k, cells=192, affine=True):
    """Upper integral of a reciprocal product on the unit simplex.

    Each decreasing factor is rounded upwards at the left endpoint of its
    grid cell. Integrate the affine weight or the plain volume exactly.
    """
    scale = 10**12
    slope = width / a
    axis = []
    for j in range(cells):
        value = scale / (1 + slope * j / cells)
        axis.append(-(-value.numerator // value.denominator))
    powers = [1]
    for _ in range(k):
        new = [0] * cells
        for j, value in enumerate(powers):
            for i in range(cells - j):
                new[i + j] += value * axis[i]
        powers = new
    power = k + int(affine)
    total = 0
    for j, value in enumerate(powers):
        volume = sum((-1)**h * comb(k, h) * max(cells - j - h, 0)**power
                     for h in range(k + 1))
        assert volume >= 0
        total += value * volume
    return Fraction(total, factorial(power) * cells**power * scale**k)


def check_physical_signs():
    from CheckChen39CompanionFibers import ROWS, TAG, X, certified_arithmetic, check_rows

    check_rows()  # Includes center sorting and the true factors of v+8.
    _, integer = certified_arithmetic()
    marks = (11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083,
             11087, 11093, 11113, 11117)
    cells = (
        (16000000081527271262497911702603370214407860044799262233849029799946006,
         2217485082599464241209, True),
        (15880000088005705202830245067555586181066624309089238304037412878053606,
         2217485084522731614859, False),
    )
    for target, last, crowded_positive in cells:
        assert X + X//2 < target <= 2*X and target % 30 == 16
        for positive, v in ((True, ROWS[1][1]), (False, ROWS[3][1])):
            assert (v + 8) % TAG == 0
            p = target - v
            assert X < 2*p <= 2*X and p % 1050 == 53
            w = (p + 2) // 5
            assert w % 210 == 11 and gcd(w, v) == 1 and integer(w).is_prime() == 1
            fs = marks + (last,) if positive == crowded_positive else (100003, p//100003)
            assert tuple(sorted(set(fs))) == fs and prod(fs) == p
            assert all(integer(q).is_prime() == 1 for q in fs)
            assert min(fs)**2000 >= X**113
    print("4 actual right-hand cells at 2 targets, with 13 and 2 distinct left factors")


def check():
    moduli = [1, 2, 4, 11, 13, 17, 22, 44, 121, 143, 169, 187, 1331,
              1573, 1859, 20449]
    tests = 0
    for e in (1, 11, 13, 143):
        for r in moduli:
            seeds = {0, 1, 7, 26, r - 1}
            for p, a in factors(r):
                if W % p:
                    for left in (True, False):
                        x = root(p**a, left)
                        seeds.update((x, x + p, x - 1))
            for k in seeds:
                actual = direct_frame(e, r, k)
                predicted = predicted_frame(e, r, k)
                assert actual == predicted, (e, r, k, actual, predicted)
                tests += 1

    wheel = 11**2 * 13**2
    moduli = [11**a * 13**b for a in range(3) for b in range(3)]
    checked = 0
    seen = set()
    for e in (1, 11, 17, 11 * 17):
        for k, raw in enumerate(densities(e, wheel)):
            if k >= 157 and not raw and k % 67:
                continue
            total = sum(predicted_frame(e, r, k) for r in moduli)
            assert total == wheel * raw, (e, k, total, wheel * raw)
            seen.add(gcd(B + W * k, wheel))
            checked += 1
    assert {1, 11, 13, 121, 143, 169}.issubset(seen)

    k = root(121, True)
    def projection(point, denominators):
        return sum(predicted_frame(1, r, point) for r in denominators)
    assert projection(k, (1, 11)) == projection(k + 11, (1, 11))
    assert projection(k, (1, 11, 121)) == 0
    assert projection(k + 11, (1, 11, 121)) != 0
    print(f"{tests} direct primitive-frequency sums; {checked} complete wheel cells")
    print("squarefree-only projection conflates valuations one and two at 11")
    print("square frequency at the zero root:", predicted_frame(1, 121, k))
    low, high = dickman_interval(4096, 5, 10**15)
    assert Fraction(35, 100000) < low <= high < Fraction(36, 100000)
    theta = Fraction(6, 25)
    assert 2 * high / theta < Fraction(3, 1000)
    print(f"rho(5) in [{low}, {high}]; 2*rho(5)/(6/25) < 3/1000")
    a = Fraction(83, 2000)
    cap = Fraction(241, 1000)
    level = Fraction(89, 10000)
    k, h = 4, 17
    width = cap - k * a
    floor_weight = comb(h, k) * (cap - Fraction(k, h)) / width
    harmonic = (width/a)**k * simplex_harmonic_upper(a, width, k) / factorial(k)
    rough = 2 * high / (6 * a)
    crowded = 4 * harmonic / (level * floor_weight)
    assert cap + level < Fraction(1, 4) and 6 * a < Fraction(1, 4)
    assert rough < Fraction(286, 100000) and crowded < Fraction(36, 10000)
    assert rough + crowded < Fraction(65, 10000)
    print("17-factor cutoff; error ceilings in millionths of the reference weight:",
          (rough * 10**6).__ceil__(), (crowded * 10**6).__ceil__(),
          ((rough + crowded) * 10**6).__ceil__())
    a = Fraction(113, 2000)
    theta = Fraction(333, 1000)
    cap = Fraction(317, 1000)
    level = Fraction(161, 10000)
    h = 13
    assert max(theta, cap + level) < Fraction(1, 3)
    width = cap - k * a
    harmonic = (width/a)**k * simplex_harmonic_upper(a, width, k) / factorial(k)
    floor_weight = comb(h, k) * (cap - Fraction(k, h)) / width
    _, high = dickman_interval(8192, theta/a - 1, 10**15)
    rough, crowded = 2 * high / theta, 4 * harmonic / (level * floor_weight)
    assert rough + crowded < Fraction(63, 10000)
    print("13-factor cutoff; error ceilings in millionths of the reference weight:",
          (rough * 10**6).__ceil__(), (crowded * 10**6).__ceil__(),
          ((rough + crowded) * 10**6).__ceil__())
    a = Fraction(11, 200)
    _, high = dickman_interval(8192, theta/a - 1, 10**15)
    rough = 2 * high / theta
    density = Fraction(0)
    for h in range(9, int(1/a) + 1):
        width, dimension = 1 - h*a, h - 1
        cell_integral = simplex_harmonic_upper(a, width, dimension, cells=128, affine=False)
        density += (width/a)**dimension * cell_integral / factorial(dimension)
    products = Fraction(266, 33) * density
    assert rough + products < Fraction(45, 10000)
    print("9-factor cutoff; error ceilings in millionths of the reference weight:",
          (rough * 10**6).__ceil__(), (products * 10**6).__ceil__(),
          ((rough + products) * 10**6).__ceil__())
    check_physical_signs()


if __name__ == "__main__":
    check()
