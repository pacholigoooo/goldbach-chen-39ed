"""Check the two class relations and the signed bounds on the actual fourth-moment example."""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod


def bezout(a, b):
    if b == 0:
        return abs(a), (1 if a >= 0 else -1), 0
    g, u, v = bezout(b, a % b)
    return g, v, u - (a // b) * v


def reduce_form(a, b, c):
    """Gauss reduction by substitutions of determinant one."""
    assert a > 0 and b * b < 4 * a * c
    while True:
        k = (a - b) // (2 * a)
        c, b = a * k * k + b * k + c, b + 2 * a * k
        if a <= c:
            if a == c and b < 0:
                b = -b
            return a, b, c
        a, b, c = c, -b, a


def ideal_form(q, a, offset):
    norm = offset * offset + offset + q
    assert norm % a == 0
    return reduce_form(a, 2 * offset + 1, norm // a)


def multiply_forms(q, lhs, rhs):
    """Multiply the lattices (a,b+ω), normalize, then reduce the norm form."""
    a, b = lhs[0], (lhs[1] - 1) // 2
    c, d = rhs[0], (rhs[1] - 1) // 2
    vectors = [(a * c, 0), (a * d, a), (b * c, c), (b * d - q, b + d + 1)]
    index = gcd(*(x * v - y * u for (x, y), (u, v) in combinations(vectors, 2)))
    gy, ox = 0, 0
    for x, y in vectors:
        gy, u, v = bezout(gy, y)
        ox = u * ox + v * x
    ax = index // gy
    ox %= ax
    rational_factor = gcd(ax, ox, gy)
    assert rational_factor == gy
    return ideal_form(q, ax // gy, ox // gy)


def powers(q, base):
    identity = ideal_form(q, 1, 0)
    values = [identity]
    seen = {identity}
    current = base
    while current != identity:
        assert current not in seen
        assert current[1] ** 2 - 4 * current[0] * current[2] == 1 - 4 * q
        values.append(current)
        seen.add(current)
        current = multiply_forms(q, current, base)
    return values


def inverse_form(form):
    a, b, c = form
    return reduce_form(a, -b, c)


def periodic_weight(z, length, residue):
    return (z**residue + z ** (length - residue)) / (1 - z**length)


def double_semiprime_mean(t, lengths, relations):
    z = Fraction(1, t)
    a, b = lengths
    numerator = sum(periodic_weight(z, a, i) * periodic_weight(z, b, j)
                    for i, j in relations)
    return z**4 * numerator / (1 - z * z)**2


def filtered(samples):
    values = samples.copy()
    for j in range(2, len(samples) + 1):
        r = Fraction(1, 2**j)
        values = [(b - r * a) / (1 - r) for a, b in zip(values, values[1:])]
    return values[0]


def factors(n):
    result = []
    for p in [2, *range(3, isqrt(n) + 1, 2)]:
        while n % p == 0:
            result.append(p)
            n //= p
        if p * p > n:
            break
    if n > 1:
        result.append(n)
    return result


def class_data(order_norm, ideal_data):
    ideals = [ideal_form(order_norm, r, offset) for r, offset in ideal_data]
    left, right = [powers(order_norm, multiply_forms(order_norm, f, f)) for f in ideals]
    right_exponents = {v: j for j, v in enumerate(right)}
    relations = [(i, right_exponents[inverse_form(v)]) for i, v in enumerate(left)
                 if inverse_form(v) in right_exponents]
    lengths = len(left), len(right)
    assert min(lengths) > 2
    aliases = sum(left[2 % len(left)] == right[s % len(right)] for s in (2, -2))
    print(f"D={1 - 4 * order_norm} class orders={lengths} residue relations={len(relations)}")
    return lengths, relations, aliases


def main():
    q, n = 189344753, 378712966
    assert factors(q) == [13, 14564981]
    assert factors(q + 6) == [17, 11137927]
    assert factors(n - q) == [n - q]
    assert all(len(factors(v)) <= 2 for v in (n - q + 2, q + 2, q + 8))
    lengths, relations, aliases = class_data(q, [(13, 0), (17, 2)])
    assert lengths == (338, 169) and aliases == 1
    assert 4 + 2 * aliases == 6
    old_score = Fraction(aliases, 2)
    correction = Fraction(2 * aliases, 4)
    assert old_score - correction == 0
    print(f"old score={old_score} correction={correction}")

    q_second, n_second = 138210047, 241872196
    assert factors(q_second) == [19, 7274213]
    assert factors(q_second + 6) == [457, 302429]
    assert factors(n_second - q_second) == [n_second - q_second]
    assert all(len(factors(v)) <= 2 for v in (n_second - q_second + 2, q_second + 2, q_second + 8))
    for norm, offsets, expected in [(q_second, (0, 2), (22, 11)),
                                    (q_second - 6, (2, 3), (25, 50))]:
        orders, _, count = class_data(norm, [(19, offsets[0]), (457, offsets[1])])
        assert orders == expected and count == 1
    q_good = 138171197
    assert all(factors(v) == [v] for v in (q_good, q_good + 6, n_second - q_good))
    assert all(len(factors(v)) <= 2 for v in (n_second - q_good + 2, q_good + 2, q_good + 8))

    # The fixed true pair 708347,708353 has no remaining ideals on either axis.
    q_true, n_true = 708347, 1600006
    assert all(factors(v) == [v] for v in (q_true, q_true + 6, n_true - q_true))
    assert all(len(factors(v)) <= 2 for v in (q_true + 2, q_true + 8, n_true - q_true + 2))
    samples = [double_semiprime_mean(2**j, lengths, relations) for j in range(1, 8)]
    for k in range(2, 8):
        lower_or_upper = filtered(samples[:k])
        sign = -1 if k % 2 == 0 else 1
        error_bound = prod(Fraction(1, 2**j - 1) for j in range(2, k + 1))
        assert 0 <= sign * lower_or_upper <= error_bound
        assert filtered([1 + value for value in samples[:k]]) == 1 + lower_or_upper
        print(f"k={k}: {'lower' if k % 2 == 0 else 'upper'} {float(lower_or_upper):.12g}")


if __name__ == "__main__":
    main()
