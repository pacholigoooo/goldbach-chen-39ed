"""Rational checks for the derivative-matched rank-nine half-divisor weight."""

from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd, isqrt, prod

from Chen39SharedCenterCapCertificate import print_bound
from CheckChen39CenterShapeSol import A, C, STEP, TYPE_II_GAIN, UNITS, cell_mass, few_factors
from Chen39CompanionInverseCertificate import ratio_log_upper
from Chen39TrueLowerEndpointCertificate import debit_coefficient


def add(a, b):
    result = [Fraction(0)] * max(len(a), len(b))
    for i, value in enumerate(a):
        result[i] += value
    for i, value in enumerate(b):
        result[i] += value
    return result


def scale(poly, scalar):
    return [x * scalar for x in poly]


def multiply(a, b):
    result = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def value(poly, x):
    result = Fraction(0)
    for c in reversed(poly):
        result = result * x + c
    return result


def normalized_chebyshev():
    argument = [Fraction(0), Fraction(5, 3)]
    polys = [[Fraction(1)], argument]
    for _ in range(2, 10):
        polys.append(add(scale(multiply(argument, polys[-1]), 2), scale(polys[-2], -1)))
    return {i: scale(polys[i], 1 / value(polys[i], 1)) for i in range(7, 10)}


def square_taper_chebyshev(radius):
    argument = [(radius - 1) / (1 + radius), 2 / (1 + radius)]
    polys = [[Fraction(1)], argument]
    for _ in range(2, 5):
        polys.append(add(scale(multiply(argument, polys[-1]), 2), scale(polys[-2], -1)))
    denominator = value(polys[4], -1)**2
    delta = scale(multiply([Fraction(1), Fraction(-1)], multiply(polys[4], polys[4])),
                  1 / denominator)
    assert value(delta, 1) == 0 and value(delta, -1) == 2
    return 1 / denominator


def quotient_by_endpoint_square(poly):
    residual = poly.copy()
    quotient = [Fraction(0)] * (len(residual) - 2)
    for degree in range(len(residual) - 1, 1, -1):
        lead = residual[degree]
        quotient[degree - 2] = lead
        residual[degree] -= lead
        residual[degree - 1] += 2 * lead
        residual[degree - 2] -= lead
    assert all(x == 0 for x in residual)
    return quotient


def matched_polynomial():
    polys = normalized_chebyshev()
    derivative = {i: sum(j * x for j, x in enumerate(polys[i])) for i in polys}
    fraction_nine = (derivative[8] - derivative[7]) / (derivative[9] - derivative[7])
    assert 0 < fraction_nine < 1
    delta = add(add(scale(polys[7], 1 - fraction_nine), scale(polys[9], fraction_nine)),
                scale(polys[8], -1))
    residue = quotient_by_endpoint_square(delta)
    affine = [Fraction(3, 5), Fraction(2, 5)]
    expanded = [Fraction(0)]
    power = [Fraction(1)]
    for coefficient in residue:
        expanded = add(expanded, scale(power, coefficient))
        power = multiply(power, affine)
    degree = len(expanded) - 1
    bernstein = [
        sum(expanded[j] * Fraction(comb(i, j), comb(degree, j)) for j in range(i + 1))
        for i in range(degree + 1)
    ]
    assert 0 < bernstein[0] and bernstein == sorted(bernstein)
    return fraction_nine, residue, bernstein


def label_power(count, limit, upper=True):
    low = int(C * STEP)
    max_degree = limit - count * low
    if max_degree < 0:
        return []
    masses = [cell_mass(j) if upper else UNITS * (2 * j - 1) // (2 * j * j)
              for j in range(low, limit + 1)]
    width = (sum(masses).bit_length() * count + 7) // 8
    packed = int.from_bytes(b"".join(x.to_bytes(width, "little") for x in masses), "little")
    bytes_needed = (max_degree + 1) * width
    truncated = pow(packed, count, 1 << (8 * bytes_needed))
    data = truncated.to_bytes(bytes_needed, "little")
    return [int.from_bytes(data[i:i + width], "little") for i in range(0, len(data), width)]


def odd_divisor_thin_loss(kind, poly=None):
    """Harmonic model for the short-divisor loss, not an estimate on true Chen points."""
    limit = STEP // (5 if kind == "matched" else 2)
    low = int(C * STEP)
    result = Fraction(0)
    for count in range(1, 22, 2):
        numerator = 0
        for degree, weight in enumerate(label_power(count, limit)):
            lower = Fraction(count * low + degree, STEP)
            higher = min(Fraction(count * low + degree + count, STEP), Fraction(limit, STEP))
            if kind == "matched":
                # The exact Bernstein coefficients prove monotonicity of the residue polynomial.
                bound = 4 * higher**2 * value(poly, 1 - 2 * lower)
            else:
                at = min(max(Fraction(1, 9), lower), higher)
                bound = 2 * at**2 * (1 - 2 * at)**7
            numerator += weight * (bound * UNITS).__ceil__()
        result += Fraction(numerator, UNITS**(count + 1) * factorial(count))
    log_range = ratio_log_upper(Fraction(limit, STEP) / C)
    maximum = Fraction(4, 25) if kind == "matched" else 2 * Fraction(1, 9)**2 * Fraction(7, 9)**7
    # Include all sufficiently high label counts in a positive Taylor tail.
    return result + maximum * log_range**23 / (factorial(23) * (1 - log_range / 24))


SHORT_CAPS = tuple(int(STEP * Fraction(p)) for p in (".015", ".026", ".055", ".075", ".105", ".135"))
PREFIX_CAPS = [int(STEP * Fraction(p)) for p in (".035", ".085")]


def short_shape_bound(limit, order=5):
    """Upper bound the truncated power on the retained exact rank ten."""
    upper_numerator = 0
    for y in range(int(C * STEP), SHORT_CAPS[order - 1] + 1):
        widths = [min(y + 1, cap) for cap in SHORT_CAPS[:order]]
        # These widths maximize the ascending partial sums of the first three labels.
        # Equalizing two widths at fixed sum only increases the radial box integral.
        for index in range(1, min(order, 3)):
            widths[index] = min(widths[index], PREFIX_CAPS[index - 1] - sum(widths[:index]))
        endpoint_terms = [(sum(indices), (-1)**j) for j in range(order + 1)
                          for indices in combinations(widths, j)]
        cell_numerator = 0
        for j in range(0, 10 - order + 1, 2):
            shift = limit - j * y
            if shift > 0:
                integral = sum(sign * max(shift - width, 0)**order for width, sign in endpoint_terms)
                cell_numerator += comb(10 - order, j) * integral
        upper_numerator = max(upper_numerator, cell_numerator)
    return Fraction(upper_numerator, limit**order)


def short_harmonic_lower(limit, order=5):
    """Lower bound the alternating harmonic model by oppositely rounded boxes."""
    bound = Fraction(1)
    low = int(C * STEP)
    for count in range(1, limit // low + 1):
        odd = count % 2
        numerator = 0
        for degree, weight in enumerate(label_power(count, limit, upper=bool(odd))):
            available = limit - (count * low + degree + (0 if odd else count))
            numerator += weight * max(available, 0)**order
        bound += Fraction((-1)**count * numerator, factorial(count) * UNITS**count * limit**order)
    return bound


def certify_short_shape():
    multiplier = debit_coefficient(A, C, Fraction(0))
    fees = {j: multiplier * few_factors(Fraction(p), j)
            for j, p in ((4, ".075"), (5, ".105"), (6, ".135"))}
    for j, fee in fees.items():
        print_bound(f"factor {j} shape fee", fee, upward=True)
    reserve = Fraction(".000084195450") + TYPE_II_GAIN - sum(fees.values())
    assert reserve > Fraction(".0001576")
    print_bound("remaining exact-rank shape balance", reserve)
    for cut in (".05", ".055", ".06", ".065", ".07", ".075", ".08", ".09", ".10"):
        limit = int(STEP * Fraction(cut))
        assert Fraction(limit, STEP) == Fraction(cut)
        shape = short_shape_bound(limit)
        mean = short_harmonic_lower(limit)
        print_bound(f"cut {cut}, pointwise rank ten upper", shape, upward=True)
        print_bound(f"cut {cut}, harmonic model lower", mean)
        print_bound(f"cut {cut}, difference lower", mean - shape)
        if cut == ".09":
            assert shape < Fraction(".456") and mean > Fraction(".552")


def certify_signed_witness():
    certificates = {
        1009: ((7, 1, 2), (3, 2, 2)), 1013: ((23, 1, 2), (11, 1, 3)),
        1019: ((509, 1, 2),), 1031: ((103, 1, 2),),
        2297: ((41, 1, 2), (7, 1, 2)), 3313: ((23, 1, 2), (3, 2, 2)),
        6113: ((191, 1, 2),), 6863: ((73, 1, 2), (47, 1, 2)),
        7877: ((179, 1, 2),), 12227: ((6113, 1, 2),), 81817: ((487, 1, 2),),
        283573: ((7877, 1, 2),), 315829: ((283, 1, 2), (31, 1, 2)),
        4996289: ((151, 1, 2), (47, 1, 2)), 6805753: ((283573, 1, 2),),
        9000703: ((743, 1, 2), (673, 1, 2)), 22495883: ((823, 1, 2), (173, 1, 2)),
        54004219: ((9000703, 1, 2),), 1316435531: ((81817, 1, 2),),
        2632871063: ((1316435531, 1, 2),), 37513310537: ((6805753, 1, 2),),
        48980970737: ((12227, 1, 2), (2297, 1, 2)),
        136149868573: ((6863, 1, 2), (3313, 1, 2)), 6975118474747: ((22495883, 1, 2),),
        23408305775089: ((37513310537, 1, 2),), 50298368787553: ((2632871063, 1, 2),),
        69966600560453263: ((136149868573, 1, 2),), 93385845301925039: ((48980970737, 1, 2),),
        842962622311721687: ((4996289, 1, 2), (315829, 1, 2)),
        13156357361219471383: ((23408305775089, 1, 2),),
        21339039194871079111657: ((93385845301925039, 1, 2),),
        64860841790811993918191: ((13156357361219471383, 1, 2),),
        66871527886327165729654919: ((6975118474747, 1, 2), (54004219, 1, 2)),
        72872818850484735166308647: ((842962622311721687, 1, 2),),
    }
    primes = {n for n in range(2, 1001) if all(n % factor for factor in range(2, isqrt(n) + 1))}
    for n, data in certificates.items():
        known_part = prod(prime**exponent for prime, exponent, _ in data)
        assert known_part**2 > n and (n - 1) % known_part == 0
        for prime, _, witness in data:
            assert prime in primes and pow(witness, n - 1, n) == 1
            assert gcd(pow(witness, (n - 1) // prime, n) - 1, n) == 1
        primes.add(n)
    X = 85732728059393806078010172
    p, q = 66871527886327165729654919, 72872818850484735166308647
    v_factors = (1009, 1013, 1019, 69966600560453263)
    t_factors = (11, 13, 17, 19, 23, 29, 31, 37, 41, 50298368787553)
    all_factors = ((p, q, 1031, 64860841790811993918191)
                   + v_factors + t_factors + (5, 683, 21339039194871079111657))
    assert all(prime in primes for prime in all_factors)
    assert len(set(all_factors)) == len(all_factors)
    assert (p + 2, q + 2, q + 6, q + 8) == (
        prod(all_factors[2:4]), prod(v_factors), prod(t_factors), prod(all_factors[-3:]),
    )
    assert X + X // 2 < p + q <= 2 * X and (p + q) % 1050 == 16
    assert 5 * X // 6 < q <= 7 * X // 8 - 8 and q % 1050 == 647
    assert all(X**47 < prime**500 < X**151 for prime in v_factors[:3])
    assert v_factors[-1]**500 > X**151 and t_factors[0]**125 > X
    assert (t_factors[0] * t_factors[1])**2 < q + 6
    print("exact physical witness: W_v = -1/2 and L_9(q+6) < 0", flush=True)


def main():
    blend, residue, bernstein = matched_polynomial()
    tail = (1 - blend) * 2 / (3**7 + Fraction(1, 3**7)) + blend * 2 / (3**9 + Fraction(1, 3**9))
    assert tail < Fraction(".000508053")
    print_bound("minimum Bernstein coefficient", bernstein[0])
    print_bound("common long tail per divisor", tail, upward=True)
    print_bound("monomial odd-label thin loss, harmonic model", odd_divisor_thin_loss("monomial"), upward=True)
    print_bound("Chebyshev odd-label thin loss up to .2, harmonic model",
                odd_divisor_thin_loss("matched", residue), upward=True)
    for radius in (Fraction(0), Fraction(3, 5)):
        print_bound(f"square taper radius {radius}", square_taper_chebyshev(radius), upward=True)
    upper = [Fraction(0)] * 3 + scale([1, 0, -5, 0, 15, 0, 5], Fraction(1, 16))
    lower = [Fraction(0)] * 5 + scale([-1, 0, 6, 0, 3], Fraction(1, 8))
    even = [Fraction(0)] * 8 + [Fraction(1)]
    triple = multiply(multiply(multiply([1, -1], [1, -1]), [1, -1]), [1, 3])
    fourth = multiply(multiply(multiply(multiply([1, -1], [1, -1]), [1, -1]), [1, -1]), [1, 4, 5])
    assert add(even, scale(lower, -1)) == [Fraction(0)] * 5 + scale(triple, Fraction(1, 8))
    assert add(upper, scale(even, -1)) == [Fraction(0)] * 3 + scale(fourth, Fraction(1, 16))
    certify_signed_witness()
    certify_short_shape()


if __name__ == "__main__":
    main()

