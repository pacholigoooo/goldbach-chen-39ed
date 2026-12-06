"""Exact finite checks for the 39ed signed divisor regrouping."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, prod


# Each row records a Lucas witness and the factorization of n - 1.
CERTIFICATES = {
    1_814_473: (7, (2, 2, 2, 3, 3, 11, 29, 79)),
    7_257_893: (2, (2, 2, 1_814_473)),
    24_929_923: (2, (2, 3, 17, 244_411)),
    202_571_333: (2, (2, 2, 151, 335_383)),
    405_142_667: (2, (2, 202_571_333)),
    5_784_148_379_981: (3, (2, 2, 5, 59, 28_697, 170_813)),
    35_430_653_037_097: (7, (2, 2, 2, 3, 3, 67_801, 7_257_893)),
    4_943_735_045_269_703: (5, (2, 11, 67, 113, 118_681, 250_091)),
    79_346_947_476_579_359: (11, (2, 19, 19, 19, 5_784_148_379_981)),
    105_795_929_968_771_643: (2, (2, 1_493, 35_430_653_037_097)),
    396_734_737_382_896_793: (3, (2, 2, 2, 11, 17, 17, 97, 6_451, 24_929_923)),
    528_979_649_843_858_219: (2, (2, 4_363, 149_629, 405_142_667)),
    3_241_627: (2, (2, 3, 540_271)),
    149_138_959: (3, (2, 3, 199, 124_907)),
    473_674_739: (2, (2, 14_251, 16_619)),
    2_884_825_103: (5, (2, 37, 151, 258_173)),
    3_715_149_877: (5, (2, 2, 3, 17, 19, 958_501)),
    5_738_515_309: (6, (2, 2, 3, 3, 3, 3, 17, 41, 25_411)),
    5_769_650_207: (5, (2, 2_884_825_103)),
    25_258_063_669: (6, (2, 2, 3, 19, 1_559, 71_059)),
    413_173_102_249: (7, (2, 2, 2, 3, 3, 5_738_515_309)),
    8_902_243_044_767: (5, (2, 9_397, 473_674_739)),
    2_045_246_447_533_607: (5, (2, 40_487, 25_258_063_669)),
    20_360_322_440_303_987: (2, (2, 7, 3_413, 131_449, 3_241_627)),
    73_628_872_111_209_853: (2, (2, 2, 3, 3, 2_045_246_447_533_607)),
    100_000_000_000_005_262_109: (2, (2, 2, 7, 17, 23_599, 8_902_243_044_767)),
    4_385_714_285_714_516_495_353: (11, (2, 2, 2, 3, 3, 131, 19_249, 161_971, 149_138_959)),
    4_605_000_000_000_242_320_523: (2, (2, 11, 48_473, 748_441, 5_769_650_207)),
    6_140_000_000_000_323_093_493: (2, (2, 2, 3_715_149_877, 413_173_102_249)),
    23_025_000_000_001_211_602_613: (2, (2, 2, 269, 1_051, 20_360_322_440_303_987)),
    30_700_000_000_001_615_467_469: (2, (2, 2, 104_239, 73_628_872_111_209_853)),
}


@cache
def is_prime(n):
    if n <= 1_000_000:
        return n >= 2 and all(n % d != 0 for d in range(2, isqrt(n) + 1))
    witness, factors = CERTIFICATES[n]
    return (
        prod(factors) == n - 1
        and all(is_prime(q) for q in factors)
        and pow(witness, n - 1, n) == 1
        and all(gcd(pow(witness, (n - 1) // q, n) - 1, n) == 1 for q in set(factors))
    )


def check_marked_example():
    base_primes = (13, 17, 19, 23, 29, 31, 37, 41, 43)
    b = prod(base_primes)
    cofactor = 7 * 11 * 1213
    v = b * cofactor
    x = 617_142_924_817_834_582
    n = 925_714_387_226_755_006
    u, remainder = divmod(v + 2, 5)
    p = n - v
    w, left_remainder = divmod(p + 2, 5)
    assert remainder == left_remainder == 0
    assert n % 30 == 16 and u % 6 == 5
    assert x + x // 2 < n <= 2 * x and 5 * x < 6 * v and 8 * v <= 7 * x
    assert b * b > x
    assert v + 8 == 107 * 4_943_735_045_269_703
    assert all(is_prime(q) for q in (*base_primes, 7, 11, 1213, u, v + 6, p, w,
                                     107, 4_943_735_045_269_703))
    pairs = ((cofactor, -1), (cofactor // 7, 1), (cofactor // 11, 1), (1213, -1))
    assert all(m > 293 for m, _ in pairs)

    def product_for_window(lo, hi):
        return prod(Fraction(m) ** sign for m, sign in pairs if lo < m <= hi)

    assert product_for_window(293, cofactor) == 1
    assert product_for_window(13343, cofactor) == Fraction(1, 93401)
    assert product_for_window(1212, 1213) == Fraction(1, 1213)


def check_positive_budgets():
    for j in range(9, 20):
        k = 8 if j % 2 else 7
        coefficient = (
            Fraction("0.0495") * j * comb(j - 1, k - 1) / comb(j, 9)
            + Fraction("0.0442") * (j - 9)
        )
        assert coefficient >= Fraction("0.749" if j % 2 else "0.624")
    assert Fraction("0.999") * 2 * comb(17, 7) / comb(18, 9) > Fraction("0.79")
    assert Fraction("0.999") * comb(18, 6) / comb(19, 9) + Fraction("0.442") > Fraction("0.64")


def check_switched_box():
    delta, alpha, beta, gamma = map(Fraction, ("0.000065", "0.3934754", "0.0495448", "0.0570448"))
    scale = Fraction("0.999975")
    assert alpha + beta + gamma == Fraction(1, 2) + delta
    assert 40 * delta < beta < Fraction(1, 20) - 7 * delta
    assert Fraction(1, 10) + 12 * delta - beta < gamma < Fraction(1, 10) - 4 * delta - Fraction(3, 5) * beta
    assert Fraction("0.393465") / scale < alpha
    assert Fraction("0.049543") / scale < beta
    assert Fraction("0.057043") / scale < gamma


def check_dominant_semiprime():
    large = 100_000_000_000_005_262_109
    small = 307
    x = 35_816_666_666_668_551_378_707
    n = 53_725_000_000_002_827_070_076
    v = large * small
    u, remainder = divmod(v + 2, 5)
    p = n - v
    w, left_remainder = divmod(p + 2, 5)
    s = 4_385_714_285_714_516_495_353
    assert remainder == left_remainder == 0 and v + 8 == 7 * s
    assert n % 30 == 16 and u % 6 == 5
    assert x + x // 2 < n <= 2 * x and 5 * x < 6 * v and 8 * v <= 7 * x
    assert all(is_prime(q) for q in (large, small, u, v + 6, p, w, 7, s))

    # 1 + .7 + .7^2/2 + .7^3/6 > 2 gives log 2 < .7.
    log_two_bound = Fraction(7, 10)
    assert 1 + log_two_bound + log_two_bound**2 / 2 + log_two_bound**3 / 6 > 2
    assert x < 2**75 and 75 * log_two_bound < 53
    assert x > 180_000_000_000**2 and 180_000_000_000 > (small + 1) * 53**5
    assert large**2 > x and x > 3 and small > 293
    # x > 3^27 and e < 3 give L > 27 and J > 4. Thus log Y < .25 <= log(4/3).
    assert x > 3**27 and 75 * log_two_bound / 4**4 < Fraction(1, 4)
    # Even after flooring, D > (4/3) * small, so this is a middle-scale point.
    ceil_middle = (4 * small + 2) // 3
    assert 3 * ceil_middle > 4 * small
    assert 180_000_000_000 > ceil_middle * 53**5
    # sqrt(x) < 2^38 and L > 27 imply D < 2^15. No three factors
    # each <= D can therefore reach the start of the actual physical window.
    assert 2**38 < 2**15 * 27**5 and 6 * 2**45 < 5 * x


def check_low_frequency_kernel():
    blocks = ((13, 17, 19), (23, 29))
    primes = sum(blocks, ())
    root_sets = {}
    factors = {}
    coeff = {}
    for number in range(len(primes) + 1):
        for subset in combinations(primes, number):
            d = prod(subset)
            factors[d] = subset
            root_sets[d] = tuple(
                sum(value * (d // q) * pow(d // q, -1, q) for q, value in zip(subset, values)) % d
                for values in product(*((0, 2 * pow(5, -1, q) % q) for q in subset))
            )
            if all(sum(q in block for q in subset) <= 2 for block in blocks):
                coeff[d] = (-1) ** number

    def ramanujan(d, h):
        return prod(q - 1 if h % q == 0 else -1 for q in factors[d])

    amplitudes = {
        d: sum(Fraction(weight * len(root_sets[m // d]), m) for m, weight in coeff.items() if m % d == 0)
        for d in factors
    }
    for w in range(90):
        expected = 1
        for block in blocks:
            hits = sum(w * (5 * w - 2) % q == 0 for q in block)
            expected *= sum((-1) ** j * comb(hits, j) for j in range(3))
        assert sum(amplitudes[d] * sum(ramanujan(d, w - r) for r in roots)
                   for d, roots in root_sets.items()) == expected
    for d, roots in root_sets.items():
        for shift in range(-8, 9):
            product_kernel = prod(
                2 * ramanujan(q, shift)
                + ramanujan(q, shift + 2 * pow(5, -1, q))
                + ramanujan(q, shift - 2 * pow(5, -1, q))
                for q in factors[d]
            )
            assert sum(ramanujan(d, shift + r - s) for r in roots for s in roots) == product_kernel


def check_shape_comparison_constants():
    # The atanh series for log 2 has positive terms.
    n = 16
    log_two_low = 2 * sum(Fraction(1, (2 * i + 1) * 3 ** (2 * i + 1)) for i in range(n))
    log_two_high = log_two_low + Fraction(2, (2 * n + 1) * 3 ** (2 * n + 1)) * Fraction(9, 8)

    def arctan_bounds(inverse):
        lower = sum(Fraction((-1) ** i, (2 * i + 1) * inverse ** (2 * i + 1)) for i in range(20))
        return lower, lower + Fraction(1, 41 * inverse**41)

    five_low, five_high = arctan_bounds(5)
    other_low, other_high = arctan_bounds(239)
    # Machin's formula for pi.
    pi_low = 16 * five_low - 4 * other_high
    pi_high = 16 * five_high - 4 * other_low
    triple_low, triple_high = pi_low**2 / 12, pi_high**2 / 12
    assert Fraction("0.1293198") < triple_low - log_two_high
    assert triple_high - log_two_low < Fraction("0.1293199")
    assert Fraction("0.8427659") < log_two_low / triple_high
    assert log_two_high / triple_low < Fraction("0.8427660")

    rate_low, rate_high = 2 * log_two_low, 2 * log_two_high
    block_low = Fraction(1)
    block_high = Fraction(1)
    for i in range(5):
        degree = 2 * (i + 2)
        block_low *= 4 * sum(
            (-1) ** j * (rate_low if j % 2 == 0 else rate_high) ** j / factorial(j)
            for j in range(degree + 1)
        )
        block_high *= 4 * sum(
            (-1) ** j * (rate_high if j % 2 == 0 else rate_low) ** j / factorial(j)
            for j in range(degree + 1)
        )
    top_rate = Fraction(7, 5)
    assert rate_high < top_rate
    tail = 4 * top_rate**15 / factorial(15) / (1 - top_rate**2 / (16 * 17))
    block_high /= 1 - tail
    assert Fraction("1.14564292") < block_low <= block_high < Fraction("1.14564294")
    assert Fraction("0.0283678") < triple_low - block_high * log_two_high
    assert triple_high - block_low * log_two_low < Fraction("0.0283680")

    def exponential_partial(x, degree):
        return sum((-x) ** j / factorial(j) for j in range(degree + 1))

    # Euler's constant bracket from NIST DLMF 5.2.3.
    gamma_low, gamma_high = Fraction("0.5772156649015"), Fraction("0.5772156649016")
    sieve_exponent = Fraction(1, 40_000)
    multiplier_low = block_low * exponential_partial(2 * gamma_high, 25) / sieve_exponent**2
    multiplier_high = block_high * exponential_partial(2 * gamma_low, 24) / sieve_exponent**2
    assert 577_837_990 < multiplier_low <= multiplier_high < 577_838_025
    assert multiplier_low * log_two_low - triple_high > 400_526_760


if __name__ == "__main__":
    check_marked_example()
    check_positive_budgets()
    check_switched_box()
    check_dominant_semiprime()
    check_low_frequency_kernel()
    check_shape_comparison_constants()
    print("Verified the true-endpoint example, signed budgets, and switched AP box.")
    print("Verified the middle-scale semiprime and its unique negative long term.")
    print("Verified the reduced CRT coefficients and the two-root Gram kernel.")
    print("Verified the full-window finite obstruction and the comparison constants.")
