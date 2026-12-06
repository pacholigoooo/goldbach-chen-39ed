"""Upper bounds for losing a certified finite bank, averaged over moduli and lifts."""

from argparse import ArgumentParser
from decimal import Decimal, localcontext, ROUND_CEILING
from fractions import Fraction
from math import factorial

from ShortRightClusters import primes_to


def certify(m, degree, cutoff=1_000_000):
    flags = primes_to(cutoff)
    scale = 10 ** 70
    coeff = [scale] + [0] * degree
    for p in range(11, cutoff + 1, 2):
        if not flags[p // 2]:
            continue
        num, den = (1, p) if p <= 2 * m else (2 * m, p * p)
        for j in range(degree, 0, -1):
            coeff[j] += (coeff[j - 1] * num + den - 1) // den
    tail = Fraction(2 * m, cutoff)
    return [sum(Fraction(coeff[j - i], scale) * tail ** i / factorial(i)
                for i in range(j + 1)) for j in range(degree + 1)]


def upper_text(value):
    with localcontext() as ctx:
        ctx.prec = 8
        ctx.rounding = ROUND_CEILING
        return f"{Decimal(value.numerator) / Decimal(value.denominator):.7E}"


def main():
    parser = ArgumentParser()
    parser.add_argument("size", type=int)
    parser.add_argument("degree", type=int)
    args = parser.parse_args()
    if not 1 <= args.degree <= 30 or not 1 <= args.size <= 100_000:
        raise ValueError("unsupported bounds")
    bounds = certify(args.size, args.degree)
    print("bank_size", args.size, "prime_cutoff", 1_000_000)
    print("activated_primes_at_least\tprobability_upper")
    for degree in range(1, len(bounds)):
        print(degree, upper_text(bounds[degree]), sep="\t")


if __name__ == "__main__":
    main()
