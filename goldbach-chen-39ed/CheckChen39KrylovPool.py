"""Exact Maynard variational certificates using divided powers on the simplex."""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from math import comb, factorial, isqrt, prod

from CheckChen39FixedPoolAllRows import check_pools, moments


def krylov_moments(size, depth, seed=0, probes=(0,)):
    # The unlisted coordinate is t_0 = 1 - sum(t_i). A signature records the
    # nonzero exponents of the other coordinates. Values sum all orbit weights.
    states = {b"": 1}
    digits = [bytes([j]) for j in range(seed+depth+1)]
    sequence = {b: [] for b in probes}
    scale = prod(range(size+1, size+seed+1))
    for degree in range(seed, seed+depth+1):
        by_slack = [0]*(degree+1)
        for signature, weight in states.items():
            by_slack[degree-sum(signature)] += weight
        for b in probes:
            mass = sum(n*comb(e+b, b) for e, n in enumerate(by_slack))
            extra = prod(range(size+degree+1, size+degree+b+1))
            sequence[b].append(Fraction(mass, scale*extra))
        if degree == seed+depth:
            break
        contracted = defaultdict(int)
        for signature, weight in states.items():
            contracted[signature] += (size - len(signature)) * weight
            start = 0
            while start < len(signature):
                end = start + 1
                while end < len(signature) and signature[end] == signature[start]:
                    end += 1
                contracted[signature[:start] + signature[start+1:]] += (end-start) * weight
                start = end
        states = defaultdict(int)
        for rest, weight in contracted.items():
            available = degree + 1 - sum(rest)
            states[rest] += weight
            for exponent in range(1, available + 1):
                i = bisect_left(rest, exponent)
                states[rest[:i] + digits[exponent] + rest[i:]] += weight
        scale *= size + degree + 1
    if seed == 0 and 0 in probes and depth >= 2:
        assert sequence[0][1] == Fraction(2*size, size+1)
        assert sequence[0][2] == Fraction(size*(5*size+1), (size+1)*(size+2))
    return sequence


def krylov_forms(size, rank, seeds):
    cross = {}
    for i, a in enumerate(seeds):
        col = krylov_moments(size, 2*rank-1, a, seeds[i:])
        for b, seq in col.items():
            cross[a, b] = cross[b, a] = seq
    basis = [(a, j) for j in range(rank) for a in seeds]
    return tuple([[cross[a, b][i+j+s] for b, j in basis] for a, i in basis] for s in (0, 1))


def certified_ratio(forms, lower):
    norm, mass = forms
    difference = [[v - lower*w for v, w in zip(top, bot)] for top, bot in zip(mass, norm)]
    _, coeff = moments.positive_vector(difference)
    ratio = moments.quadratic_form(mass, coeff) / moments.quadratic_form(norm, coeff)
    assert ratio > lower
    return ratio


def companion_energy():
    # A rational approximation to the first eigenfunction of -(t g')'.
    scale = Fraction(-723, 500)
    g = [scale**i / factorial(i)**2 for i in range(6)]
    g[0] -= sum(g)
    q = sum(a*b / (i+j+1) for i, a in enumerate(g) for j, b in enumerate(g))
    h = sum(i*j*a*b / (i+j) for i, a in enumerate(g) for j, b in enumerate(g) if i*j)
    assert sum(g) == 0 and h/q < Fraction(723, 500)
    return Fraction(723, 500)


def radial_energy(size):
    # g(s) = (1-s)^a on the whole companion simplex.
    near = (1 + isqrt(size+1))//2
    return min((Fraction(a*size*(size+2*a), 2*(2*a-1)), a) for a in (near, near+1))


def companion_cap(size, ratio, level, interval_cost, radial, centers=2):
    mean = level*ratio
    companion_width = (mean-centers+1)/(2*mean)
    excess = mean*(1-companion_width) - (centers-1)
    assert excess > 0
    energy = radial_energy(size)[0] if radial else companion_energy()*size**2
    cost = interval_cost*(energy/(level*companion_width) + 2*size)
    rank = 0
    while cost >= 2**(rank+1)*excess:
        rank += 1
    return rank, excess - cost / 2**(rank+1)


def search_lower(forms):
    lo, hi = 3000, 9000
    while hi - lo > 1:
        middle = (hi+lo)//2
        try:
            certified_ratio(forms, Fraction(middle, 1000))
        except AssertionError as exc:
            if str(exc) != "no positive direction":
                raise
            hi = middle
        else:
            lo = middle
    return Fraction(lo, 1000)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--size", type=int, default=110)
    cli.add_argument("--rank", type=int, default=22)
    cli.add_argument("--lower", type=Fraction, default=Fraction(447, 100))
    cli.add_argument("--level", type=Fraction, default=Fraction(2499999, 10000000))
    cli.add_argument("--centers", type=int, default=2)
    cli.add_argument("--published", action="store_true", help="use the strict bound from Polymath8b Theorem 3.9")
    cli.add_argument("--search", action="store_true")
    cli.add_argument("--seeds", default="0", help="distinct even powers of the slack coordinate")
    args = cli.parse_args()
    assert 2*args.rank < args.size
    if args.published:
        lower = {5511: 6, 41588: 8, 309661: 10}[args.size]
        print(f"M_{args.size} > {lower} by Theorem 3.9; stock is verified by CheckChen39LargeRightPools")
    else:
        check_pools(args.size)
        seeds = tuple(sorted(set(int(x) for x in args.seeds.split(","))))
        assert seeds[0] >= 0 and all(a % 2 == 0 for a in seeds)
        forms = krylov_forms(args.size, args.rank, seeds)
        lower = search_lower(forms) if args.search else args.lower
        ratio = certified_ratio(forms, lower)
        print(f"M_{args.size} > {lower}, rational witness ratio {float(ratio):.10f}")
    print(f"radial integral and optimal exponent in the power family {radial_energy(args.size)}")
    for radial in (False, True):
        for interval_cost in (2, 1):
            factor_cap, margin = companion_cap(args.size, lower, args.level, interval_cost, radial, args.centers)
            print(f"radial {radial}, interval cost {interval_cost}: Omega <= {factor_cap}, margin {float(margin):.10f}")


if __name__ == "__main__":
    main()
