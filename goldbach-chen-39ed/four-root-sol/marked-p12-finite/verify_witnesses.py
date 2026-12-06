"""Verify the two P12 rows and their primality certificates using the standard library."""

import argparse
import json
from math import gcd, isqrt, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent
TRIAL_LIMIT = 10**7
DIVISOR_TRIAL_BUDGET = 1000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def torus_power(element, exponent, square, modulus):
    """Power in (Z/modulus Z)[J]/(J²-square), written as real/imaginary pairs."""
    def multiply(left, right):
        a, b = left
        c, d = right
        return (a * c + square * b * d) % modulus, (a * d + b * c) % modulus

    result = (1, 0)
    while exponent:
        if exponent % 2:
            result = multiply(result, element)
        element = multiply(element, element)
        exponent //= 2
    return result


def divisor_ranges(n, minus, plus):
    """Possible prime divisors ≤ sqrt(n), after both order tests."""
    common = gcd(minus, plus)
    right = plus // common
    modulus = minus * right
    residues = set()
    for sign in (-1, 1):
        if (sign - 1) % common == 0:
            offset = ((sign - 1) // common * pow(minus // common, -1, right)) % right
            residues.add((1 + minus * offset) % modulus)
    return [range(2 + (residue - 2) % modulus, isqrt(n) + 1, modulus)
            for residue in sorted(residues)]


def range_size(interval):
    return max(0, 1 + (interval.stop - 1 - interval.start) // interval.step)


def prime_checker(certificates):
    verified = set()

    def certify(n):
        if n in verified:
            return
        require(type(n) is int and n >= 2, f"not a positive prime candidate: {n}")
        if n <= TRIAL_LIMIT:
            require(all(n % d for d in range(2, isqrt(n) + 1)), f"composite: {n}")
        else:
            require(n % 2 == 1, f"even: {n}")
            certificate = certificates[str(n)]
            square = certificate.get("square", 0)
            products = []
            for sign, name in ((-1, "minus"), (1, "plus")):
                factors = certificate.get(name, [])
                known = 1
                used = set()
                for factor, exponent, base in factors:
                    require(2 <= factor < n and exponent >= 1 and factor not in used,
                            f"bad factor multiplicity for {n}")
                    used.add(factor)
                    certify(factor)
                    known *= factor**exponent
                    limit = n + sign
                    require(limit % known == 0, f"incorrect factor of {n}{sign:+d}")
                    if sign < 0:
                        require(pow(base, limit, n) == 1, f"Pocklington power failed for {n}")
                        coprime_part = pow(base, limit // factor, n) - 1
                    else:
                        real, imaginary = base
                        require(gcd(2 * square, n) == 1, f"singular torus for {n}")
                        require((real**2 - square * imaginary**2) % n == 1,
                                f"non-unit norm for {n}")
                        require(torus_power(base, limit, square, n) == (1, 0),
                                f"Lucas power failed for {n}")
                        real, imaginary = torus_power(base, limit // factor, square, n)
                        coprime_part = gcd(real - 1, imaginary)
                    require(gcd(coprime_part, n) == 1, f"order test failed for {n}")
                products.append(known)
            ranges = divisor_ranges(n, *products)
            require(sum(map(range_size, ranges)) <= DIVISOR_TRIAL_BUDGET,
                    f"certified modulus too small for {n}")
            for interval in ranges:
                require(all(gcd(divisor, n) == 1 for divisor in interval),
                        f"remaining possible prime divisor for {n}")
        verified.add(n)

    return certify, verified


def verify(data, certificates):
    certify, verified = prime_checker(certificates)
    scale, n = data["X"], data["n"]
    require(scale == 2**228, "unexpected finite scale")
    require(scale + scale // 2 < n <= 2 * scale and n % 30 == 16 and n % 7 in (2, 4),
            "target is outside the specified original wheel/window")
    direct_factors = set()
    for name in ("false", "true"):
        row = data[name]
        p, q, u = row["p"], row["q"], row["u"]
        w, v = q + 6, q + 2
        require(p + q == n and q % 1050 == 647 and 5 * u == q + 8 and w == 5 * u - 2,
                f"wrong point or affine form: {name}")
        require(5 * scale // 6 < q and q + 8 <= 7 * scale // 8, f"wrong right window: {name}")
        require(3 * scale // 5 < p <= 2 * (3 * scale // 5), f"wrong left block: {name}")
        require(q % 3 == u % 3 == w % 3 == 2, f"wrong inert wheel: {name}")
        factors = [[p], [p + 2], [q], row["v_factors"], row["w_factors"], [5, u]]
        flat = [prime for group in factors for prime in group]
        require([prod(group) for group in factors] == [p, p + 2, q, v, w, q + 8],
                f"incorrect factorizations: {name}")
        require(len(set(flat)) == len(flat), f"six-form product not squarefree: {name}")
        require(len(row["v_factors"]) == 2 and min(row["v_factors"])**250 > scale**23,
                f"true P2 and .092 cutoff failed: {name}")
        for prime in flat:
            certify(prime)
            direct_factors.add(prime)
        for prime in (u, *row["w_factors"]):
            exponent = {1: 35, 2: 33}[prime % 3]
            require(prime**10_000 > scale**exponent, f"central color cutoff failed: {name}")
        require(pow(2, u - 1, u) == 1, f"u Fermat residue failed: {name}")
        if name == "false":
            short, long = row["w_factors"]
            require(short == 11 and short % 3 == 2 and long % 3 == 1 and long**100 > scale**49,
                    "wrong positive-kernel composite shape")
            require(short**400 < w**9 and short**2500 <= scale**39,
                    "composite would be removed by a P12 or middle-band cutoff")
            require(w**3037 < short**200_000 < w**3038, "incorrect rigorous G interval")
            require(pow(2, w - 1, long) == 1024 and pow(2, w - 1, short) == 4,
                    "incorrect component Fermat residues")
            passing_bases = [1, 5 * long - 1, 6 * long + 1, w - 1]
            require(len(set(passing_bases)) == gcd(short - 1, long - 1)**2
                    and all(pow(base, w - 1, w) == 1 for base in passing_bases),
                    "incorrect complete set of passing bases")
            residue = 66664595395136127492267528215175814029357302572100346251695288638570
            require(pow(2, w - 1, w) == residue, "incorrect full Fermat residue")
            print(f"{name}: P=0, N_u=0, .03037 < G=D_u < .03038, Fermat residue={residue}")
        else:
            require(row["w_factors"] == [w] and pow(2, w - 1, w) == 1, "true center check failed")
            print(f"{name}: P=1, N_u=0, G=D_u=1, Fermat residue=1")
        print(f"  q={q}\n  p={p}")

    shift = data["false"]["q"] - data["true"]["q"]
    require(shift == 1050 * 4_194_319 * 24_559_340 and shift > 0, "incorrect cross-check difference")
    print(f"Common X={scale}\nCommon n={n}\nDifference={shift}")
    print(f"Verified {len(direct_factors)} distinct row primes with {len(verified)} total prime nodes.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses", type=Path, default=HERE / "witnesses.json")
    parser.add_argument("--certificates", type=Path, default=HERE / "prime_certificates.json")
    args = parser.parse_args()
    verify(json.loads(args.witnesses.read_text(encoding="utf-8")),
           json.loads(args.certificates.read_text(encoding="utf-8")))


if __name__ == "__main__":
    main()
