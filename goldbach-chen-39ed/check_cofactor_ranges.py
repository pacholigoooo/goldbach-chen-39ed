"""Check the signed cofactor decomposition and its separated convolution on a finite window."""

import argparse
from collections import Counter
from functools import cache
from math import isqrt

from check_chen_window import chen_table, trial_factors
from check_symmetric_mass import convolve, log_floor


def check(scale, lower, upper, anchor_cut, shift_cut):
    top = 2 * scale
    if not (scale >= 8 and 1 <= lower < upper and min(anchor_cut, shift_cut) >= 0):
        raise ValueError("use X >= 8, 1 <= lower < upper, and nonnegative sieve cutoffs")
    genuine = chen_table(top + 6)
    block = range(3 * scale // 5 + 1, 2 * (3 * scale // 5) + 1)

    @cache
    def factors(t):
        return tuple(trial_factors(t))

    def squarefree(items):
        return len(items) == len(set(items))

    def binned_lambda_two(t):
        # For a squarefree t the exact log polynomial has these coefficients.
        primes = factors(t)
        if len(primes) == 1:
            return log_floor(t) ** 2
        if len(primes) == 2 and primes[0] != primes[1]:
            return 2 * log_floor(primes[0]) * log_floor(primes[1])
        return 0

    def independent_weight(t):
        # Evaluate the ordered divisor convolution directly on the squarefree support.
        value = log_floor(t) ** 2 if len(factors(t)) == 1 else 0
        for d in range(2, isqrt(t) + 1):
            if t % d:
                continue
            e = t // d
            if len(factors(d)) == len(factors(e)) == 1:
                value += (1 if d == e else 2) * log_floor(d) * log_floor(e)
        return value

    left = [0] * (top + 1)
    right = [0] * (top + 1)
    tagged = {}
    adjusted = {}
    for q in block:
        if not genuine[q] or min(factors(q) + factors(q + 2)) <= anchor_cut:
            continue
        left[q] = 1
        a, b = factors(q + 6), factors(q + 8)
        stripped = (q + 8) // 5 if (q + 8) % 5 == 0 else q + 8
        if (q % 6 != 5 or min(a + factors(stripped)) <= shift_cut
                or not squarefree(a) or not squarefree(b)):
            continue
        value = binned_lambda_two(q + 6) * binned_lambda_two(q + 8)
        if value != independent_weight(q + 6) * independent_weight(q + 8):
            raise ArithmeticError(f"factor expansion mismatch at {q}")
        forced_five = (q + 8) % 5 == 0
        if forced_five:
            side = log_floor(q + 8) * log_floor(stripped) if len(factors(stripped)) == 1 else 0
        else:
            side = independent_weight(q + 8)
        corrected = log_floor(q + 6) ** 2 * side if len(a) == 1 else 0
        if bool(corrected) != bool(genuine[q + 6]):
            raise ArithmeticError(f"corrected weight has wrong support at {q}")
        if corrected:
            adjusted[q] = forced_five
        if value == 0:
            continue
        if len(a) == 1:
            tag = "prime"
        elif a[0] <= lower:
            tag = "small"
        elif a[0] >= upper:
            tag = "large"
        else:
            tag = "middle"
        tagged[q] = tag, value
        if tag != "middle":
            right[q] = value

    coefficient = convolve(left, right)
    window = [n for n in range(scale + scale // 2 + 1, top + 1) if n % 6 == 4]
    report = Counter()
    for n in window:
        separate, physical = Counter(), Counter()
        extra, true_mass = 0, 0
        for q, (tag, value) in tagged.items():
            p = n - q
            if p < 0 or not left[p]:
                continue
            separate[tag] += value
            all_factors = sum((factors(t) for t in (p, p + 2, q, q + 2, q + 6, q + 8)), ())
            if squarefree(all_factors):
                physical[tag] += value
                if genuine[p] and genuine[q] and genuine[q + 6]:
                    true_mass += value
                    if q not in adjusted:
                        raise ArithmeticError(f"lost a corrected witness for {n} at {q}")
                    if anchor_cut >= 5 and n % 5 in (1, 4) and not adjusted[q]:
                        raise ArithmeticError(f"forced factor 5 missing for {n} at {q}")
            elif tag != "middle":
                extra += value
        net = sum(separate.values()) - separate["middle"]
        net_physical = sum(physical.values()) - physical["middle"]
        if coefficient(n) != net or net != net_physical + extra:
            raise ArithmeticError(f"separation or square-collision accounting failed at {n}")
        if net_physical != true_mass + physical["small"] + physical["large"]:
            raise ArithmeticError(f"cofactor classification failed at {n}")
        report.update({tag: mass for tag, mass in physical.items()})
        report["cross_or_square_removed"] += extra
    print(f"X={scale}, window={len(window)}, cofactor cutoffs={lower},{upper}, "
          f"anchor cutoff={anchor_cut}, shift cutoff={shift_cut}")
    print("Physical integer weights and removed weight:", dict(sorted(report.items())))
    print("Every coefficient agrees with direct enumeration and both decompositions.")
    print("Distinct positive corrected endpoints before pairing, with and without forced 5:",
          sum(adjusted.values()), len(adjusted) - sum(adjusted.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scale", type=int)
    parser.add_argument("--lower", type=int, default=13)
    parser.add_argument("--upper", type=int, default=43)
    parser.add_argument("--anchor-cut", type=int, default=7)
    parser.add_argument("--shift-cut", type=int, default=7)
    args = parser.parse_args()
    check(args.scale, args.lower, args.upper, args.anchor_cut, args.shift_cut)
