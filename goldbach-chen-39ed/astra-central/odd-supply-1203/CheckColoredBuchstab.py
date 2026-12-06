"""Outward estimates for prescribed split-prime hits on the two Chen centers."""

import argparse
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys


BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "evening-1202"))
from MixedBuchstabCertificate import UNIT, certify
from Chen39InteriorExcisionCertificate import (
    TIGHT_EULER_HI, concave_weighted_integral, log_interval,
)
from Chen39CompanionInverseCertificate import companion_tails, tail_multiplier


DISTRIBUTION = Q(".49998")
SCALE = 10**12


def switch_integrals(a, mark):
    one = concave_weighted_integral(
        lambda t: log_interval((1 - t - mark) / mark)[1],
        lambda t: -1 / (1 - t - mark), a, mark, 2048,
    )
    none = concave_weighted_integral(
        lambda t: log_interval((1 - 2*t) / t)[1],
        lambda t: -2 / (1 - 2*t) - 1/t, mark, Q(1, 3), 512,
    )
    four = max(Q(0), 1 - a - 3*mark)**3 / (36*a*mark**3)
    return one + 2*none + four


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--split", type=Q, required=True)
    parser.add_argument("--inert", type=Q, required=True)
    parser.add_argument("--tag", type=Q, nargs=2, required=True)
    parser.add_argument("--a", type=Q, default=Q(".094"))
    parser.add_argument("--mark", type=Q, default=Q(".300"))
    parser.add_argument("--grid", type=int, default=10000)
    parser.add_argument("--minimum", type=Q, nargs=3,
                        help="Required normalized lower bounds for zero, one, and two hits.")
    parser.add_argument("--rank-caps", type=int, nargs=3,
                        help="Optional caps on each original integer for zero, one, and two hits.")
    parser.add_argument("--profile", type=int, nargs=3, metavar=("U","W","CAP"),
                        help="Check a single pair of prescribed, unordered hit counts and a common rank cap.")
    args = parser.parse_args()
    if args.profile and (args.minimum or args.rank_caps):
        parser.error("--profile supplies its own cap and positivity test")
    a, mark, c, C = args.a, args.mark, args.inert, args.split
    start, end = args.tag
    assert 0 < c < C < a < mark < Q(1, 3) and 4*mark > 1
    assert 0 < start < end <= C
    assert all((t*args.grid).denominator == 1 for t in (c, C, a, mark))
    if args.rank_caps or args.profile:
        if args.profile:
            hu, hw, cap = args.profile
            assert min(hu,hw) >= 0 and max(hu,hw)+2 <= cap <= 32
        else:
            assert min(args.rank_caps) >= 3 and max(args.rank_caps) <= 32
        assert c <= start
        tails = companion_tails(c, Q(1, 1200), 32)
    upper, lower = certify(C, args.grid, DISTRIBUTION, a, other_c=c)
    logs = [log_interval(Q(j + 1, j), terms=4)[1]
            for j in range(int(a*args.grid), int(mark*args.grid))]
    integral = switch_integrals(a, mark)
    label_mass = log_interval(end/start)[0] / 2
    profiles = [(hu,hw)] if args.profile else [(0,0),(1,0),(1,1)]
    for flags in profiles:
        hits = sum(flags)
        label = label_mass**hits/(factorial(flags[0])*factorial(flags[1]))
        level = DISTRIBUTION - hits*end
        last = (level*args.grid).__floor__()
        forward = Q(int(lower[last]), UNIT)
        debit = sum(Q(int(upper[last-j-1]), 2*UNIT)*lg
                    for j, lg in enumerate(logs, start=int(a*args.grid)))
        switch = TIGHT_EULER_HI * a * integral / (level - 2*(c+C))
        parts = ((forward*SCALE).__floor__(), (debit*SCALE).__ceil__(),
                 (switch*SCALE).__ceil__())
        balance = parts[0] - parts[1] - parts[2]
        physical = (balance*label).__floor__() if balance > 0 else None
        print(f"hits={hits} level={level} base={parts[0]} mark={parts[1]} "
              f"switch={parts[2]} net={balance} after_tag={physical}", flush=True)
        if args.rank_caps or args.profile:
            cap = args.profile[2] if args.profile else args.rank_caps[hits]
            fee = Q(0)
            for own, opposite in (flags, flags[::-1]):
                remaining_size = 1 - own*end
                inverse_level = DISTRIBUTION*remaining_size - opposite*end
                rate = tail_multiplier(a, c, c, inverse_level)
                fee += C/c * rate * tails[cap+1-own] / (2*remaining_size)
            outward_fee = (SCALE*fee).__ceil__()
            physical = ((balance-outward_fee)*label).__floor__()
            print(f"  both at most {cap}: inverse_upper={outward_fee} "
                  f"after_rank_and_tag={physical}", flush=True)
            if args.profile:
                assert physical > 0
        if args.minimum:
            assert physical is not None and physical > SCALE*args.minimum[hits]


if __name__ == "__main__":
    main()
