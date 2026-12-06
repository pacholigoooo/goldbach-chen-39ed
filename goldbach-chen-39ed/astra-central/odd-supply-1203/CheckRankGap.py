"""Outward costs of entire physical ranks, with the same two Chen endpoints."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "weight-part"))
from Chen39CompanionInverseCertificate import ratio_log_upper
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI, log_interval


SCALE = 10**12
D, A = Q(".49998"), Q(".092")
BASE = 26_604_523_563


def rank_gap(c, low, high):
    log_hi = ratio_log_upper(1/c)
    weak = TIGHT_EULER_HI*c/(D/2-A-c)
    low_mass = sum(log_hi**degree/factorial(degree) for degree in range(1,low))
    assert high + 1 > log_hi
    high_mass = log_hi**high/factorial(high)/(1-log_hi/(high+1))
    lower_fee = (SCALE*2*weak*low_mass).__ceil__()
    upper_fee = (SCALE*2*weak*high_mass).__ceil__()
    return lower_fee, upper_fee, BASE-lower_fee-upper_fee


def orientation():
    # Original split and inert cutoffs, no relaxation of either centre.
    c, split = Q(".0033"), Q(".0037")
    mean = (c+split)/2
    # 0.00349572 is a rational strict upper bound on sqrt(.0033*.0037).
    root = Q(".00349572")
    assert root**2 >= c*split
    weak = TIGHT_EULER_HI*root/(D/2-A-mean)
    edges = [c, split]
    edges.extend(split + (Q(1,3)-split)*i/2048 for i in range(1,2049))
    mass = Q(0)
    for lo, hi in zip(edges, edges[1:]):
        lower_split = max(lo, split)
        log_upper = ratio_log_upper((1-lo-lower_split)/lower_split)
        mass += log_upper*log_interval((1-lo)/(1-hi), terms=6)[1]
    # A different, two-coordinate sum: exact h=1, h=2 and all h>=3 bands.
    d1, d2, d3 = Q(".20"), Q(".008"), Q(".0034")
    log_size = lambda end: log_interval((1-c)/(1-end))[1]
    l_split = ratio_log_upper((1-c-split)/split)
    row_1 = log_size(d1)
    row_2 = l_split*log_size(d2)
    # The mass for h>=3 is bounded by the full exponential series.
    row_3 = log_size(d3)/split
    triple = (SCALE*weak*mass).__ceil__()
    sided = (2*SCALE*weak*(row_1+row_2+row_3)).__ceil__()
    print("old cutoffs: all one-centre h=2 with inert smallest", triple,
          "remaining", BASE-triple)
    print("old cutoffs: two h-specific inert ranges", sided,
          "remaining", BASE-sided)
    assert BASE-triple > 2_000_000_000 and BASE-sided > 0


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--c", type=Q, default=Q(".000001"))
    parser.add_argument("--low", type=int, default=4)
    parser.add_argument("--high", type=int, default=29)
    args = parser.parse_args()
    assert 0 < args.c <= Q(".0033") and 2 <= args.low < args.high
    lo, hi, net = rank_gap(args.c, args.low, args.high)
    print("units=1e-12 base", BASE, "ranks 2 through", args.low, "upper", lo,
          "ranks above", args.high, "upper", hi, "net", net, flush=True)
    assert net > 0
    orientation()
