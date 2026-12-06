"""Outward one-axis companion debit with no tail charge on the other center."""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys


ASTRA = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ASTRA / "evening-1202"), str(ASTRA / "weight-part")]
from Chen39CompanionInverseCertificate import companion_tail, tail_multiplier
from Chen39InteriorExcisionCertificate import (
    TIGHT_EULER_HI, concave_weighted_integral, log_interval,
)
from Chen39TripleSwitchLayers import savings
from MixedBuchstabCertificate import UNIT, certify
from OrderedCompanionCertificate import gain


D = Q(".49998")
BETA = D
SCALE = 10**12


def check(a, c, other, cut, cap, prefix, mesh, use_layers):
    upper, lower = certify(c, mesh, D, a, other_c=other)
    initial = Q(int(lower[int(D*mesh)]), UNIT)
    marker = sum(
        Q(int(upper[int(D*mesh)-j-1]), 2*UNIT)*log_interval(Q(j+1, j), terms=4)[1]
        for j in range(int(a*mesh), int(cut*mesh))
    )
    one = concave_weighted_integral(
        lambda x: log_interval((1-x-cut)/cut)[1],
        lambda x: -1/(1-x-cut), a, cut, 2048,
    )
    none = concave_weighted_integral(
        lambda x: log_interval((1-2*x)/x)[1],
        lambda x: -2/(1-2*x)-1/x, cut, Q(1, 3), 512,
    )
    four = max(Q(0), 1-a-3*cut)**3/(36*a*cut**3)
    factor = TIGHT_EULER_HI*a/(D-2*(c+other))
    switched = factor*(one+2*none+four)
    terminal = 2*factor*log_interval((1-BETA)/BETA)[1]
    debit = companion_tail(c, cap+1, Q(1, 4000))*tail_multiplier(a, c, other, D)/2
    saved = gain(a, c, cut, cap, prefix, ys=8, xs=4, ps=1, other_c=other)/2
    extra = Q(0)
    if use_layers:
        terminal_gain, triple_gain = savings(
            a, (c+other)/2, D, BETA, composite=True, event_c=max(c, other),
            mark_cut=cut, continuous=True, retuned=True,
        )
        extra = terminal_gain+triple_gain
    ordinary = initial-marker-switched-terminal-debit
    total = ordinary+saved+extra
    print("parameters", a, c, other, cut, cap, prefix, mesh)
    print("initial down, marks up, switched up, terminal up, tail up, sorted down, layered down")
    print(*[int(x) for x in (
        (SCALE*initial).__floor__(), (SCALE*marker).__ceil__(),
        (SCALE*switched).__ceil__(), (SCALE*terminal).__ceil__(),
        (SCALE*debit).__ceil__(), (SCALE*saved).__floor__(), (SCALE*extra).__floor__(),
    )])
    print("ordinary without sorting, net with selected savings", (SCALE*ordinary).__floor__(),
          (SCALE*total).__floor__(), "in 1e-12 units", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--p9", action="store_true")
    parser.add_argument("--layers", action="store_true")
    parser.add_argument("--mesh", type=int, default=10000)
    args = parser.parse_args()
    if args.p9:
        check(*map(Q, (".092", ".011", ".0001", ".299")), 9, 7, args.mesh, args.layers)
    else:
        check(*map(Q, (".094", ".008", ".0001", ".301")), 10, 8, args.mesh, args.layers)


if __name__ == "__main__":
    main()
