"""Additional companion debits for the five-row .0065 coarse-left stock."""

import sys
from fractions import Fraction as Q
from pathlib import Path

CENTRAL = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CENTRAL / "evening-1202"))
sys.path.insert(0, str(CENTRAL / "weight-part"))
from Chen39CompanionInverseCertificate import companion_tails
from TwoBinCover import two_bin_cover


def main():
    a, c, B, Y, level = map(Q, (".092", ".0065", ".0245", ".0815", ".49998"))
    exp_gamma_upper = Q("1.782")
    multiplier = (
        2 * exp_gamma_upper * c / (level - 2*(a+c))
        + 2 * exp_gamma_upper**2 * a*c / (level/2-c)**2
    )
    # Both centre debits H_t are included in the multiplier. The strong
    # t-cutoff .299 is above the Selberg radius exponent level/2.
    tails = companion_tails(c, Q(1,1000), 30)
    unit = 10**12
    initial = 198348855
    for cap, total_order in ((14,26), (15,25)):
        single = (unit * multiplier * tails[cap+1]).__ceil__()
        joint = (unit * two_bin_cover(a,c,B,Y,cap,total_order,"sum",1000)).__ceil__()
        margin = initial - single - joint
        if margin <= 0:
            raise ArithmeticError("nonpositive margin")
        print(f"cap={cap} total={total_order} tail={single} joint={joint} net={margin} / 10^12")


if __name__ == "__main__":
    main()
