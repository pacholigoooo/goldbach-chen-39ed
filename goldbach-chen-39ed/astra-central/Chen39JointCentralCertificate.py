"""Verify two disjoint interior exclusions in a single half-mark sieve."""

from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "weight-part"))
from Chen39InteriorExcisionCertificate import LEVEL, TIGHT_EULER_HI, certify
from Chen39CompanionInverseCertificate import certify_row
from Chen39CentralTypeIILayers import EULER_HI, check_euler, layered_rate, log_odds


def replace_terminal_and_debit(a, c, original_rate, original_margin, second_lo, second_hi):
    terminal = Q(491, 1000)
    terminal_rate, _, _ = layered_rate(terminal, a, c)
    second_rate, _, _ = layered_rate(second_lo, a, c)
    # The first pass used this same upper rational integration endpoint for
    # its near-square charge. It may therefore be replaced term for term.
    terminal_integral = log_odds(terminal, Q(1, 2))[1]
    old_terminal = original_rate * terminal_integral
    new_terminal = terminal_rate * terminal_integral
    second_fee = second_rate * log_odds(second_lo, second_hi)[1]
    margin = original_margin + old_terminal - new_terminal - second_fee
    print("near-square old and replacement fees", float(old_terminal), float(new_terminal))
    print("second interval, rate and fee", float(second_lo), float(second_hi), float(second_rate), float(second_fee))
    print("joint lower margin", float(margin), flush=True)
    assert old_terminal > new_terminal
    return margin


def verify(a, c, depth, b, reject, divisor, bins, second_lo, second_hi,
           guaranteed_margin, *, tight=False, level=LEVEL):
    first_lo, first_hi = Q(29, 100), Q(296, 1000)
    terminal = Q(491, 1000)
    assert a < first_lo < first_hi < (1-a)/3 < second_lo < second_hi < terminal
    first_fee, original_margin = certify(
        a, c, depth, b, order=7, reject=reject, divisor=divisor, bins=bins,
        gap_upper=first_hi, sharp=True, markov=tight, tight=tight, level=level,
    )
    original_rate = 2*(TIGHT_EULER_HI if tight else EULER_HI)*a/(level-4*c)
    print(f"P{reject-1} first interval and fee", float(first_lo), float(first_hi), float(first_fee))
    assert replace_terminal_and_debit(a, c, original_rate, original_margin,
                                      second_lo, second_hi) > guaranteed_margin


def verify_p15():
    a, c, level = Q(105, 1000), Q(1, 1000), Q(24999, 50000)
    _, margin = certify_row(15, c, Q(127, 20), Q(491, 1000), Q(29, 100),
                            Q(296, 1000), dhr_depth=Q(19, 2), level=level, a=a)
    old = 2*TIGHT_EULER_HI*a/(level-4*c)
    assert replace_terminal_and_debit(a, c, old, margin, Q(46944, 100000),
                                      Q(47056, 100000)) > Q(15, 100000)


def verify_p14_from_fine_margin():
    # The full P14 certificate already charges the terminal and the first band.
    # Subtract only the new disjoint band from its outward rounded lower bound.
    a, c = Q(105, 1000), Q(15, 10000)
    lo, hi = Q(46975, 100000), Q(47025, 100000)
    rate, _, _ = layered_rate(lo, a, c)
    fee = rate * log_odds(lo, hi)[1]
    remaining = Q(179517, 10**8)-fee
    assert remaining > Q(27, 100000)
    print("P14 same-point extra band, charged rate, fee, remaining margin:",
          float(lo), float(hi), float(rate), float(fee), float(remaining), flush=True)


if __name__ == "__main__":
    check_euler()
    verify(Q(105, 1000), Q(6, 10000), Q(131, 20), Q(111, 500),
           19, 4500, 8800, Q(4691, 10000), Q(4709, 10000), Q(1, 10000))
    verify(Q(105, 1000), Q(7, 10000), Q(13, 2), Q(219, 1000),
           18, 2468, 13500, Q(46993, 100000), Q(47007, 100000), Q(2, 100000),
           tight=True, level=Q(24999, 50000))
    verify_p15()
    verify_p14_from_fine_margin()
