"""Verify a real two-companion, one-visible-divisor moment in the original window."""

from fractions import Fraction as Q
from pathlib import Path
import sys

directory = Path(__file__).resolve().parent
sys.path.insert(0, str(directory / "weight-part"))
sys.path.insert(0, str(directory.parents[1] / "tools"))

import Chen39PrimeQTwoCompanionsCertificate as primary
from Chen39CompanionInverseCertificate import companion_tail, tail_multiplier


def check():
    a = Q(104, 1000)
    label_lo, cutoff = Q(11, 10000), Q(12, 10000)
    level = Q(4973, 10000)
    primary.LEVEL = level
    assert level + 2*cutoff + Q(1, 20000) < Q(4999, 10000)
    baseline, forward, switched, _ = primary.main_budgets(a, cutoff, Q(32, 5))
    before = baseline-forward-switched
    # Each companion is its prescribed short label times a cofactor in P14.
    tail = companion_tail(cutoff, 15, step=Q(1, 2000))
    debit = tail_multiplier(a, cutoff, cutoff, level)*tail/(1-cutoff)
    harmonic = primary.log_interval(cutoff/label_lo)[0]
    net = (before-debit)*harmonic**2
    assert net > Q(49, 10**6)
    # log r / log m < .0013 on the two physical companion windows eventually.
    y_upper = Q(13, 10000)
    gain = label_lo - 6*y_upper**3
    signed = net*gain**2
    positive_false = net*(label_lo**3*(2-y_upper)*(3-2*y_upper))**2
    assert signed > Q(59, 10**12)
    assert positive_false > Q(3, 10**21)
    print("Chen forward lower, both cofactor P14 debits, before label summation:",
          float(before), float(debit), float(before-debit))
    print("true q,v in P2; one short label on each companion; raw mass lower:", float(net))
    print("both visible short-moment gains; both positive short prime scores on wrong points:",
          float(signed), float(positive_false))


def original_t_stock():
    exponent = Q(1, 10**6)
    # Allocate both prime labels out of the old low-sieve support itself.
    assert exponent + 2*exponent < Q(5, 10**6)
    log_two = primary.log_interval(Q(2))[0]
    for name, margin, tail, threshold in (
            ("P13 original exterior", Q(12553, 10**8), Q(15667, 10**6), Q(602, 10**7)),
            ("P14 simultaneous two gaps", Q(28976, 10**8), Q(10694, 10**6), Q(1391, 10**7))):
        adjusted = (margin-tail*exponent/(1-exponent))*log_two**2
        assert adjusted > threshold
        y_upper = 2*exponent
        gain = exponent/2-6*y_upper**3
        assert adjusted*gain**2 > Q(1, 10**17)
        print(name, "two uniquely marked cofactors mass; signed short-moment gain:",
              float(adjusted), float(adjusted*gain**2))


if __name__ == "__main__":
    check()
    original_t_stock()
