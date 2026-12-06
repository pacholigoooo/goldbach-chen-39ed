"""Actual first-split cylinder and the exactly cancelled inert/2-split sector."""

from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"weight-part"))
from Chen39CompanionInverseCertificate import ratio_log_upper
from Chen39InteriorExcisionCertificate import log_interval


SCALE = 10**12


def log_lower(t):
    assert t >= 1
    count = 0
    while t >= 2:
        t /= 2
        count += 1
    return count*log_interval(Q(2))[0]+log_interval(t, terms=12)[0]


def triple_sector(split, inert, theta, bins=800):
    pivot = theta/3
    last = (1-inert)/2
    kept, removed = 0, 0
    for left, right in ((split,pivot),(pivot,last)):
        for i in range(bins):
            lo = left+(right-left)*i/bins
            hi = left+(right-left)*(i+1)/bins
            log_range = log_interval(hi/lo,terms=6)
            denominator = lo if left==pivot else theta-2*hi
            value = ratio_log_upper((1-inert-lo)/denominator)
            kept += (SCALE*log_range[1]*value).__ceil__()
            if left != pivot:
                saved = log_lower((theta-2*hi)/hi)
                removed += (SCALE*log_range[0]*saved).__floor__()
    return removed, kept


if __name__ == "__main__":
    for eta in map(Q, (".0035", ".1", ".15")):
        saved, left = triple_sector(eta, Q(".0033"), Q(".49"))
        cube = (SCALE*log_lower(Q(".49")/(3*eta))**3/6).__floor__()
        print("split threshold", eta, "whole exact sector lower", saved,
              "remaining h=2 weight angular upper", left,
              "h=3 all three short exact lower", cube, "units 1e-12", flush=True)
    bank4 = Q(83367888,SCALE)
    gain = bank4*Q(".004")
    print("four-tag bank coefficient", bank4, "two axes paid >=", gain,
          "strict increment at D=X^.05 >=", gain/18)
    assert gain == Q(333471552,10**15)
