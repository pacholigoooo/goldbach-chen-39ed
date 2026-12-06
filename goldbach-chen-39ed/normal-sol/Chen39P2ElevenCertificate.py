"""Rational bounds for the fixed-five simultaneous P2/P11 sieve ledger."""

from fractions import Fraction as Q
from pathlib import Path
import sys

HERE = Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / "tools"))
sys.path.insert(0, str(HERE.parents[1] / "astra-central" / "weight-part"))

from Chen39CofactorP2MomentCertificate import (
    EULER_HI,
    LEVEL,
    basic_budgets,
    check_euler,
)
from Chen39CompanionInverseCertificate import companion_tail


def certify():
    check_euler()
    a, c = Q(9, 100), Q(9, 2000)
    radius = LEVEL / 2
    assert a < radius < Q(1, 3)
    baseline, mark, switch, _, _ = basic_budgets(a, c, Q(63, 10))
    tail = companion_tail(c, 12, step=Q(1, 1000))
    regular = EULER_HI * c / (radius - a)
    no_mark = 2 * EULER_HI**2 * a * c / radius**2
    v_debit = (regular + no_mark) * tail / 2
    margin = baseline - mark - switch - v_debit

    for label, value in (
        ("baseline lower", baseline),
        ("t-mark upper", mark),
        ("triples upper", switch),
        ("v-stock upper", tail),
        ("v-regular fee upper", regular),
        ("v-no-mark fee upper", no_mark),
        ("v-debit upper", v_debit),
        ("margin lower", margin),
    ):
        if label.endswith("lower"):
            unit = (10**9 * value).__floor__()
        else:
            unit = (10**9 * value).__ceil__()
        print(f"{label}: {Q(unit, 10**9)}")

    assert baseline > Q(9985, 10000)
    assert mark < Q(7988, 10000)
    assert switch < Q(18132, 100000)
    assert tail < Q(364, 1000)
    assert v_debit < Q(1665, 100000)
    assert margin > Q(2, 1000)

if __name__ == "__main__":
    certify()
