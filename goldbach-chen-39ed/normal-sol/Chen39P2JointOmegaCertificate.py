"""Rational joint budgets on the fixed-five prime-cofactor row."""

from fractions import Fraction as Q
from math import comb, factorial

from Chen39P2ElevenCertificate import (
    EULER_HI,
    LEVEL,
    basic_budgets,
    check_euler,
    companion_tail,
)
from Chen39CompanionInverseCertificate import ratio_log_upper
from Chen39P2ElevenShortCertificate import inverse_q, inverse_v, short_budgets


def bands():
    """The two old high cuts, and the low rank with enough space for the wheel."""
    rank = 140
    kappa = Q(1, 1_140_000)
    theta = Q(499_999, 1_000_000)
    assert LEVEL + 8 * (rank + 2) * kappa < theta < Q(1, 2)
    assert Q(87, 32) ** 168 / 4**rank < Q(5, 10**12)
    return Q(9, 100), Q(9, 2000), kappa


def mark_fallback(a, c):
    """The separate truncated eleven-label upper budget, at the original low cut."""
    kappa = Q(1, 2_272_000)
    delta = Q(167, 500)
    unit = delta / 4
    a0, a1, a2, a3 = Q(6077, 500), Q(347, 500), Q(203, 500), Q(36, 125)
    assert delta > Q(1, 3)
    for ratio, bound in zip((unit / kappa, Q(2), Q(3, 2), Q(4, 3)), (a0, a1, a2, a3)):
        assert ratio_log_upper(ratio) < bound
    k = 11
    volume = (
        a0**11
        + 11 * a0**10 * (a1 + a2 + a3)
        + comb(11, 2) * a0**9 * (a1**2 + 2 * a1 * a2)
        + comb(11, 3) * a0**8 * a1**3
    )
    score = Q(comb(33, 11), 3)
    assert score == 64_512_240
    depth = (LEVEL - delta) / (2 * a)
    assert depth == Q(11, 12)
    debit = EULER_HI * volume / ((depth - c / a) * factorial(k) * score)
    assert debit < Q(1826, 10**6)
    return debit


def certify():
    check_euler()
    a, c, kappa = bands()
    radius = LEVEL / 2
    baseline, mark, triple, _, _ = basic_budgets(a, c, Q(63, 10))
    v_tail = companion_tail(c, 12, step=Q(1, 1000))
    v_debit = v_tail * (
        EULER_HI * c / (radius - a) + 2 * EULER_HI**2 * a * c / radius**2
    ) / 2
    q_tail = companion_tail(kappa, 28, step=Q(1, 2000), last=46)
    q_debit = q_tail * (
        EULER_HI * kappa / (radius - a - c)
        + 2 * EULER_HI**2 * kappa * a / (radius - c)**2
    ) / 2
    presieve_slack = Q(1, 10**8)
    margin_before_q = baseline - mark - triple - v_debit
    margin = margin_before_q - q_debit - presieve_slack
    mark_debit = mark_fallback(a, c)
    assert q_tail < Q(195_198, 1000)
    assert q_debit < Q(1_798_355, 10**9)
    assert margin_before_q > Q(2_051_984, 10**9)
    assert margin > Q(253, 10**6)
    assert margin_before_q - mark_debit - presieve_slack > Q(225, 10**6)
    for label, value, is_lower in (
        ("margin before q", margin_before_q, True),
        ("q stock", q_tail, False),
        ("q debit", q_debit, False),
        ("joint margin with low-rank slack", margin, True),
        ("separate eleven-label q debit", mark_debit, False),
    ):
        scaled = 10**9 * value
        integer = scaled.__floor__() if is_lower else scaled.__ceil__()
        print(f"{label}: {integer}/1000000000")


def certify_short():
    """Use the sharper Farey support and the eventual uniform block mass."""
    rank = 8
    theta = Q(499_999, 1_000_000)
    assert 5 * ratio_log_upper(Q(2)) < Q(7, 2)
    mass = Q(7, 2)
    first = 2 * rank + 3
    tail = 2**7 * mass**first / (factorial(first) * (1 - mass / (first + 1)))
    assert tail < Q(28, 10**6)

    a, c, depth = Q(189, 2000), Q(23, 5000), Q(61, 10)
    for cap, level, denominator, bins, before_min, debit_max, margin_min in (
        (21, LEVEL, 42_500, 2048, Q(6_831_807, 10**9), Q(4_379, 10**6), Q(2_200, 10**6)),
        (20, Q(249, 500), 21_100, 4096, Q(4_616_410, 10**9), Q(3_981_225, 10**9), Q(413, 10**6)),
    ):
        kappa = Q(1, denominator)
        assert level + (4 * rank + 10) * kappa < theta < Q(1, 2)
        base, mark, one, zero = short_budgets(a, c, depth, bins=bins, level=level)
        before_q = base - mark - one - zero - inverse_v(a, c, 11, level=level)
        q_debit = inverse_q(a, c, kappa, cap, level=level)
        margin = before_q - q_debit - 8 * tail
        assert before_q > before_min
        assert q_debit < debit_max
        assert margin > margin_min
        for label, value, is_lower in (
            ("margin before q", before_q, True),
            ("q debit", q_debit, False),
            ("uniform Farey rank tail", tail, False),
            ("joint margin", margin, True),
        ):
            scaled = 10**9 * value
            integer = scaled.__floor__() if is_lower else scaled.__ceil__()
            print(f"P{cap} short mark {label}: {integer}/1000000000")


if __name__ == "__main__":
    certify()
    certify_short()
