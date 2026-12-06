"""Outward rational right-stock budgets on scale X**(491/500)."""

from fractions import Fraction as Q

from Chen39CompanionInverseCertificate import certify_row


THETA = Q(491, 500)
LOWER = Q(21, 200) / THETA


def check():
    full_gap = Q(29, 100) / THETA, Q(37, 125) / THETA
    margin14 = certify_row(
        14, Q(3, 2000), Q(31, 5), Q(1, 2), *full_gap,
        a=LOWER, dhr_depth=Q(19, 2),
    )[1]
    # This second row spends an optional band on top of the required P13
    # endpoints. It also gives a strictly positive margin for the endpoints.
    interior13 = Q(29, 100) / THETA, Q(73, 250) / THETA
    margin13 = certify_row(
        13, Q(21, 10000), Q(31, 5), Q(1, 2), *interior13,
        a=LOWER, dhr_depth=Q(37, 4),
    )[1]
    assert margin14 > Q(105, 10000)
    assert margin13 > Q(45, 10000)


if __name__ == "__main__":
    check()
