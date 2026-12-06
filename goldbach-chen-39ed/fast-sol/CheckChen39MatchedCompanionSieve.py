"""Outward rational bounds for the two companion marks and their matchings."""

from fractions import Fraction as Q
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "astra-central/weight-part"))
from Chen39TightDHR import dhr_envelopes


SCALE = 10**14
MESH = 12000
STEP = Q(1, 4000)
CONFIGS = (
    ("both-even", Q(".725"), Q(".0825"), Q(".44"), Q(".44"), Q(".333"), 4, 4, Q(".24")),
    ("odd-even", Q(".98"), Q(".118"), Q(".59"), Q(".405"), Q(".434"), 3, 4, Q(".26")),
)


def log_bounds(x):
    """Atanh series with the tail of a positive geometric series."""
    assert x >= 1
    v = (x - 1) / (x + 1)
    v2 = v * v
    power, lower = v, Q(0)
    for j in range(15):
        lower += 2 * power / (2*j + 1)
        power *= v2
    return lower, lower + 2*power / (31*(1-v2))


def exact_slice(t, lo, hi, b0, b1, upward):
    """Bound the integral from lo to hi of (1/u-1/b0)(1/(t-u)-1/b1)."""
    log_u = log_bounds(hi/lo)
    log_v = log_bounds((t-lo)/(t-hi))
    u_coeff = 1/t - 1/b1
    v_coeff = 1/t - 1/b0
    return (
        (hi-lo)/(b0*b1)
        + u_coeff*log_u[upward if u_coeff >= 0 else not upward]
        + v_coeff*log_v[upward if v_coeff >= 0 else not upward]
    )


def one_label_upper(theta, a, b, rank, upper):
    lam = rank-1/b
    total = 0
    x = a
    while x < b:
        y = min(x+STEP, b)
        mass = (log_bounds(y/x)[1]-(y-x)/b)/lam
        total += (mass * upper[int((theta-y)/a*MESH)]).__ceil__()
        x = y
    return Q(total, SCALE)


def paired_bounds(theta, a, b0, b1, end, k0, k1, rho, upper, lower):
    lam0, lam1 = k0-1/b0, k1-1/b1
    w0, w1 = (1-a/b0)/lam0, (1-a/b1)/lam1
    assert 0 < w0 < 1 and 0 < w1 < 1
    root_lower = Q(".7") if k0 == k1 else Q(2, 3)
    assert root_lower**4 <= (1-w0)*(1-w1)
    assert rho >= 2/(1+root_lower)**4
    assert 2*end < theta and end-a <= min(b0, b1)
    count = (end-2*a)/STEP
    assert count.denominator == 1

    masses_upper = []
    credit = 0
    for j in range(int(count)):
        left = 2*a+j*STEP
        right = left+STEP
        lo = STEP*exact_slice(right, a, left-a, b0, b1, False)/(lam0*lam1)
        hi = STEP*exact_slice(left, a, right-a, b0, b1, True)/(lam0*lam1)
        mass_lo = max(0, (SCALE*lo).__floor__())
        mass_hi = (SCALE*hi).__ceil__()
        assert mass_lo <= mass_hi
        masses_upper.append(mass_hi)
        credit += mass_lo*lower[int((theta-right)/a*MESH)]

    kernels = [
        upper[int((theta-4*a-(j+2)*STEP)/a*MESH)]
        for j in range(2*len(masses_upper)-1)
    ]
    assert all(kernel > 0 for kernel in kernels)
    debit = 0
    for i, u in enumerate(masses_upper):
        debit += u*u*kernels[2*i]
        debit += 2*sum(u*masses_upper[j]*kernels[i+j] for j in range(i))
    return Q(credit, SCALE**2), rho*Q(debit, 2*SCALE**3)


def certify():
    _, upper, lower, _ = dhr_envelopes(mesh=MESH, scale=SCALE, end=10)
    for name, theta, a, b0, b1, end, k0, k1, rho in CONFIGS:
        base = Q(lower[int(theta/a*MESH)], SCALE)
        first_debit = one_label_upper(theta, a, b0, k0, upper)
        second_debit = one_label_upper(theta, a, b1, k1, upper)
        credit, fourth = paired_bounds(theta, a, b0, b1, end, k0, k1, rho, upper, lower)
        margin = base-first_debit-second_debit+credit-fourth
        assert margin > Q(1, 4000)
        print(name, *(f"{float(x):.10f}" for x in (
            base, first_debit, second_debit, credit, fourth, margin
        )))


if __name__ == "__main__":
    certify()
