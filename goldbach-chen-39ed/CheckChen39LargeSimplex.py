"""Rational lower bounds in Polymath8b, Theorem 6.7 (journal Theorem 40)."""

from fractions import Fraction as Q
from math import ceil, floor
from functools import cache

from CheckChen39FourFactorSwitch import SCALE, log_interval


@cache
def log_bounds(x):
    """Use power-of-two reduction and the established 30-term atanh enclosure."""
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    shift = 0
    while x > 2:
        x /= 2
        shift += 1
    lo, hi = log_interval(x)
    lo2, hi2 = log_interval(Q(2))
    return Q(lo + shift*lo2, SCALE), Q(hi + shift*hi2, SCALE)


def upper_round(x):
    return Q(ceil(x*SCALE), SCALE)


def lower_round(x):
    return Q(floor(x*SCALE), SCALE)


def simplex_bound(k, c, cutoff, tau, cells=2048):
    K = k - 1
    v = K * cutoff / c
    z = v / (1+v)
    lv_low, lv_high = log_bounds(1+v)
    mean_lo = lower_round(c / K * (lv_low-z) / z)
    mean_hi = upper_round(c / K * (lv_high-z) / z)
    moment2 = upper_round((c / K)**2 * (v+z-2*lv_low) / z)
    var_hi = upper_round(moment2-mean_lo**2)
    assert mean_lo > 0 and var_hi > 0
    assert k*mean_hi <= 1-tau and k*mean_hi < 1-cutoff
    gap = 1+tau-k*mean_hi
    denominator = (1+tau/2)*(1-k*var_hi/gap**2)
    assert gap > 0 and denominator > 0

    # Riemann upper sums for (108). The logarithm and its reciprocal use
    # opposite endpoints. The other powers are monotone on the interval.
    total = Q(0)
    for row in range(cells):
        left = 1+tau*row/cells
        right = 1+tau*(row+1)/cells
        gap_lo = left-k*mean_hi
        gap_hi = right-k*mean_lo
        log_lo = log_bounds(gap_lo/cutoff)[0]
        log_hi = log_bounds(gap_hi/cutoff)[1]
        assert gap_lo > 0 and log_lo > 0
        term = right*(log_hi + k*var_hi/(4*gap_lo**2*log_lo))
        total += upper_round(term + right**2/(4*k*cutoff))
    Z = total/cells

    # (109) uses log(1+x) <= x. The remaining integrals are elementary.
    Z3 = k*moment2/cutoff
    s = tau*K/(k*c)
    log_w = log_bounds((v+s)/(s*(v+1)))
    assert s != 1
    W = log_bounds(1+s/v)[1] + s*log_w[1 if s < 1 else 0]/((1-s)*z)
    V = 1 + log_bounds((v+2)/(2*(v+1)))[1]/z
    log_k_lo, log_k_hi = log_bounds(Q(k))
    Xp = log_k_hi*c*c/tau
    u0 = max(abs(1-K*m-c+tau/2) for m in (mean_lo,mean_hi))
    U = log_k_hi/c * (u0**2+tau**2/12+K*var_hi)
    assert min(Z,Z3,W,V,Xp,U) > 0
    return lower_round(Q(k,K)*(log_k_lo-(Z+Z3+W*Xp+V*U)/denominator))


def divisor_score(k, M, radius, epsilon, extra, order, cutoff_power, wanted):
    # Exact radial beta integral; approximate smoothly inside a strict margin.
    derivative = Q(order*(k+2*order),2*(2*order-1))
    charge = Q(1001,1000)/extra * (derivative/(radius*epsilon)+2)
    return ((radius-charge/(2**cutoff_power)) * (1-epsilon)*M - (wanted-1))


if __name__ == "__main__":
    # k, c, T, tau are rational. The final threshold is rounded down.
    cases = ((50000, ".09045", ".08718", ".1149", "8.16"),
             (310000, ".07741", ".07460", ".1014", "9.97"))
    for k, c, T, tau, cutoff in cases:
        M = simplex_bound(k,Q(c),Q(T),Q(tau))
        assert M > Q(cutoff)
        best = None
        radius = Q(".24987")
        extra = Q(".29")
        for j in range(1,201):
            eps = Q(j,1000)
            if 2*radius*(1+extra+eps/3) >= Q(2,3):
                continue
            for order in (80,110,150,250,300):
                for v in range(20,40):
                    score = divisor_score(k,Q(cutoff),radius,eps,extra,order,v,3)
                    if score > 0:
                        if best is None or (v,-score) < (best[0],-best[1]):
                            best = v,score,eps,order
                        break
        assert best
        print(k,"M strictly above",M,"Omega cap",best[0]-1,
              "width",best[2],"radial order",best[3],"net",float(best[1]), flush=True)

