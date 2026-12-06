"""Certify the complete false weight after the two split-prime exclusions."""

from fractions import Fraction as Q
from functools import cache
from math import factorial
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "weight-part"))
from Chen39CompanionInverseCertificate import ratio_log_upper
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI, log_interval


SCALE = 10**12
D, A, C, CPLUS = map(Q, (".49998", ".092", ".0033", ".0035"))
BASE = 28_348_602_963
OMEGA_BOUND = Q(".568")


def buchstab_integral(end):
    assert end >= 2 and ratio_log_upper(1/OMEGA_BOUND) < OMEGA_BOUND
    # On [2,3], omega(u)=(1+log(u-1))/u <= .568. Integrate its delay
    # equation thereafter. The first interval [1,2] is exact.
    return log_interval(Q(2))[1]+OMEGA_BOUND*(end-2)


@cache
def half_color_table(mesh, end):
    """Upper cumulative simplex with each prime assigned mass one half."""
    table = [SCALE]*(mesh+1)
    for k in range(mesh, (mesh*end).__ceil__()):
        # F'_z(t)=z F_z(t-1)/t. Both bounds use the already known earlier cell.
        inc = -(-table[k+1-mesh]//(2*k))
        table.append(table[-1]+inc)
    return table


def raw_angle(c, eta, mesh=1200):
    ztable = half_color_table(mesh, 1/eta)
    # Change integration coordinate to log r/log X; the omitted inert
    # factor has density dx/x, with two possible residues already conditioned.
    value = 0
    for j in range((c*mesh).__floor__(), ((1-eta)*mesh).__ceil__()):
        lo, hi = max(c,Q(j,mesh)), min(1-eta,Q(j+1,mesh))
        if lo < hi:
            idx = max(0, (mesh*((1-lo)/eta-1)).__ceil__())
            term = Q(ztable[idx],2*(1-hi))*ratio_log_upper(hi/lo)
            value += term.__ceil__()
    return Q(value,SCALE)


def prices(c=C, split=CPLUS, eta=Q(".2"), g=Q(".06")):
    residue = D/2-A
    assert 0 < c <= split <= g <= eta and residue > 3*g/2
    hmax = ((1-c)/eta).__floor__()
    M = 2**hmax
    E = TIGHT_EULER_HI*c*split
    first = E/(g*(residue-g))
    best = residue/2
    second = E/(best*(residue-best))
    # Half-density of the inert mark times M*x cancels dx/x.
    log_ratio = (residue-g-c/2)/(residue-3*g/2)
    marked = M*E/g*log_interval(log_ratio)[1]
    mass = buchstab_integral((1-c)/eta)
    fees = [(SCALE*mass*t).__ceil__() for t in (first,marked,second)]
    return hmax, fees


def raw_excision(c, eta, cap, g=Q(".06"), use_grid=False, chen_cover=False):
    """Charge actual points where both kernels survive but a centre is false."""
    residue = D/2-A
    assert 0 < c < g <= eta < Q(1,2) and residue > 3*g/2
    # F_z'(u) <= z*omega(u) at z=1/2, since z^h <= z for h>=1.
    # For x >= 1-2*eta the remaining split rank must be one.
    assert c < 1-2*eta
    angle = min(raw_angle(c,eta),
                OMEGA_BOUND/(2*eta)*ratio_log_upper((1-2*eta)/c)
                + ratio_log_upper(2*(1-eta)/(1-2*eta))/2)
    E = TIGHT_EULER_HI*c*c
    weak = E/(g*(residue-g))
    prime = 4*E/residue**2
    integral = (ratio_log_upper(g/c)
                + log_interval((residue-g-c/2)/(residue-3*g/2))[1])
    tagged = weak*integral/2
    false = (SCALE*angle*(weak+prime+tagged)).__ceil__()
    if chen_cover:
        def strong(cut, x):
            return 2*TIGHT_EULER_HI**2*A*c*c/(cut*((D-x)/2-cut)**2)
        strong_tag = 0
        for j in range(256):
            lo, hi = (c+(g-c)*k/256 for k in (j,j+1))
            strong_tag += (SCALE*strong(g,hi)*ratio_log_upper(hi/lo)/2).__ceil__()
        both = weak+prime+tagged+strong(g,0)+strong(residue/2,0)+Q(strong_tag,SCALE)
        false = (SCALE*angle*both/2).__ceil__()
    ell = ratio_log_upper(1/c)
    assert cap+1 > ell
    if use_grid:
        from Chen39CompanionInverseCertificate import companion_tail
        tail = companion_tail(c, cap+1, step=Q(1,1000), last=36)
    else:
        tail = ell**cap/factorial(cap)/(1-ell/(cap+1))
    high = (SCALE*2*TIGHT_EULER_HI*c*tail/(residue-c)).__ceil__()
    if chen_cover:
        from Chen39CompanionInverseCertificate import tail_multiplier
        high = (SCALE*tail_multiplier(A,c,c,D)*tail).__ceil__()
    return false, high, BASE-false-high


def check_raw_envelope():
    # A separate upper bound on the entire gate. This intentionally uses
    # the true b mother and keeps the same v and two companion roots.
    sys.path.insert(0, str(HERE.parent/"evening-1202"))
    from MixedBuchstabCertificate import UNIT, certify
    grid = 10000
    etas = tuple(map(Q, (".2", ".25", ".30", "1/3", ".36", ".40", ".45", ".49")))
    best = {eta: 10**15 for eta in etas}
    for g in map(Q, (".04", ".045", ".05", ".055", ".06", ".07", ".08")):
        upper, _ = certify(g, grid, D, A, other_c=g)
        U = [Q(int(upper[((D-k*g)*grid).__floor__()]), UNIT) for k in range(3)]
        for eta in etas:
            m = 2**(((1-C)/eta).__floor__())
            pivot = min(g, Q(1,m))
            harmonic = m*(pivot-C)/2
            if g>pivot:
                harmonic += log_interval(g/pivot)[1]/2
            whole = C*CPLUS/g**2*(U[0]+2*harmonic*U[1]+harmonic**2*U[2])
            best[eta] = min(best[eta], (SCALE*whole).__ceil__())
    for eta in etas:
        hmax, fees = prices(eta=eta)
        print("split exponent", eta, "max h", hmax, "defect upper", sum(fees),
              "whole gate upper", best[eta], flush=True)


if __name__ == "__main__":
    hmax, fees = prices()
    print("units=1e-12: max split rank, three disjoint charges, total, resource difference")
    print(hmax, *fees, sum(fees), BASE-sum(fees))
    assert hmax == 4 and sum(fees) < BASE
    for cut, cap in ((Q(".001"),18),(Q(".001"),17),(Q(".0008"),17)):
        print("real excision + raw cap", cut, cap,
              *raw_excision(cut, Q(".2"), cap, use_grid=True), flush=True)
    cut = Q(".0013")
    false, high, _ = raw_excision(cut, Q(".2"), 14, use_grid=True)
    net = 47_712_953_515-false-high
    print("real joint excision and both P14",false,high,net, flush=True)
    assert net == 20_313_425_102
    cut = Q(".0018")
    false, high, _ = raw_excision(cut,Q(".2"),13,use_grid=True,chen_cover=True)
    net = 43_867_792_321-false-high
    print("joint Chen cover and both P13",false,high,net,flush=True)
    assert (false,high,net) == (21_611_750_617,21_435_118_410,820_923_294)
    if "--whole-upper" in sys.argv:
        check_raw_envelope()
