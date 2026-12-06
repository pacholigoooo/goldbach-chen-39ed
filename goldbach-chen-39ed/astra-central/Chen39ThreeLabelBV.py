"""Geometry and main mass of a physical three-shift prime column beyond level 1/2."""

from fractions import Fraction as Q

from Chen39CentralTypeIICertificate import log_interval


def main():
    delta = Q(4, 10000)
    vlo, vhi = Q(34, 1000), Q(40, 1000)
    ulo, uhi = Q(71, 1000), Q(73, 1000)
    total_lo, total_hi = Q(50008, 100000), Q(50022, 100000)
    low = Q(5, 100000)
    mesh = Q(1, 100000)
    # An x/y/z cell intersecting the target slab may overshoot it by 3 meshes.
    # The two parameters of Maynard's theorem are padded to apply at every Y in I.
    pad = mesh
    q2min, q2max = vlo, vhi+2*mesh
    q3min, q3max = ulo, uhi+2*mesh
    assert 40*delta < q2min and q2max < Q(1, 20)-7*delta
    assert Q(1, 10)+12*delta-q2min < q3min
    assert q3max < Q(1, 10)-4*delta-Q(3, 5)*q2max
    assert total_hi+3*mesh+low+2*pad < Q(1, 2)+delta
    assert total_lo > Q(1, 2)
    tmin, tmax = total_lo-vhi-uhi, total_hi-vlo-ulo
    assert tmin > Q(387, 1000) and tmax < Q(396, 1000)
    lower = log_interval(vhi/vlo)[0] * log_interval(uhi/ulo)[0] * (total_hi-total_lo)/tmax
    assert lower > Q(1599, 10**9)
    multiplicity = (1//tmin)*(1//vlo)*(1//ulo)
    assert multiplicity == 812
    print("min/max tag-sum, t tag endpoints, minimum normalized labelled coefficient:",
          total_lo, total_hi, tmin, tmax, float(lower))
    print("uniform multiplicity of a physical q:", multiplicity)


if __name__ == "__main__":
    main()
