"""Certified budgets for two companions with different factor caps."""

from fractions import Fraction as Q
import argparse

from Chen39BuchstabForwardCertificate import marking_candidate, select_fine_mesh
from Chen39CompanionInverseCertificate import certify_row
from Chen39TripleSwitchLayers import savings


def check(c1, c2, enhanced):
    a, beta, level = Q(21, 200), Q(491, 1000), Q(24999, 50000)
    c = (c1+c2)/2
    cutoff = Q(291, 1000) if enhanced else None
    select_fine_mesh()
    marker, baseline = marking_candidate(c, level, a, hybrid=True, variable=True,
                                        companion_pair=(c1,c2))
    terminal, triple = savings(a,c,level,beta,composite=True,event_c=max(c1,c2),
                               mark_cut=cutoff,continuous=enhanced,retuned=enhanced)
    print("layered terminal and triple savings:", float(terminal), float(triple), flush=True)
    for companion_cap in [(12,16), (12,15)]:
        _, margin = certify_row(companion_cap, c, Q(31, 5), beta, None, None,
                                level=level, a=a, step=Q(1, 4000), mark_candidate=marker,
                                base_candidate=baseline, companion_pair=(c1,c2), mark_cut=cutoff)
        joint = margin+terminal+triple
        print("joint lower bound:", companion_cap, float(joint), flush=True)
        if companion_cap == (12,16):
            assert joint > 0


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--c-left", type=Q, default=Q(33,10000))
    cli.add_argument("--c-right", type=Q, default=Q(1,1000))
    cli.add_argument("--enhanced", action="store_true")
    args = cli.parse_args()
    check(args.c_left,args.c_right,args.enhanced)
