"""Outward arithmetic for one common-cap row in the original physical window."""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "weight-part"))
from Chen39BuchstabForwardCertificate import marking_candidate, select_fine_mesh
from Chen39CompanionInverseCertificate import certify_row
from Chen39TripleSwitchLayers import savings


def print_lower(label, value):
    denominator = 10**13
    numerator = (value*denominator).__floor__()
    print(label, Q(numerator,denominator), float(value), flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--a",type=Q,required=True)
    cli.add_argument("--c",type=Q,required=True)
    cli.add_argument("--L",type=Q,required=True)
    cli.add_argument("--beta",type=Q,required=True)
    cli.add_argument("--cap",type=int,default=12)
    cli.add_argument("--coarse",action="store_true")
    cli.add_argument("--no-type-ii",action="store_true")
    cli.add_argument("--min-margin",type=Q)
    args=cli.parse_args()
    a,c,L,beta=args.a,args.c,args.L,args.beta
    D=Q(24999,50000)
    if not args.coarse:
        select_fine_mesh()
    print("a c L beta cap",a,c,L,beta,args.cap,flush=True)
    mark,base=marking_candidate(c,D,a,hybrid=True,variable=True)
    print_lower("Buchstab lower base",base)
    _,net=certify_row(args.cap,c,Q(31,5),beta,None,None,level=D,a=a,step=Q(1,4000),
                      dhr_depth=Q(19,2),mark_candidate=mark,base_candidate=base,
                      companion_pair=(c,c),mark_cut=L)
    print_lower("half-level remainder",net)
    if not args.no_type_ii:
        terminal,triple=savings(a,c,D,beta,composite=True,mark_cut=L,continuous=True,retuned=True)
        print_lower("Type II terminal saving",terminal)
        print_lower("Type II triple saving",triple)
        net+=terminal+triple
    print_lower("net lower bound",net)
    if args.min_margin is not None:
        assert net>args.min_margin


if __name__=="__main__":
    main()
