"""Complete same-point budget, with disjoint front, companion and switched rows."""

import argparse
from fractions import Fraction as Q

from MixedHybridCertificate import hybrid
from OrderedCompanionCertificate import gain
from FactorableSwitch import comparison
from JointHighCompanions import debit, one_corner_debit, sum_debit
from TwoBinCover import two_bin_cover
from Chen39CompanionInverseCertificate import certify_row
from Chen39TripleSwitchLayers import savings


def joint(a,c,L,beta,cap,k,grid=10000,factored=True,gap=None,other_cap=None,other_k=None,
          other_c=None,min_of_both=None,label_top=None,joint_mesh=2000,sum_limit=None,
          one_corner=None,label_split=None,half_level=False,two_bin=False):
    D=Q(24999,50000)
    c2=c if other_c is None else other_c
    mean=(c+c2)/2
    mark,base=hybrid(mean,a,grid,None if c==c2 else (c,c2))
    lo,hi=gap or (None,None)
    target_caps = cap if other_cap is None else (cap,other_cap)
    _,net=certify_row(target_caps,mean,Q(31,5),beta,lo,hi,a=a,level=D,step=Q(1,4000),
                      dhr_depth=Q(19,2),mark_candidate=mark,base_candidate=base,
                      companion_pair=(c,c2),mark_cut=L)
    saved=gain(a,c,L,cap,k,other_c=c2)
    if other_cap is not None:
        saved=(saved+gain(a,c2,L,other_cap,other_k,other_c=c))/2
    term,triple=(Q(0),Q(0)) if half_level else savings(
        a,mean,D,beta,composite=True,event_c=max(c,c2),mark_cut=L,continuous=True,retuned=True)
    extra1,extra2=comparison(a,c,beta,L,bins=512,legacy=True) if factored and c==c2 and not half_level else (Q(0),Q(0))
    ledger=(net,saved,term,triple,extra1,extra2)
    names=('ordinary signed score','both ordered companion savings','terminal layered savings',
           'three-prime layered savings','extra factorable terminal saving','extra factorable triple saving')
    for name,value in zip(names,ledger):
        print(name,(value*10**12).__floor__(),' / 10^12',float(value),flush=True)
    total=sum(ledger)
    if min_of_both is not None or sum_limit is not None or one_corner is not None:
        assert other_cap is None and label_top is not None
        if two_bin:
            assert label_split is not None and one_corner is None
            goal,mode=(sum_limit,'sum') if sum_limit is not None else (min_of_both,'min')
            joint_fee=two_bin_cover(a,c,label_split,label_top,cap,goal,mode,joint_mesh)
        elif one_corner is not None:
            joint_fee,slope,offset=one_corner_debit(a,c,label_top,cap,one_corner,joint_mesh,
                                                   split=label_split)
            print('slope and offset in the pointwise ordering',slope,offset,flush=True)
        elif sum_limit is None:
            joint_fee=debit(a,c,label_top,cap,min_of_both,joint_mesh,split=label_split)
        else:
            joint_fee,slope=sum_debit(a,c,label_top,cap,sum_limit,joint_mesh,split=label_split)
            print('slope in the pointwise ordering of the companions',slope,flush=True)
        print('extra joint companion upper fee',(joint_fee*10**12).__ceil__(),
              '/ 10^12',float(joint_fee),flush=True)
        total-=joint_fee
    print('same-point net lower bound',(total*10**12).__floor__(),'/ 10^12',float(total),flush=True)
    return total


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for label in ('a','c','L','beta'):
        cli.add_argument('--'+label,type=Q,required=True)
    cli.add_argument('--cap',type=int,required=True)
    cli.add_argument('--k',type=int,required=True)
    cli.add_argument('--other-cap',type=int)
    cli.add_argument('--other-k',type=int)
    cli.add_argument('--other-c',type=Q)
    cli.add_argument('--grid',type=int,default=10000)
    cli.add_argument('--no-factorable',action='store_true')
    cli.add_argument('--half-level',action='store_true')
    cli.add_argument('--two-bin-cover',action='store_true')
    cli.add_argument('--gap',type=Q,nargs=2)
    limits=cli.add_mutually_exclusive_group()
    limits.add_argument('--min-of-both',type=int)
    limits.add_argument('--sum-of-both',type=int)
    limits.add_argument('--one-corner',type=int)
    cli.add_argument('--label-top',type=Q)
    cli.add_argument('--label-split',type=Q)
    cli.add_argument('--joint-mesh',type=int,default=2000)
    cli.add_argument('--min-margin',type=Q)
    v=cli.parse_args()
    assert (v.other_cap is None)==(v.other_k is None)
    assert v.other_c is None or v.other_cap is not None
    assert (v.min_of_both is None and v.sum_of_both is None and v.one_corner is None)==(v.label_top is None)
    assert v.label_split is None or v.label_top is not None
    assert not v.two_bin_cover or v.label_split is not None
    net=joint(v.a,v.c,v.L,v.beta,v.cap,v.k,v.grid,not v.no_factorable,v.gap,v.other_cap,v.other_k,
              v.other_c,v.min_of_both,v.label_top,v.joint_mesh,v.sum_of_both,v.one_corner,v.label_split,
              v.half_level,v.two_bin_cover)
    if v.min_margin is not None:
        assert net>v.min_margin
