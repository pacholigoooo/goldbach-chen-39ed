"""Check an exported incidence certificate without a flow solver or sieve imports."""

import argparse
import json
from fractions import Fraction
from pathlib import Path


def check(path,max_fee):
    d=json.loads(Path(path).read_text(encoding='utf-8'))
    K=d['cap']; T=d['target']; scale=d['units']
    bad=(lambda r,s:r+s>T) if d['mode']=='sum' else (lambda r,s:min(r,s)>T)
    orders=[r for r in range(1,K+1) if any(bad(r,s) for s in range(1,K+1))]
    assert orders==d['orders']
    todo={(v,u) for v in range(K+1) for u in range(v,K+1)}
    cases=numerator=0
    for lv,lu,t in d['directions']:
        todo.remove((lv,lu))
        for ix,r in enumerate(orders):
            for jx,s in enumerate(orders):
                if bad(r,s):
                    for i in range(r-lv+1):
                        for j in range(s-lu+1):
                            assert j>=t[0][ix][i] or i>=t[1][jx][j]
                            cases+=1
        for side,lo,op in ((0,lv,lu),(1,lu,lv)):
            for ix,r in enumerate(orders):
                assert len(t[side][ix])==max(0,r-lo+1)
                for i,h in enumerate(t[side][ix]):
                    assert 0<=h<=K-op+1
                    mass=d['mother_upper'][ix][lo][i]
                    cost=d['other_upper'][op][h]
                    assert mass>=0 and cost>=0
                    numerator+=(1 if lv==lu else 2)*mass*cost
    assert not todo
    upper=Fraction(numerator,scale**2)
    print('finite coverage tests',cases,'integer upper over 10^12',(upper*10**12).__ceil__())
    if max_fee is not None:
        assert upper<max_fee
    return upper


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('path')
    cli.add_argument('--max-fee',type=Fraction)
    cli.add_argument('--score-floors',nargs='+',type=int,
                     help='Recorded signed lower numerators in units of 10^-12')
    cli.add_argument('--min-margin',type=Fraction)
    args=cli.parse_args()
    upper=check(args.path,args.max_fee)
    if args.score_floors is not None:
        net=Fraction(sum(args.score_floors),10**12)-upper
        print('joint signed lower numerator over 10^12',(net*10**12).__floor__())
        if args.min_margin is not None:
            assert net>args.min_margin
    else:
        assert args.min_margin is None
