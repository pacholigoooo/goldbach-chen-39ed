"""Genuine weak minimum; adjacent strong ranks and an independent-cut obstruction."""
from fractions import Fraction as Q
from math import ceil, floor, isqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import CheckUniqueMinimumCompositeCells as old
from CheckFranzeMixed import mixed_lower
from CheckIndependentResidualCost import angle
from CheckReciprocalResidualMarks import angular


def main(high_arg=".02821"):
    low,high,h,d = map(Q,(".02820",high_arg,".076",".4998"))
    source = mixed_lower(d-high,[h,h,high],Q(".016"),80000,10000)
    radius = (d-high)/2
    strong_price = Q("1.002")*h/(radius*old.selberg_cdf_lower((radius,h,high),radius))
    theta=1-high-Q(".0001")
    rw=d*theta/2
    weak_price=Q("1.002")*high/(theta*rw*old.selberg_cdf_lower((rw,h,h),rw))
    weak=weak_price*old.rank_tail(high/(1-low),7)
    both5=source-weak-2*strong_price*old.rank_tail(h,6)
    assigned=source-weak-strong_price*(old.rank_tail(h,5)+old.rank_tail(h,7))
    z=Q(".21"); dx=(z-h)/400
    tag=Q(0)
    for j in range(400):
        x=h+j*dx
        denominator=(d-high-x-dx)/2-h-high
        assert denominator>0
        tag+=dx*(z/x-1)*Q("1.783")*Q("1.002")*h/denominator
    pair=angular(h,z,5,1,2000)*tag
    relaxed=both5-pair
    print("normalized units 1e-9: base down, weak tail up, both P5 down,",
          "pair up, unordered 4/5 down, assigned 4/6 down")
    print(floor(source*10**9),ceil(weak*10**9),floor(both5*10**9),
          ceil(pair*10**9),floor(relaxed*10**9),floor(assigned*10**9))
    if high_arg == ".02821": assert relaxed>Q(".07218") and assigned>Q(".00664")
    # Uniform x>=.060, ideal half level; both residual scales in original X units.
    x=Q(".060"); r=(Q(1,2)-x)/2
    u=r-h-x
    sq=u**2+(h**2+x**2)/2
    sqrt_hi=Q(isqrt(ceil(sq*10**24))+1,10**12)
    expected_hi=(u+sqrt_hi)/2
    truncated=sum(angle(k,False,h)*((Q(".9999")-k*h)/(1-k*h))**(k-1)
                  for k in (5,6,7))
    min_debit=2*Q("1.781")*h*truncated/expected_hi
    print("two independent strong tail prices alone, lower 1e-9:",floor(min_debit*10**9))
    assert min_debit>1


if __name__=="__main__":
    main(*sys.argv[1:])

