"""Exact rational switched-fee certificates in the original normalizations."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from Chen39CofactorP2MomentCertificate import EULER_HI as g, log_interval

a, c, h = Q(104,1000), Q(1,1000), Q(7,100)
R = Q(2499,10000)
Rh = R-h/2
def log_upper(value):
    powers = 0
    while value >= 2:
        value /= 2
        powers += 1
    return powers*log_interval(Q(2))[1] + log_interval(value)[1]

v_prime = 6*g**3*a*c**2/R**3
v_marked = 6*g**3*a*c**2*log_upper(h/c)/Rh**3
v_rough = 2*g**2*a*c**2/(h*(R-h)**2)
sum_fee = v_prime + v_marked + v_rough
assert sum_fee < Q(2027,10**6)
print("original t center three cases", *(float(v) for v in (v_prime,v_marked,v_rough,sum_fee)))
for lo, hi, upper in ((Q(29,100),Q(31,100),Q(195,10**6)),
                     (Q(105,1000),Q(491,1000),Q(431,10**5))):
    cost = Q(204,10**5)*log_upper(hi*(1-lo)/(lo*(1-hi)))
    assert cost < upper
    print("sorted band",float(lo),float(hi),"cost",float(cost))

single = 2*g*g*c*c/(R-a)**2
marked = 2*g*g*c*c/(Rh-a)**2
large = g*c*c/(h*(R-a-h))
assert single < Q(299,10**6) and marked < Q(517,10**6) and large < Q(336,10**6)
double = marked*2*h*h + large/4
assert 2*single < Q(600,10**6)
assert double < Q(90,10**6)
print("single+reverse and double", float(2*single), float(double))
cheb = [1,3]
for d in range(2,17):
    cheb.append(6*cheb[-1]-cheb[-2])
for d in (3,4,5,6,8,10,12,16):
    diagonal = sum(Q(1,cheb[i]*cheb[j-i])
                   for j in (d-1,d) for i in range(j+1))
    fee = (Q(600,10**6)/cheb[d]**2 + Q(90,10**6)*diagonal**2)/3
    print("total degree",2*d+4,"false fee",float(fee))
