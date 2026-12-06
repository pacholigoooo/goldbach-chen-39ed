"""Recompute exact bounds for a specified-v double-composite mother."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
import Chen39PrimeQTwoCompanionsCertificate as cert

cert.LEVEL = Q(4973, 10000)
a, c = Q(104, 1000), Q(1, 1000)
mark_lo, mark_hi = Q(11, 10000), Q(12, 10000)
low_level = Q(5, 100000)
assert cert.LEVEL + 2 * mark_hi + low_level < Q(4999, 10000)
base, forward, switched, _ = cert.main_budgets(a, c, Q(32, 5))
net = base - forward - switched
assert net > Q(275, 10000)
second_level = Q(490, 1000)
assert second_level + 4 * mark_hi + low_level < Q(4999, 10000)
full_mass_fraction = 1 - 2 * (a + 2*c) / second_level
assert 1 / full_mass_fraction < Q(18, 10)
# log(1+x) > x-x^2/2 for 0<x<1
log_lower = Q(1, 11) - Q(1, 242)
first_constant = Q(27, 1000)
count_constant = first_constant**2 * (
    log_lower / (1 + log_lower)
)**2 / 2
assert count_constant > Q(2, 1000000)
for label, value in (("baseline", base), ("forward", forward),
                     ("switched", switched), ("net", net),
                     ("second-moment model upper", 1/full_mass_fraction),
                     ("double-composite count lower", count_constant)):
    print(label, float(value))

# Reuse the original level when the two factors are obtained by
# subtracting a no-factor upper bound rather than inserted CRT labels.
from Chen39CofactorP2MomentCertificate import EULER_LO, EULER_HI

cert.LEVEL = Q(4998, 10000)
base, forward, switched, _ = cert.main_budgets(a, c, Q(32, 5))
full_net = base-forward-switched
radius = cert.LEVEL / 2
for beta, top, threshold in ((c, radius, Q(106,10000)),
                             (Q(12,10000), Q(18,100), Q(27,10000)),
                             (c, Q(124,1000), Q(30,100000))):
    denominator = radius-a-c - (radius-top)**2/(2*a*EULER_LO)
    one_no_factor_upper = EULER_HI*beta/denominator
    two_factors_lower = full_net-2*one_no_factor_upper
    assert two_factors_lower > threshold
    print("both have factors in", float(beta), float(top),
          "lower", float(two_factors_lower))
two_primes_upper = 2*EULER_HI**2*c**2/(radius-a)**2
assert two_primes_upper < Q(299,1000000)
print("two true prime companions upper", float(two_primes_upper))
large_tail = 2*EULER_HI*a/(cert.LEVEL-4*c)*cert.log_interval(Q(501,499))[1]
back_on_t_band = full_net - 2*EULER_HI*c/(radius-a-c) - Q(2710,10**6) - Q(3993,10**6) - large_tail
assert large_tail < Q(3001,10**6)
assert back_on_t_band > Q(90,100000)
print("t-designated P19 double-composite sorted-band lower", float(back_on_t_band))
