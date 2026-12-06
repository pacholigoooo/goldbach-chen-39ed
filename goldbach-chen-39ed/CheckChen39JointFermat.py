"""Test the common Fermat exponent on the entire labelled arithmetic progression."""

from argparse import ArgumentParser
from math import gcd, isqrt, prod

from CheckChen39RightStockWheel import primes_through


def prime_flags(start, step, length, primes):
    last = start + step*(length-1)
    assert start > isqrt(last)
    flags = bytearray(b"\x01") * length
    for p in primes:
        if p*p > last:
            break
        if step % p == 0:
            if start % p == 0:
                return bytearray(length)
            continue
        first = -start*pow(step, -1, p) % p
        if first < length:
            flags[first::p] = bytes(len(range(first, length, p)))
    return flags


def exceptional_cofactors(gamma, tag):
    forms = ((1, 0), (1, -6), (5, -(10-gamma)), (tag, -gamma))
    roots = [a+b for a, b in forms]
    assert len(set(roots)) == 4
    return [[(c-b)//a for c in roots if (c-b) % a == 0 and (c-b)//a > 1]
            for a, b in forms]


def check(x, right_class, gamma, tag):
    wheel = 1050
    assert tag % 30 in (17, 23) and tag > 11
    lo, hi = 5*x//6, 7*x//8
    step = wheel*tag
    residue = right_class + wheel*((-gamma-right_class)*pow(wheel, -1, tag) % tag)
    first = lo+1+(residue-lo-1) % step
    length = (hi-first)//step+1
    forms = ((1, 0), (1, -6), (5, -(10-gamma)), (tag, -gamma))
    starts = [(first-b)//a for a, b in forms]
    steps = [step//a for a, _ in forms]
    for (a, b), start in zip(forms, starts):
        assert a*start+b == first
    for start, diff, roots in zip(starts, steps, exceptional_cofactors(gamma, tag)):
        for root in roots:
            common = gcd(diff, root)
            assert start % common != 0
    primes = primes_through(isqrt(hi+8))
    flags = [prime_flags(start, diff, length, primes) for start, diff in zip(starts, steps)]
    truth = passes = 0
    first_false = None
    for j in range(length):
        values = [start+diff*j for start, diff in zip(starts, steps)]
        n = prod(values)
        e = prod(t-1 for t in values)
        passed = pow(2, e, n) == 1
        all_prime = all(f[j] for f in flags)
        assert not all_prime or passed
        truth += all_prime
        passes += passed
        if passed and not all_prime and first_false is None:
            first_false = values
    return length, truth, passes, first_false


def smooth_profile(x, right_class, gamma, tag, cutoffs=(1, 2, 3, 5, 7, 11, 17)):
    """Counts for a smooth multiplier chosen before any candidates are examined."""
    wheel = 1050
    step = wheel*tag
    residue = right_class + wheel*((-gamma-right_class)*pow(wheel, -1, tag) % tag)
    lo, hi = 5*x//6, 7*x//8
    first = lo+1+(residue-lo-1) % step
    prime_powers = {}
    for ell in primes_through(max(cutoffs)):
        power = ell
        while power*ell <= x**4:
            power *= ell
        prime_powers[ell] = power
    counts = dict.fromkeys(cutoffs, 0)
    for q in range(first, hi+1, step):
        values = (q, q+6, (q+10-gamma)//5, (q+gamma)//tag)
        modulus = prod(values)
        rem = pow(2, prod(t-1 for t in values), modulus)
        for cutoff in range(1, max(cutoffs)+1):
            if rem != 1 and cutoff in prime_powers:
                rem = pow(rem, prime_powers[cutoff], modulus)
            if cutoff in counts:
                counts[cutoff] += rem == 1
    assert list(counts.values()) == sorted(counts.values())
    return counts


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true", help="also check 10^12")
    parser.add_argument("--smooth", action="store_true", help="measure relaxed tests at 10^10 and 10^11")
    arguments = parser.parse_args()
    max_power = 12 if arguments.extended else 11
    for p in primes_through(20000):
        if p % 30 in (17, 23):
            for shift in (2, 8):
                assert all(gcd(k, 21) > 1 for roots in exceptional_cofactors(shift, p) for k in roots)
    resonant = [84180129197, 84180129203, 16836025841, 2275138627]
    assert resonant[0] % 1050 == 647 and resonant[0]+2 == 37*resonant[3]
    assert resonant[0]+8 == 5*resonant[2] and resonant[1] == 41*2053173883
    assert pow(2, prod(t-1 for t in resonant), prod(resonant)) == 1
    primes = primes_through(isqrt(max(resonant)))
    assert all(all(t % p for p in primes if p*p <= t)
               for t in [resonant[0], resonant[2], resonant[3], 41, 2053173883])
    for power in range(8, max_power+1):
        for row, gamma in ((647, 2), (563, 8)):
            result = check(10**power, row, gamma, 47)
            if power == 12:
                assert result[:3] == ((844309, 580, 581) if gamma == 2 else (844309, 572, 572))
                if gamma == 2:
                    values = [841363243997, 841363244003, 168272648801, 17901345617]
                    assert result[3] == values
                    assert values[-1] == 44101 * 405917
                    target = 1500000000466
                    left = target-values[0]
                    assert target % 1050 == 16 and 3*10**12//2 < target <= 2*10**12
                    assert left+2 == 977*674142023
                    primes = primes_through(isqrt(max(values)))
                    assert all(all(t % p for p in primes if p*p <= t)
                               for t in values[:3] + [44101, 405917, left, 977, 674142023])
                    exponent = prod(t-1 for t in values)
                    assert pow(2, exponent, prod(values)) == 1
                    assert pow(3, exponent, prod(values)) != 1
                    assert pow(2, values[-1]-1, values[-1]) != 1
            print(10**power, row, 47, result, flush=True)
            if arguments.smooth and power in (10, 11):
                profile = smooth_profile(10**power, row, gamma, 47)
                assert profile[1] == result[2]
                print("smooth bound and raw passes", power, row, profile, flush=True)
