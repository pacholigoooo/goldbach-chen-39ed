"""Exact finite checks accompanying EqualLeftSignRightBanks.md."""

from fractions import Fraction
from itertools import permutations
from math import gcd


def legendre(value, prime):
    residue = pow(value % prime, (prime - 1) // 2, prime)
    return -1 if residue == prime - 1 else residue


def totient(modulus):
    return sum(gcd(i, modulus) == 1 for i in range(modulus))


def check_ledger():
    plain, prefix, intersection = 8640275888, 1249175349, 8153791349
    scale = 10**12
    first = Fraction(plain + prefix - intersection, 2 * scale)
    second = Fraction(-3628920246 + 4294378165, 2 * scale)
    assert first == Fraction(".000867829944")
    assert second == Fraction(".0003327289595")
    assert plain + prefix - 13990494821 == -4101043584
    modulus = sum(map(Fraction, (".49998", ".000005", ".000004")))
    assert modulus == Fraction(".499989") < Fraction(".49999") < Fraction(1, 2)
    epsilon, rough, theta, nu = map(Fraction, (".00001", ".004", ".0000001", ".000000001"))
    assert theta < min(epsilon, rough) / 20 and nu < theta / 20
    return first, second


def check_wheels(primes):
    arms = [
        (8, 2, (4, 16, 28), {2, 4}, 1397, 3797),
        (2, 8, (10, 22), {1, 3}, 2453, 653),
    ]
    assert totient(4200) == 5 * totient(840)
    wheel_choices = target_classes = 0
    for forced, other, targets, alternate, usual, special in arms:
        forms = {"q": (1, 0), "t": (1, 6), "U": (5, forced), "V": (1, other)}
        for target in range(210):
            if target % 30 not in targets:
                continue
            b = special if target % 7 in alternate else usual
            assert gcd((target - b) * (target - b + 2), 210) == 1
            target_classes += 1
        for b in (usual, special):
            coordinate = {name: (b + h) // k for name, (k, h) in forms.items()}
            for name, (k, h) in forms.items():
                assert (b + h) % k == 0 and gcd(coordinate[name], 4200 // k) == 1
            assert (b + forced) % 5 == 0 and (b + forced) % 25 != 0
            right = b if forced == 8 else b + 6
            assert right + 2 == coordinate["V"] and gcd(right * (right + 2), 210) == 1
            for mother, semiprime in permutations(forms, 2):
                residual = forms.keys() - {mother, semiprime}
                assert len(residual) == 2
                k, h = forms[mother]
                for prime in primes:
                    inv = pow(k, -1, prime)
                    roots = {name: ((h - shift) * inv) % prime for name, (_, shift) in forms.items()}
                    assert roots[mother] == 0 and len(set(roots.values())) == 4
                    for target in range(prime):
                        left = ((target + h) * inv) % prime
                        shifted = ((target + h + 2) * inv) % prime
                        assert left != shifted
                        assert (target + h - k * left) % prime == 0
                        assert (target + h + 2 - k * shifted) % prime == 0
                wheel_choices += 1
    assert wheel_choices == 48 and target_classes == 35
    return wheel_choices, target_classes


def positive_definite_integer(matrix):
    """Check Sylvester's criterion using exact signed leading determinants."""
    previous = 1
    for k, row in enumerate(matrix):
        pivot = row[k]
        assert pivot > 0
        for i in range(k + 1, len(matrix)):
            for j in range(i, len(matrix)):
                numerator = pivot * matrix[i][j] - matrix[i][k] * row[j]
                value, remainder = divmod(numerator, previous)
                assert remainder == 0
                matrix[i][j] = matrix[j][i] = value
        previous = pivot


def check_characters(prime):
    order = prime - 1
    generator = next(g for g in range(2, prime) if len({pow(g, j, prime) for j in range(order)}) == order)
    units = [pow(generator, j, prime) for j in range(order)]
    for intercept in range(prime):
        values = [legendre((intercept - x) * (intercept + 2 - x), prime) for x in units]
        assert sum(values) == -1 - legendre(intercept * (intercept + 2), prime)
        autocorrelation = [
            sum(values[i] * values[(i + shift) % order] for i in range(order))
            for shift in range(order)
        ]
        # Convolution by this circulant has eigenvalues |sum_x K(x) psi(x)|^2.
        # Multiplication by slope 5 permutes the inputs by a cyclic shift.
        gram_gap = [
            [(4 * prime if i == j else 0) - autocorrelation[(i - j) % order] for j in range(order)]
            for i in range(order)
        ]
        positive_definite_integer(gram_gap)
    return prime * order


if __name__ == "__main__":
    primes = (11, 13, 17, 19, 23, 29)
    first, second = check_ledger()
    choices, targets = check_wheels(primes)
    character_tests = sum(map(check_characters, primes))
    print("Signed lower coefficients: %s, %s" % (first, second))
    print("Four wheels x twelve ordered roles: %d. Target residues mod 210: %d." % (choices, targets))
    print("Exact character/intercept pairs below the Weil bound: %d." % character_tests)
