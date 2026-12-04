"""A multiplicative Fourier formula for the divisor-prefix counts in
Joseph Shunia's factoring preprint, https://hexagonmath.org/2610.00711v1.

Let N >= 3 be odd, b its bit length, Q = 2^(2b), and G the odd units mod Q.
Let I contain odd 1 < x <= sqrt(N) matching a given prefix of its b-bit
binary representation. Let J contain all odd 1 <= y <= N. Since xy < Q,
xy = N mod Q is equivalent to integer equality. By character orthogonality,
the number C of divisors in I is the average over the |G| characters of

    Z(chi) = conj(chi(N)) * (sum_{x in I} chi(x)) * (sum_{y in J} chi(y)).

This separates the two intervals. Each character contributes a rank-one
matrix to the full kernel K(x,y) = [xy = N mod Q] indexed by G x G. This
kernel is a permutation matrix because y = N/x is unique, so its complex
rank is exactly |G| = Q/2. The same argument for units modulo 2^k gives
rank 2^(k-1) for every k >= 1. This lower bound concerns exact sums of
separable terms on the full factor-versus-cofactor matrix. A fixed scalar
prefix count, restricted ranges, and contractions along other partitions
need separate analyses.

Let r(t) count pairs from I x J with product t in G. Writing Z as the sum
of r(t) chi(t/N) and applying orthogonality twice gives

    E Z = C,   E |Z|^2 = sum_t r(t)^2,   E Z^2 = sum_t r(t) r(N^2/t).

The last sum is real and nonnegative. Thus Var(Re Z) equals half the sum
of the two second moments minus C^2, at least |I||J|/2 - C^2. At the root
of the prefix tree of an odd semiprime C=1, |I| is of order sqrt(N) and
|J| of order N. Achieving any fixed RMS error with the average of independent
uniform Re Z samples therefore takes Omega(N^(3/2)) samples, even granting
the individual character sums for free. Taking the trivial character's
contribution exactly only removes (|I||J|)^2 / |G| = O(N) from the raw
second moment, and the remaining mean stays bounded. This error bound
concerns this specific estimator. One may also restrict both variables to
balanced intervals. For example, let I be the odd integers between
sqrt(N)/2 and sqrt(N), and let J be the odd integers between sqrt(N) and
2 sqrt(N). Every divisor pair with x in I has its cofactor in J. For an
odd product of two distinct primes the count is at most one, and each
interval still contains Theta(sqrt(N)) odds. The same variance inequality
then requires Omega(N) independent samples for constant RMS error.

The small checks below use exact integer coefficients. They expand characters
only on the displayed examples and do not build a |G| by |G| character table.
"""

from collections import Counter
from fractions import Fraction
from math import isqrt


def phases(modulus):
    """Index each unit uniquely as (-1)^sign * 5^exponent modulo 2^k, k>=3."""
    coordinates = {}
    value = 1
    for exponent in range(modulus // 4):
        coordinates[value] = (0, exponent)
        coordinates[-value % modulus] = (1, exponent)
        value = 5 * value % modulus
    assert len(coordinates) == modulus // 2
    return coordinates


def fourier_moments(n, modulus, factors, cofactors):
    """Return E Z, E |Z|^2, E Z^2 by averaging integer cyclotomic expressions."""
    order = modulus // 4
    coordinates = phases(modulus)
    totals = [Counter() for _ in range(3)]
    for sign in range(2):
        for frequency in range(order):
            def phase(value):
                negative, exponent = coordinates[value]
                return (frequency * exponent + sign * negative * (order // 2)) % order

            left = Counter(phase(x) for x in factors)
            right = Counter(phase(y) for y in cofactors)
            shift = phase(n)
            z = Counter()
            for u, count_x in left.items():
                for v, count_y in right.items():
                    z[(u + v - shift) % order] += count_x * count_y
            totals[0].update(z)
            for u, count_u in z.items():
                for v, count_v in z.items():
                    weight = count_u * count_v
                    totals[1][(u - v) % order] += weight
                    totals[2][(u + v) % order] += weight

    def integer_average(histogram):
        # A primitive 2-power root satisfies Phi_order(T) = T^(order/2) + 1.
        half = order // 2
        coefficients = [histogram[i] - histogram[i + half] for i in range(half)]
        assert all(v == 0 for v in coefficients[1:])
        result, remainder = divmod(coefficients[0], modulus // 2)
        assert remainder == 0
        return result

    return tuple(integer_average(histogram) for histogram in totals)


def check(n, prefix):
    bits = n.bit_length()
    modulus = 1 << (2 * bits)
    factors = [x for x in range(3, isqrt(n) + 1, 2)
               if format(x, f"0{bits}b").startswith(prefix)]
    cofactors = range(1, n + 1, 2)
    products = Counter(x * y % modulus for x in factors for y in cofactors)
    count = sum(n % x == 0 for x in factors)
    assert count == products[n]
    square = sum(v * v for v in products.values())
    reflected = sum(v * products[n * n * pow(t, -1, modulus) % modulus]
                    for t, v in products.items())
    assert fourier_moments(n, modulus, factors, cofactors) == (count, square, reflected)
    variance = Fraction(square + reflected, 2) - count**2
    assert variance >= Fraction(len(factors) * len(cofactors), 2) - count**2
    print(f"N={n:2}  prefix={prefix or '*':4}  count={count}  Var(Re Z)={variance}")


if __name__ == "__main__":
    for example in [(15, ""), (35, ""), (35, "0000"), (35, "0001")]:
        check(*example)
