"""An intermediate remainder test at width eight.

Let p and q be primes with p = 1 mod 8, q > p, and q = -1 mod (p-1).
Then p >= 17 and q >= 2p-3. This test needs only n=p*q and a unit offset.
The gcd of the fourth leading Hankel minor with n returns p with probability
at least 1-(p-9)/(q-1) > 1/2 for a uniformly random unit offset.

Write B for (X+c)^n-X^n-c^n folded modulo X^8-1, with coefficients b_i.
All eighth roots lie in F_p, and y^(n+2)=y for every y in F_p. On those
eight distinct roots, X(X+c)^2 B = X(X+c) - X(X+c)^2 c^n - (X+c)^2,
a polynomial of degree at most three. Thus the cyclic coefficients at
degrees 7,6,5,4 vanish, giving the nonzero kernel vector (0,c²,2c,1)
of the four by four Hankel matrix (b_{7-i-j}). The minor vanishes for
every offset modulo p, including offsets where X+c is not invertible.

In F_q, for any scalar c, Frobenius gives the alternative representative
(c+X^(-1))^p-c^p-X^(-p), since q=-1 mod 8. For r=1+i+j in [1,7],
the matrix entry sums binom(p,l)*c^(p-l) over 0<l<p with l=r mod 8.
The leading coefficient is binom(p,r). The largest and smallest possible
exponents are p-r and 9-r. Every term of the determinant therefore has
exponent 20 mod 8 between 20 and 4p-16. The determinant is c^20 P(c^8)
with deg(P)=(p-9)/2. The leading determinant is the product of (p+i-j)
over 0<=i,j<4 divided by the product of (7-i-j); check_binomials proves
this polynomial identity by exact interpolation. It survives modulo q.
As gcd(8,q-1)=2, the eighth powers are a group of size (q-1)/2. The root
bound for P gives the success probability. N never has to be expanded.

For the fixed offset c=2, call the integer determinant in this alternative
representative T_p. If p=17 mod 24, T_p=T_17 mod 5: X^8-1 splits into
distinct roots in F_25, where positive powers at every element have period
24. T_17=3 mod 5, so T_p is a nonzero integer. For each such p, every
prime q in the indicated progression except the finitely many dividing
T_p succeeds at the single pair (8,2).

For each prime p=17 mod 24 greater than 17 one can additionally arrange
that widths 1 and 2 only distinguish the fields if one of c, c-1, c+1
already yields a proper gcd. Over F_p the local scalar power on units is
inversion, and the only roots of (t+1)^n-t^n-1 are 0 and -1, since the
other candidates satisfy t²+t+1=0 and 3 does not divide p-1. The central
difference (t+1)^n-(t-1)^n-2 vanishes only at 0 (test t=±1 separately).
Over the reals the polynomials with exponent p in place of n have these
same root sets: for the first use positivity for t>0, the symmetry
t -> -1-t, and strict inequality for -1<t<0. For the second the remaining
terms are positive multiples of even powers of t. Take the splitting
fields of their squarefree parts and the (p-1)th cyclotomic field.
Chebotarev applied to complex conjugation in their compositum gives
infinitely many unramified primes q>p with q=-1 mod (p-1), for which only
the real roots reduce to linear factors (exclude primes of bad reduction).
Also exclude the prime divisors of T_p. At width 2 the leading coefficient
is half the central difference. The roots 1 and -1 of X²-1 are detected
by the first difference at c and c-1, respectively. Thus the entire
Euclidean degree profiles depend only on the three endpoint classes.
"""

from math import comb, gcd, prod
from random import SystemRandom

from binomial_projection import folded_defect
from hankel_projection import euclidean_indices, hankel, integer_determinant


def fourth_minor(n, offset):
    coefficients = folded_defect(n, 8, offset)
    return integer_determinant(hankel(coefficients, 4)) % n


def sample_width_eight(n, rng=None):
    """One unit-offset trial, returning (offset, determinant, divisor) on success."""
    if n < 2:
        raise ValueError("expected modulus >= 2")
    rng = SystemRandom() if rng is None else rng
    offset = rng.randrange(1, n)
    while gcd(offset, n) != 1:
        offset = rng.randrange(1, n)
    value = fourth_minor(n, offset)
    divisor = gcd(value, n)
    if 1 < divisor < n:
        return offset, value, divisor
    return None


def check_binomials():
    # Both sides are polynomials over Q of degree at most 16. In each
    # permutation term the sum of the four binomial lower indices is 16.
    denominator = prod(7-i-j for i in range(4) for j in range(4))
    for x in range(17):
        matrix = [[comb(x, 1+i+j) for j in range(4)] for i in range(4)]
        numerator = prod(x+i-j for i in range(4) for j in range(4))
        assert denominator * integer_determinant(matrix) == numerator
    b = [0] * 8
    for j in range(1, 17):
        b[-j % 8] += comb(17, j) * 2**(17-j)
    assert integer_determinant(hankel(b, 4)) % 5 == 3


def check():
    check_binomials()
    for p, q in ((17, 31), (41, 239), (89, 1583)):
        n = p * q
        assert p % 8 == 1 and (q + 1) % (p - 1) == 0
        assert all(fourth_minor(n, c) % p == 0 for c in range(p))
        misses = sum(fourth_minor(n, c) % q == 0 for c in range(1, q))
        assert misses <= p - 9
        value = fourth_minor(n, 2)
        assert gcd(value, n) == p
        print(f"N={n}: c=2 gives determinant {value} and gcd {p}; "
              f"unit-offset success {(q-1)-misses}/{q-1}.")
    # A single predetermined offset need not succeed on the full class.
    assert fourth_minor(97 * 191, 2) == 0
    assert gcd(fourth_minor(97 * 191, 3), 97 * 191) == 97
    n, p, q = 9799, 41, 239
    b = folded_defect(n, 8, 2)
    assert euclidean_indices(b, p) == [0, 1, 2, 6, 7, 8]
    assert euclidean_indices(b, q) == list(range(9))
    # For this example a width 1 or 2 witness must already disclose a
    # factor via gcd(c,n), gcd(c+1,n), or gcd(c-1,n). Checking the three
    # endpoint classes and the remaining classes locally suffices by CRT.
    for width in (1, 2):
        def signatures(prime):
            result = {}
            for c in range(prime):
                endpoint = next((a for a in (-1, 0, 1) if (c-a) % prime == 0), None)
                profile = tuple(euclidean_indices(folded_defect(n, width, c), prime))
                result.setdefault(endpoint, set()).add(profile)
            return result
        left, right = signatures(p), signatures(q)
        assert left == right and all(len(profiles) == 1 for profiles in left.values())


if __name__ == "__main__":
    check()
