"""Deterministic reduction of modular order to one zero-frequency comparison.

The oracle accepts a unit g of odd order modulo M and a power of two L.
Its sole question is whether the Shor probability of k=0 mod L exceeds
1/L, using any dyadic register Q>=max(L,M²) divisible by L. The ideal law
and the half-wave law from sign_marginal.py give the same answer. On
summing the ideal squared amplitudes over the congruence class, one gets

  L Pr[k=0 mod L] = 1 + 2 sum_(1<=j<L) (1-j/L) [g^(jQ/L)=1].

All terms are nonnegative. Since Q/L is dyadic and ord(g) is odd, the
indicator is exactly [ord(g) divides j]. The half-wave autocorrelation
also equals 1 at zero frequency. Hence the answer is [ord(g)<L].

To reconstruct an arbitrary order r, strip its 2-part by replacing a with
g=a^(2^b) mod N, b=bit_length(N). Its odd order d is <N. The following
construction allows comparison of d with any integer t in [1,N-1],
using one common L for every comparison at that N. Put H=2b+3, F=H!,
and take L dyadic >=4(H+2)FN². Inside (L/(t+1),L/t) place H consecutive
members of the progression 1 mod F. The interval has length >=4(H+2)F.
These k are odd and pairwise coprime: a common prime divisor would divide
both (i-j)F and a number equal to 1 mod F; all prime factors of i-j
divide F. Since Nd has fewer than H distinct prime factors, at least one
k is coprime to Nd. Candidates sharing a prime with N may be skipped.

Lift g by CRT to A=g mod N and A=1+k mod k². Its order modulo Nk² is
lcm(d,k), because (1+k)^h = 1+hk mod k². If d<=t, every lift has order
<=kd<L. If d>=t+1, at least one lift has order kd>L. Thus requiring all
answers to be yes is an exact, deterministic test of d<=t. Binary search
takes O(b²) oracle queries at one L; all integers involved have O(b log b)
bits. After discovering d, square a^d until reaching 1 to recover r.

Conversely, an order evaluator implements the oracle by direct comparison.
These are deterministic polynomial-time oracle reductions. The computation
of the requested yes/no answer from M,A,L alone is the unresolved step.
In particular the exact-order oracle used by the tests is a reference.
"""

from math import factorial, gcd, isqrt, lcm


def order_from_zero_bin(n, a, above_uniform):
    """Recover ord_n(a) using above_uniform(modulus, odd_order_unit, width)."""
    if n < 2 or gcd(n, a) != 1:
        raise ValueError("require a unit modulo N >= 2")
    b = n.bit_length()
    g = pow(a, 1 << b, n)
    h = 2*b + 3
    step = factorial(h)
    minimum_width = 4*(h + 2)*step*n*n
    width = 1 << (minimum_width - 1).bit_length()

    def at_most(t):
        start = width // ((t+1)*step) + 1
        for index in range(start, start+h):
            k = 1 + index*step
            if gcd(k, n) != 1:
                continue
            square = k*k
            modulus = n*square
            # Start at 1+k, then add a multiple of k² to match g modulo n.
            adjustment = (g-1-k)*pow(square, -1, n) % n
            lifted = 1 + k + square*adjustment
            if not above_uniform(modulus, lifted, width):
                return False
        return True

    lo, hi = 1, n-1
    while lo < hi:
        mid = (lo+hi)//2
        if at_most(mid):
            hi = mid
        else:
            lo = mid+1
    order = lo
    value = pow(a, order, n)
    for _ in range(b+1):
        if value == 1:
            return order
        value = value*value % n
        order *= 2
    raise ArithmeticError("inconsistent oracle answers")


def check():
    from fractions import Fraction
    from sign_marginal import scaled_marginal

    def slow_order(a, n):
        value = a % n
        r = 1
        while value != 1:
            value = value*a % n
            r += 1
        return r

    trials = queries = comparisons = 0
    for n in range(2, 53):
        for a in range(1, n):
            if gcd(a, n) != 1:
                continue
            r = slow_order(a, n)
            d = r // (r & -r)
            g = pow(a, 1 << n.bit_length(), n)
            q = 1 << (n*n).bit_length()
            for width in (2, 4, 8, 16):
                if width > q:
                    continue
                above = scaled_marginal(n, g, q, width, 0) > Fraction(1)
                assert above == (d < width)
                comparisons += 1

            def reference(modulus, lifted, width):
                nonlocal queries
                k = isqrt(modulus//n)
                assert modulus == n*k*k and gcd(n, k) == 1
                assert lifted % n == g and lifted % (k*k) == 1+k
                exact = lcm(d, k)
                assert pow(lifted, exact, modulus) == 1
                queries += 1
                return exact < width

            assert order_from_zero_bin(n, a, reference) == r
            trials += 1
    print(f"Recovered {trials} reference orders from {queries} comparisons "
          f"on CRT lifts; checked {comparisons} exact zero-bin marginals.")


if __name__ == "__main__":
    check()
