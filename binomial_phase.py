"""Reduce factoring to constant-accuracy cosines of one modular coefficient.

Write A_N(k)=(-1)^k binom(N-1,k). The requested observable is

    cos(2 pi t (A_N(k)-1)/N).

Only its numerical value within 1/4 is needed. For b=bit_length(N),
each k uses powers of two t in [k/(8b),k]. The interface takes their
binary encodings. No efficient implementation of the observable is assumed.

Proof for odd composite N. Write p for the least prime divisor.
Before p, the cosine is 1 for every t. For p<=k<2p, the signed prefix
identity in binomial_probe.py gives (1-A_N(k))/N modulo 1 as
S=sum(1/r for distinct primes r|N with r<=k). There are at most
(p+1)/2 odd candidates in [p,2p), so 1/p <= S <= (p+1)/(2p) <= 1-1/p.
Thus the distance d from S to the nearest integer is at least 1/k.
There are also at most b distinct primes, whence d <= S <= b/p < 2b/k.
Choose the first dyadic t>=1 with t*d>=1/4. Then 1/4<=t*d<=1/2,
and k/(8b)<=t<=k. For this frequency the cosine is nonpositive.
The two outcomes therefore stay separated with absolute errors up to 1/4.

The dyadic search and binary refinement in least_factor use O(b)
comparisons, every one before 2p. On primes all the comparisons have
cosine 1. The number of retained frequencies per comparison is O(log b).
Recursing on proper cofactors gives a polynomial number of queries for
the full factorization. This counts queries, not the cost of providing them.

There is a sampling version. Take L a power of two with 2k<=L<4k, choose
t uniformly from 0,...,L-1, and suppose a coin lands heads with probability
sin²(pi*t*(A_N(k)-1)/N). Before p the coin always lands tails. In the
crossed range, the mean of exp(2*pi*i*t*d) has magnitude at most
1/(L*sin(pi*d)) <= 1/(2*L*d) <= 1/4, by the geometric sum. Thus one
toss detects a crossing with probability at least 3/8. Independent repeats
give O(log(b/delta)) tosses per comparison for overall failure at most delta
in a least-prime search. Implementing this coin efficiently is open here.

Conversely, factoring suffices to evaluate the phase in polynomial bit time
on the promise k<2p used by the search. With the factorization given,
sum N/r over distinct prime divisors r<=k, reduce modulo N, and evaluate
the cosine of the resulting rational turn to constant accuracy.
"""

from math import cos, tau

from binomial_probe import least_factor, signed_coefficient


def harmonics(n, k):
    """Yield the dyadic integers in [k/(8*bit_length(n)), k]."""
    if n < 2 or not 1 <= k < n:
        raise ValueError("expected n>=2 and 1<=k<n")
    t = 1 << (k.bit_length()-1)
    while t and 8*n.bit_length()*t >= k:
        yield t
        t //= 2


def reference_phase(n, k, t):
    """Numerical check only. Computing the residue here incurs its full cost."""
    residue = signed_coefficient(n, k)
    angle = (t*(residue-1)) % n
    return cos(tau*(angle/n))


def least_factor_from_phase(n, phase):
    """Least prime divisor of a composite, or None for a prime, given the oracle."""
    if n < 2:
        raise ValueError("expected n>=2")
    if n % 2 == 0:
        return 2 if n > 2 else None

    def equals_one(modulus, k):
        return all(phase(modulus, k, t) > 0.5 for t in harmonics(modulus, k))

    return least_factor(n, equals_one)


if __name__ == "__main__":
    from math import comb, isqrt

    checks = 0
    for n in range(2, 2501):
        expected = next((d for d in range(2, isqrt(n)+1) if n % d == 0), None)
        for error in (-0.25, 0.25):
            def bounded_phase(modulus, k, t):
                a = (-1)**k * comb(modulus-1, k)
                return cos(tau*((t*(a-1)) % modulus)/modulus) + error

            assert least_factor_from_phase(n, bounded_phase) == expected
            checks += 1
    print(f"Verified prime and least-divisor decisions with both extreme errors in {checks} runs.")
