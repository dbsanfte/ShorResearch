"""Replace inverse-polynomial overlap with Shor bins by a divisor distribution.

Let Q be the first power of two above N², r=ord_N(a), mu uniform on the
distinct rational phases j/r (0<=j<r). The law of their reduced denominator
is D_r(t)=phi(t)/r for t|r, zero otherwise: there are exactly phi(t) such
numerators. Here phi(1)=1 and the sole phase with denominator 1 is 0. For
laws P,R use ov(P,R)=sum min(P,R). The following reductions at this same
grid use neither r nor a trigonometric evaluation.

From bins to denominators. Suppose R has overlap >=1/H with the Shor law
P. Couple K~P and K'~R to agree with probability >=1/H. In this coupling
retain the ideal hidden uniform phase j/r and its conditional kernel for K.
For T=4H, with probability >=1/H-1/(2T-1) the bins agree AND K is at
circular distance <=T from the nearest bin k0 to Qj/r (robust_fourier.py).
Shift K' by one independent integer uniform on [-T,T] and wrap modulo Q.
On that joint event the chance of landing at k0 is at least 1/(2T+1),
including when multiple shifts coincide modulo Q. Return the reduced
denominator of the closest rational to the shifted bin divided by Q with
denominator <=N. At k0 this rational is uniquely j/r: distinct fractions
are separated by >=1/N² and |k0/Q-j/r|<=1/(2Q). k0 is in [0,Q) since
Q/r>1. The constructed coupling therefore proves denominator overlap
>=(1/H-1/(8H-1))/(8H+1) >=1/(18H²).

From denominators to bins. Given t from any distribution on [1,N] with
overlap epsilon with D_r, draw a uniform reduced numerator u modulo t
by rejection using gcd, then round Q u/t to the nearest bin. The expected
number of attempts is t/phi(t)<=1+log_2(t): if t has h distinct prime
divisors in increasing order, the i-th prime is at least i+1, and the
Euler factors telescope to h+1. The resulting *phase* distribution has
exactly the same overlap epsilon with mu, because both choose uniformly
within each denominator. The ideal Fejer kernel puts at least 4/pi² at
the nearest bin for each phase. Thus the rounded bin law has overlap
>=4 epsilon/pi² with P. This last inequality also follows by applying
the rounding map to the common subdistribution. A polynomial trial cap
can reduce the rejection failure below any requested inverse polynomial.

Trying public candidate denominators. If a prime ell|r and all denominators
emitted by a proposal omit ell, its overlap with D_r is <=1/ell; already
the ideal mass omitting the full ell-primary power is 1/ell. This holds
for arbitrary mixing and adaptive choices within that support. In the
balanced semiprime model of sparse_exponent_bounds.py, its first proof
exhibits an ell>exp(Omega(sqrt(b log b))) dividing a local order and
dividing none of a prescribed polynomial dictionary's nonzero f(N)'s,
outside exp(-Omega(sqrt(b log b))) exceptions. There the denominator
proposal fails even if it can select *any* divisors of those values.
The hypotheses on dictionary degrees, heights and dependence on the input
are in that file. They exclude arbitrary computable functions of N.

One explicitly samplable proposal guesses an integer s and returns
s/gcd(s,J) with J uniform modulo s. Its overlap with the target has the
exact closed form gcd(r,s)/max(r,s): sum phi(t)/max(r,s) over the divisors
of gcd(r,s). This makes the required accuracy of a candidate period
quantitative. If the overlap is >=1/H, then r/gcd(r,s)<=H and
r divides s*lcm(1,...,H). Knowledge of such a candidate s already
suffices for the usual modular power and square-root splitting tests.

For the pooled variant in robust_fourier.py, choose a fresh uniform unit
first, then choose its phase. Every denominator divides the exponent
lambda(N) of the unit group. Hence uniform integers in [1,N] have overlap
at most tau(lambda(N))/N <= 2/sqrt(N): divisors pair around the square
root and lambda(N)<=N. Even with complete freedom to ignore which base
was used, this sampler misses the inverse-polynomial criterion in log N.
For N=15 the pooled masses at denominators 1,2,4 are 7/16,5/16,4/16;
for the individual base 2 those masses are 1/4,1/4,1/2.

Testing an approximate totient from a square-root estimate. Let N=pq with
distinct balanced primes, S0=p+q and phi=(p-1)(q-1)=N+1-S0. A proposal
may guess any S of size O(sqrt(N)), possibly adaptively or randomly, and
put s=N+1-S. The D_s proposal assigns exactly gcd(s,phi)/s of its mass
to divisors of phi, by the totient divisor sum. Every ideal denominator
divides phi. When S!=S0, gcd(s,phi) divides the nonzero S-S0, so this
mass is O(1/sqrt(N)). The overlap of any mixture of these D_s with the
pooled ideal law is <=Pr[S=S0]+O(1/sqrt(N)), for every balanced pair.
When S=S0 the factors already follow from the quadratic with sum S.

Even an arbitrary choice of a divisor t of s obeys a related bound.
At an incorrect guess, any output in the ideal support satisfies
t<=|S-S0|<=M, with M=O(sqrt(N)). Thus overlap <=Pr[S=S0]+P_ideal[t<=M].
Write lambda for the unit-group exponent. Conditional on base order r,
the small-denominator mass is <=M*tau(r)/r. The unit group has a cyclic
quotient of order lambda by the finite abelian group theorem. A uniform
image has E[1/order]=sum_(d|lambda) phi(d)/d /lambda <=tau(lambda)/lambda,
and the original order is at least the image order. Since tau(r)<=tau(lambda),
the pooled mass is <=M*tau(lambda)^2/lambda. This is negligible for
every family with lambda>=N^(1/2+eta) for a fixed eta>0.

This condition holds, for example, with probability tending to one for
independent distinct uniform primes in [X,2X]. The chance their shifted
gcd exceeds X^delta is O(log²(X)*(X^(-delta)+log(X)/X)): sum the squared
progression bound O(log²(X)*(1/d+1/X)^2) for X^delta<=d<=2X. It follows
that lambda=phi/gcd(p-1,q-1)>=X^(2-delta)/O(1) outside this event. Use
the standard divisor estimate tau(lambda)=lambda^o(1). The support
argument covers any distribution on divisors of s, including divisors
of floor((N+1-S)/k) for polynomial k after adding the remainder to S.

All reductions are uniform polynomial time in the input bit length and
the reciprocal of the overlap. Producing a suitable denominator from
arbitrary (N,a) without the Fourier source remains the open search step.
"""

from fractions import Fraction
from math import gcd

from robust_fourier import fourier_grid


def denominator_from_bin(n, observed, inverse_overlap, rng):
    """Use one uniform shift and one rational approximation on the standard grid."""
    grid = fourier_grid(n)
    if not 0 <= observed < grid or inverse_overlap < 1:
        raise ValueError("invalid bin or inverse overlap")
    radius = 4 * inverse_overlap
    shifted = (observed + rng.randrange(-radius, radius+1)) % grid
    return Fraction(shifted, grid).limit_denominator(n).denominator


def bin_from_denominator(n, denominator, rng):
    """Return a nearest Fourier bin for a uniform reduced numerator."""
    if not 1 <= denominator <= n:
        raise ValueError("denominator must be in [1,N]")
    grid = fourier_grid(n)
    numerator = rng.randrange(denominator)
    while gcd(numerator, denominator) != 1:
        numerator = rng.randrange(denominator)
    return (2*grid*numerator + denominator) // (2*denominator)


def sample_guessed_denominator(guess, rng):
    if guess < 1:
        raise ValueError("guessed order must be positive")
    return guess // gcd(guess, rng.randrange(guess))


def check():
    from collections import Counter
    from math import isqrt, pi, sin
    from random import Random

    rng = Random(129)
    count = 0
    for n in range(2, 26):
        q = fourier_grid(n)
        for r in range(1, n+1):
            counts = Counter(r // gcd(j, r) for j in range(r))
            other = n
            other_counts = Counter(other // gcd(j,other) for j in range(other))
            overlap = sum(min(Fraction(v,r), Fraction(other_counts[t],other))
                          for t, v in counts.items())
            assert overlap == Fraction(gcd(r,other), max(r,other))
            for t in range(1, n+1):
                assert counts[t] == (sum(gcd(i,t) == 1 for i in range(t))
                                     if r % t == 0 else 0)
            for j in range(r):
                phase = Fraction(j,r)
                center = (2*q*j+r) // (2*r)
                assert Fraction(center,q).limit_denominator(n) == phase
                angle = float(phase - Fraction(center,q))*pi
                mass = (sin(q*angle)/(q*sin(angle)))**2 if angle else 1
                assert mass+1e-12 >= 4/pi**2
                count += 1
            t = rng.randrange(1, n+1)
            observed = bin_from_denominator(n,t,rng)
            assert Fraction(observed,q).limit_denominator(n).denominator == t
            assert 1 <= denominator_from_bin(n,observed,2,rng) <= n
    print(f"Verified nearest-bin inversion, the Fejer bound, and totient "
          f"denominator counts across {count} rational phases.")
    p, q = 2000003, 3150817
    n = p*q
    guessed_sum = 2*(isqrt(n)+1)
    guessed_totient = n+1-guessed_sum
    true_totient = (p-1)*(q-1)
    common = gcd(guessed_totient, true_totient)
    assert guessed_sum != p+q and (p+q-guessed_sum) % common == 0
    print(f"N={n}, square-root estimate S={guessed_sum}: guessed-totient "
          f"mass on divisors of the true totient is {Fraction(common,guessed_totient)}.")


if __name__ == "__main__":
    check()
