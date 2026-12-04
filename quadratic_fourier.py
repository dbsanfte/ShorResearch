"""Exact classical samplers for quadratic Fourier interference.

Use e(t)=exp(2 pi i t/N) for odd N. Start with uniform x in (Z/N)^m,
apply the phase e(Q0(x)), attach the values of quadratic polynomials
Q1(x),...,Qt(x), and Fourier-transform every register with negative
exponent. The complete joint sample has this simple construction:

  draw h uniform in (Z/N)^t and u uniform in (Z/N)^m independently;
  set k = grad(Q0 - sum_j h_j Q_j)(u) modulo N; return (h,k).

Indeed h is uniform by orthogonality. Write the conditional phase as
P(x)=x^T A x+b^T x+c with A symmetric (2 is invertible). The squared
unnormalized sum at k expands over x and the difference v=x'-x. Its x
sum vanishes unless 2Av=0, which also forces v^T A v=0. What remains
is N^m times the sum of e((b-k)^T v) on ker(2A). Hence k is uniform
on b+im(2A), since the annihilator of the kernel equals the image of
the transpose, and 2A is symmetric. A uniform u produces exactly this
uniform image. This allows cross terms between coordinates and repeated
prime factors of N. No transform, inversion, or factorization is needed.
For the single label x² the law is gcd(h,N)/N² when gcd(h,N) divides k,
and zero otherwise. Discarding h gives the same k marginal as leaving
the label untouched and discarding it. Conditional quadratic-phase
states fall within the normalizer simulation literature; see M. Van den
Nest, https://arxiv.org/abs/1201.4867. Copying a quadratic label itself
is a nonlinear operation; Fourier measurement of that label is essential
to the conditional-chirp argument.

Multiplicative phases. Let N now be odd and squarefree. Draw the input
superposition on units, multiply by Jacobi(x,N), attach x², measure the
Fourier bin k of x, and discard the square. An exact classical sampler
is k=(t²+1)u, with t uniform mod N and u an independent uniform unit.
Without the Jacobi phase use t²-1 instead. By CRT the quantum law is
the product of the prime-field laws, up to fixed unit scalings of the
Fourier bins. In F_p only x and -x share a nonzero square. Their relative
phase epsilon is Legendre(-1,p) for the Jacobi input and 1 otherwise.
Summing over units gives Pr(k=0)=(1+epsilon)/p, with all nonzero bins
equally likely. The quadratic t²+1 or t²-1 has exactly that many roots
as a fraction of its domain; multiplying by u randomizes the nonzeros.
That invariance also removes the local Fourier scalings. This sampler
covers the indicated marginal; it does not return the unchanged label.

Conditioning instead. For N=pq with distinct odd primes, write the four
roots of 1 as {1,-1,w,-w}. With no extra phase, conditional on y=1 the
scaled bin mass is D(t)=N Pr(k=t|y=1)=(cos(2 pi t/N)+cos(2 pi wt/N))².
At y=u² with known unit root u the mass at k is D(uk). Its harmonics at
±(w+1),±(w-1) have coefficient 1/2, hence those frequency indices split
N by gcd. A Jacobi phase on these roots changes the signs but preserves
the magnitudes of these four coefficients: the pairs giving each such
difference have the same product of their signs.

Even the single unphased D(1) to absolute error N^-8 gives a factor in
polynomial bit time. Put j=min(w,N-w). Then 2<=j<=(N-3)/2: a root at
(N±1)/2 would give N|3. Throughout this range the cosine sum is positive,
and adjacent cos(2 pi j/N) differ by at least 2 sin²(pi/N)>=8/N².
Consequently adjacent squared sums are separated by at least 64/N⁴.
Binary search on j, then take gcd(j-1,N). The search below uses rational
Taylor approximations. Machin's formula for pi uses alternating arctan
series with remainder <=5^(-2M-1) per series; for x<=4 the cosine tail
after M terms is <=4^(2M)/(2M)!. At M=8 bit_length(N)+16 both errors,
including rounding pi to 12 bit_length(N)+24 fractional bits and
propagation of the pi error, are smaller than N^-8/100. The
rational numerators and denominators have polynomial bit lengths.

Access matters. An ordinary square-label sample from the full uniform
input hits y=1 with probability 4/N. A density oracle can instead be
queried at (u²,t/u) for any known unit u. Under uniform unit u and
uniform t, u² is uniform among unit squares and k=t/u is independent
uniform. On those labels N² Pr(y,k)=4D(t) for the full uniform input.
Thus mean absolute error of a scaled-density oracle on all labels/bins
transfers to this experiment at a cost of at most N/(#unit squares)
before the division by 4. This is a constant for balanced semiprimes.

A random joint sample (y,k) need not reveal a square root u of its y.
There is a precise substitute: conditioned on y and k both units, it
is statistically equivalent to a sample of v=t² for t drawn from D/N
conditioned on t being a unit, plus an independent uniform unit k.
Indeed choose a uniform unit root u independently of t, set y=u² and
k=t/u. Then k is uniform independently of t, and v=k²y. Conversely
given this v and a uniform k, set y=v/k². This equivalence retains the
squared Fourier bin; it gives no root of v and no pointwise density
query. Postselecting the actual y,k-unit event is cheap on balanced
semiprimes. We do not infer efficient factoring from that sampler alone.

There is nevertheless a useful unconditional transfer for a few copies.
Every fibre of x -> x² on squarefree pq has size at most four, including
nonunit labels. For equal-magnitude input amplitudes, with arbitrary
phases, Cauchy-Schwarz gives Pr(k|y)<=4/N. The efficiently samplable
proposal that draws ordinary x, sets y=x², and draws an independent
uniform k dominates the true joint law by a factor 1/4 pointwise.
On c independent copies its probability of every event is at least
4^-c times the true probability. The same bound holds for a joint
Fourier transform across c copied labels with arbitrary input phases,
since each joint fibre has at most 4^c points and each Fourier matrix
entry has magnitude N^(-c/2). Thus any efficient factoring readout
with inverse-polynomial success using O(log(bit_length(N))) such copies
already yields randomized polynomial-time factoring with the elementary
proposal. This transfers success probabilities without giving exact
conditional samples, and does not yield a polynomial factor for an
arbitrary polynomial number of copies.
For a degree-e univariate label nonconstant over each prime field, the
same argument replaces 4 by e², by the field root bound and CRT. Thus
it also applies to a cubic label. When cubing is a permutation in both
fields, there is just one element per fibre, and a uniform k independent
of the sampled cube is already the exact kept-label law.
"""

from cmath import exp
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import gcd, tau
from random import SystemRandom

from jacobi_marginal import jacobi


@dataclass(frozen=True)
class Quadratic:
    linear: tuple
    terms: tuple  # (i,j,c) for each term c*x_i*x_j
    constant: int = 0

    def value(self, x):
        return (self.constant + sum(c*v for c, v in zip(self.linear, x))
                + sum(c*x[i]*x[j] for i, j, c in self.terms))

    def gradient(self, x):
        result = list(self.linear)
        for i, j, c in self.terms:
            result[i] += c*x[j]
            result[j] += c*x[i]
        return result


def gradient_bin(n, phase, labels, h, u):
    result = phase.gradient(u)
    for frequency, label in zip(h, labels):
        for i, value in enumerate(label.gradient(u)):
            result[i] -= frequency*value
    return tuple(value % n for value in result)


def sample_quadratic_graph(n, phase, labels, rng=None):
    labels = tuple(labels)
    if n < 3 or n % 2 == 0 or any(len(q.linear) != len(phase.linear) for q in labels):
        raise ValueError("expected an odd modulus and quadratic forms of the same dimension")
    rng = SystemRandom() if rng is None else rng
    h = tuple(rng.randrange(n) for _ in labels)
    u = tuple(rng.randrange(n) for _ in phase.linear)
    return h, gradient_bin(n, phase, labels, h, u)


def sample_unit_square_marginal(n, jacobi_phase=True, rng=None):
    """Exact k marginal under the promised odd squarefree modulus."""
    if n < 3 or n % 2 == 0:
        raise ValueError("expected an odd squarefree modulus >= 3")
    rng = SystemRandom() if rng is None else rng
    unit = rng.randrange(1, n)
    while gcd(unit, n) != 1:
        unit = rng.randrange(1, n)
    t = rng.randrange(n)
    return (t*t + (1 if jacobi_phase else -1))*unit % n


def cosine_grid(n):
    """Return polynomial-precision rational cos(2πj/n) on the first half-grid."""
    terms = 8*n.bit_length()+16

    def arctan_inverse(q):
        return sum(Fraction((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(terms))

    scale = 1 << (12*n.bit_length()+24)
    machin = 16*arctan_inverse(5)-4*arctan_inverse(239)
    pi_approx = Fraction(round(scale*machin), scale)

    def cosine(j):
        square = (2*j*pi_approx/n)**2
        value = term = Fraction(1)
        for i in range(1, terms):
            term *= -square / ((2*i-1)*2*i)
            value += term
        return value

    return cosine


def factor_from_root_density(n, scaled_probability):
    """Recover a divisor from D(1) within N^-8, for a product of distinct odd primes."""
    cosine = cosine_grid(n)
    first = cosine(1)

    def squared_sum(j):
        return (first+cosine(j))**2

    lo, hi = 2, (n-3)//2
    while lo < hi:
        mid = (lo+hi)//2
        if squared_sum(mid) > scaled_probability:
            lo = mid+1
        else:
            hi = mid
    candidates = {max(2, lo-1), lo}
    index = min(candidates, key=lambda j: abs(squared_sum(j)-scaled_probability))
    divisor = gcd(index-1, n)
    if not 1 < divisor < n or index*index % n != 1:
        raise ValueError("input did not yield a nontrivial square root of one")
    return divisor


def check():
    from collections import Counter
    from math import cos

    phase = Quadratic((2, -1), ((0, 1, 1),))
    labels = (Quadratic((0, 1), ((0, 0, 3),)), Quadratic((1, 0), ((0, 1, -2),)))
    for n, polys in ((5, labels), (9, labels[:1])):
        points = tuple(product(range(n), repeat=2))
        for h in product(range(n), repeat=len(polys)):
            counts = Counter(gradient_bin(n, phase, polys, h, u) for u in points)
            phases = [phase.value(x)-sum(j*q.value(x) for j, q in zip(h, polys)) for x in points]
            for k in points:
                amplitude = sum(exp(1j*tau*((v-k[0]*x[0]-k[1]*x[1]) % n)/n)
                                for x, v in zip(points, phases)) / len(points)
                assert abs(abs(amplitude)**2 - counts[k]/len(points)) < 1e-9

    for n in (15, 21, 35):
        units = [x for x in range(1, n) if gcd(x, n) == 1]
        labels = {x*x % n for x in units}
        roots = {y: [x for x in units if x*x % n == y] for y in labels}
        all_roots = {x*x % n: [] for x in range(n)}
        for x in range(n):
            all_roots[x*x % n].append(x)
        for group in all_roots.values():
            for k in range(n):
                value = abs(sum(exp(1j*tau*k*x/n) for x in group))**2
                assert value <= 4*len(group) + 1e-8
        for phased in (False, True):
            counts = Counter((t*t+(1 if phased else -1))*u % n for t in range(n) for u in units)
            for k in range(n):
                mass = sum(abs(sum((jacobi(x, n) if phased else 1)*exp(1j*tau*k*x/n)
                                   for x in group))**2 for group in roots.values())
                assert abs(mass-counts[k]) < 1e-8
        w = min(x for x in roots[1] if x not in (1, n-1))
        density = [(cos(tau*t/n)+cos(tau*w*t/n))**2 for t in range(n)]
        square_weights = {v: sum(density[t] for t in group) for v, group in roots.items()}
        for y, group in roots.items():
            for k in range(n):
                target = abs(sum(exp(1j*tau*k*x/n) for x in group))**2 / 4
                assert all(abs(target-density[u*k % n]) < 1e-9 for u in group)
                if gcd(k, n) == 1:
                    assert abs(4*target-square_weights[k*k*y % n]) < 1e-8
        phased_density = [abs(sum(jacobi(x, n)*exp(1j*tau*t*x/n) for x in roots[1]))**2/4
                          for t in range(n)]
        for f in ((w+1) % n, (w-1) % n):
            coefficient = sum(v*exp(-1j*tau*t*f/n) for t, v in enumerate(density))/n
            assert abs(coefficient-0.5) < 1e-9 and 1 < gcd(f, n) < n
            phased = sum(v*exp(-1j*tau*t*f/n) for t, v in enumerate(phased_density))/n
            assert abs(abs(phased)-0.5) < 1e-9
        # An exact rational proxy rounded to the precision of the assumed oracle.
        approximation = Fraction(density[1]).limit_denominator(n**8)
        assert factor_from_root_density(n, approximation) in (gcd(w-1, n), gcd(w+1, n))
    print("Verified quadratic gradient sampling, unit square marginals, and conditional factor recovery.")


if __name__ == "__main__":
    check()
