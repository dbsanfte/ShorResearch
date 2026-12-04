"""Can shifted Jacobi symbols predict the first informative marginal sign?

Let N be odd and squarefree. At the first informative width, the target
in sign_marginal.py is sigma(s)=sign(1-4 dist(ds/L,Z)), where d is the
odd part of ord_N(a), L is the first dyadic width greater than d, and
s is uniform in {0,...,L-1}. Thus sigma(s)=sign(cos(2 pi ds/L)).
It has mean zero and two ties for L>=4 (none at L=2). Consider features
J_t(s)=(g**(s+t)-1 | N), the Jacobi symbol. One may take g=a, or the
computable g=a**(Q/L) mod N when Q is dyadic and Q>=2 ord_N(a). Write
R=ord_N(g), R_p=ord_p(g). In the second case R=d. In both cases L<=2R.

Single symbol. At every integer t,

  |E_s sigma(s) J_t(s)| <= C(L,R) sqrt(N)/L,
  C(L,R)=2(1+log L)(5+2 log(2R)).

For bounded fixed recodings of the two nonzero signs and arbitrary output
in [-1,1] whenever the symbol is zero, add at most 2 sum_{p|N}(1/R_p+1/L).
Indeed a zero needs s=-t mod R_p for some p. An algorithm may take a gcd
on a zero to obtain a divisor. Those exceptional positions are included.

For odd-order g there is also an exact symmetry. Jacobi(g,N)=1, so
J_t(s) for base g**(-1) equals Jacobi(-1,N) times J_t(s) for base g,
by factoring g**(-s-t)-1. When N=3 mod 4 the target is unchanged and
the raw symbol changes sign. Its correlations therefore cancel across
an inverse pair even for a fixed sparse set of query positions. A rule
that changes orientation between bases need not share this symmetry.

Fixed lists. The k shifts and a common Boolean postprocessing function
can depend on N,a,L and independent randomness. They are fixed before s
is supplied. Compute u_i=g**t_i mod N, including negative shifts. Merge
equal u_i. If u_i and u_j agree in only some prime fields, gcd(u_i-u_j,N)
already gives a proper divisor. Otherwise the remaining u_i are distinct
in every field. Under this latter condition, for N=pq the correlation of
any common Boolean function of the k signs, with arbitrary outputs on
positions where any input is zero, is at most

  2**(k/2) k**2 C(L,R) sqrt(N)/L + 2k sum_{r|N prime}(1/R_r+1/L).

For general squarefree N use k**omega(N) in place of k**2. The bound
concerns uniformly queried s. It does not bound an independent predictor
on the sparse list s=1,2,4,... or arbitrary use of s in the prediction.
For binary predictions, agreement conditional on a nontie is 1/2 plus
the signed correlation divided by twice the fraction of nonties.

Complete sums. On G=prod_{p|N} F_p^*, the cyclic subgroup K=<g> has
order R. The frequency character g**s -> exp(2 pi i h s/R) extends to
G by finite abelian duality. Average its extensions over K's annihilator.
They agree on K and their average vanishes outside K. Hence the complete
sum of one feature against that frequency is an average of products of
local sums sum_{x!=0} psi(x) chi_p(u x-1). Substitution gives a Jacobi
sum times a unit-modulus constant. Its size is sqrt(p) when psi and
psi*chi_p are nontrivial, and 1 when either is trivial. See K. Conrad,
Gauss and Jacobi sums, Cor. 2.5 and Th. 2.6:
https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf

For a product of j distinct features, the shifted linear factors have j
distinct nonzero roots at each prime. Write psi as a power of a primitive
character eta. In the corresponding single polynomial evaluated by eta,
each nonzero root has multiplicity (p-1)/2. Thus it is not a constant
times a (p-1)th power. There are at most j+1 distinct roots including 0.
Weil's multiplicative character bound gives j sqrt(p). When psi is trivial,
use (j-1)sqrt(p) and omit x=0 at a cost of at most 1. This proves the
complete bound j**omega(N) sqrt(N), uniformly in h. Original theorem:
A. Weil, On Some Exponential Sums, https://doi.org/10.1073/pnas.34.5.204
The multiplicative form is stated explicitly in Theorem 3.7 at
https://people.cs.uchicago.edu/~laci/papers/span1.pdf.

Completion. Suppose a periodic sequence of period R has all unnormalized
Fourier coefficients <=M in magnitude. On any interval of length L<=2R,
at any real frequency alpha, Fourier inversion bounds its exponential
sum by M/R times the sum over h mod R of min(L,1/(2||alpha+h/R||)).
Use L for the nearest frequency. In each direction, the jth frequency
from it has circular distance >=(j-1/2)/R up to the circle's midpoint.
The harmonic sum gives at most R(5+2 log(2R)). This allows fractional
frequencies and interval shifts. The base sign at d=1 has circular total
variation 4, so by discrete summation by parts its normalized coefficient
at h!=0 is <=4/(L |1-exp(2 pi i h/L)|) <=1/min(h,L-h). The mean is 0.
Odd d permutes its coefficients. Their l1 norm is <=2(1+log L), giving
the single-symbol and product correlation bounds above.

For a Boolean function F, Parseval bounds the l1 norm of its normalized
Walsh coefficients by 2**(k/2). The constant coefficient contributes zero.
Evaluate the Walsh polynomial on the actual {-1,0,1} symbols. Its value
stays in [-1,1], since at a zero coordinate it averages the two possible
signs. Thus arbitrary treatment of the zero positions contributes only
twice their union probability, without multiplying it by the Walsh norm.

Abundance. Choose distinct uniform primes p,q in [X,2X], then a uniform
unit mod pq. For every fixed delta>0, conditional on p, the probability
of order below X**(1-delta) is <=tau(p-1) X**(1-delta)/(p-1), which is
X**(-delta+o(1)). (Each possible order e has phi(e)<=e elements.) The
fraction of primes with 2**v2(p-1)>X**delta is O(log X/X**delta) by
counting the integers 1 modulo the smallest such power of two. The prime
number theorem supplies order X/log X choices. Also E gcd(p-1,q-1) is
O(log**3 X): expand gcd as a sum of phi(k), use O(X/k) choices for each
prime 1 modulo k, with k<=2X, and sum 1/k. Markov gives gcd<=X**delta
with probability 1-o(1). The local odd orders are then >=X**(1-2delta),
and their lcm d >= X**(2-5delta), simultaneously with probability 1-o(1).
In particular, for each epsilon>0 the single-symbol correlation, including
arbitrary zero handling, is <=N**(-1/2+epsilon) with probability 1-o(1).
For any fixed eta>0 and k<=(1-eta)log_2 N, choosing delta small enough
makes the multi-symbol bound tend to zero whenever the shifts do not
already supply a divisor. All bounds are uniform over the allowed shifts.
"""

from cmath import exp
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, log, prod, sqrt, tau

from sign_marginal import scaled_marginal
from sparse_exponent_bounds import order


def jacobi(value, modulus):
    """Compute the Jacobi symbol by quadratic reciprocity, without factoring."""
    if modulus < 1 or modulus % 2 == 0:
        raise ValueError("expected a positive odd modulus")
    value %= modulus
    sign = 1
    while value:
        while value % 2 == 0:
            value //= 2
            if modulus % 8 in (3, 5):
                sign = -sign
        if value % 4 == modulus % 4 == 3:
            sign = -sign
        value, modulus = modulus % value, value
    return sign if modulus == 1 else 0


def triangle_sign(odd_order, width, s):
    phase = odd_order * s % width
    numerator = width - 4 * min(phase, width - phase)
    return (numerator > 0) - (numerator < 0)


def shift_multipliers(n, base, shifts):
    """Merge duplicates and check each remaining pair for a proper gcd."""
    if n < 3 or n % 2 == 0 or gcd(base, n) != 1:
        raise ValueError("expected an odd modulus >= 3 and a unit base")
    multipliers = tuple(dict.fromkeys(pow(base, t, n) for t in shifts))
    for left, right in combinations(multipliers, 2):
        divisor = gcd(left - right, n)
        if divisor > 1:
            return multipliers, divisor
    return multipliers, None


def audit_predictions(n, base, odd_order, shifts):
    """Measure exact correlations by enumeration, supplied the true odd order."""
    if odd_order < 1 or odd_order % 2 == 0:
        raise ValueError("expected an odd positive order")
    width = 1 << odd_order.bit_length()
    multipliers, divisor = shift_multipliers(n, base, shifts)
    if not multipliers:
        raise ValueError("expected at least one shift")
    scores = defaultdict(int)
    first_correlation = zero_count = zero_advantage = ties = 0
    residue = 1
    for s in range(width):
        target = triangle_sign(odd_order, width, s)
        features = tuple(jacobi(residue * v - 1, n) for v in multipliers)
        first_correlation += target * features[0]
        ties += target == 0
        if 0 in features:
            zero_count += 1
            zero_advantage += abs(target)
        else:
            scores[features] += target
        residue = residue * base % n
    # A single common Boolean function picks the majority sign per input
    # vector. At an exceptional zero position allow even the correct answer.
    optimum = sum(abs(value) for value in scores.values()) + zero_advantage
    return (Fraction(first_correlation, width), Fraction(optimum, width),
            Fraction(zero_count, width), ties, divisor)


def check():
    # Compare the binary reciprocity implementation against local Euler criteria.
    for p, q in ((3, 5), (7, 11), (13, 17)):
        for x in range(p*q):
            local = [pow(x, (r-1)//2, r) for r in (p, q)]
            assert jacobi(x, p*q) == prod(-1 if v == r-1 else v for v, r in zip(local, (p, q)))

    # Complete local and product bounds, including the zero-frequency twist.
    transforms = 0
    for p, q, a in ((5, 7, 2), (7, 11, 2), (11, 13, 2)):
        n = p*q
        period = lcm(order(a, p), order(a, q))
        multipliers, divisor = shift_multipliers(n, a, (0, 1, -1, period))
        assert divisor is None and len(multipliers) == 3
        for size in range(1, 4):
            for sublist in combinations(multipliers, size):
                samples = [prod(jacobi(pow(a, s, n)*v - 1, n) for v in sublist)
                           for s in range(period)]
                spectrum = []
                for h in range(period):
                    total = sum(v * exp(1j*tau*h*s/period) for s, v in enumerate(samples))
                    assert abs(total) <= size**2 * sqrt(n) + 1e-8
                    spectrum.append(total)
                    transforms += 1
                # Check completion on a shifted interval at a non-grid frequency.
                alpha = sqrt(2) - 1
                interval = range(-3, 2*period-3)
                direct = sum(samples[s % period] * exp(1j*tau*alpha*s) for s in interval)
                kernels = [sum(exp(1j*tau*(alpha-h/period)*s) for s in interval)
                           for h in range(period)]
                completed = sum(weight*kernel for weight, kernel in zip(spectrum, kernels)) / period
                assert abs(completed-direct) < 1e-8
                assert sum(map(abs, kernels)) <= period*(5+2*log(2*period))
    assert shift_multipliers(77, 2, (0, 3))[1] == 7

    n, g = 91, 16  # 3 mod 4, and g has order three in both fields.
    inverse = pow(g, -1, n)
    assert jacobi(g-1, n) != 0
    for t in (-1, 0, 3):
        for s in (0, 1, 2, 4, 8, 16):
            assert jacobi(pow(g, s+t, n)-1, n) == -jacobi(pow(inverse, s+t, n)-1, n)

    for s in range(32):
        excess = scaled_marginal(47, 2, 128, 32, s) - 1
        assert triangle_sign(23, 32, s) == (excess > 0) - (excess < 0)

    for p, q, a in ((5, 7, 2), (47, 59, 2), (107, 167, 4)):
        n = p*q
        period = lcm(order(a, p), order(a, q))
        odd_order = period // (period & -period)
        width = 1 << odd_order.bit_length()
        grid = 1 << (n.bit_length() + 1)
        if n == 35:
            for s in range(width):
                excess = scaled_marginal(n, a, grid, width, s) - 1
                assert triangle_sign(odd_order, width, s) == (excess > 0) - (excess < 0)
        for base in (a, pow(a, grid//width, n)):
            raw, best, zeros, ties, divisor = audit_predictions(n, base, odd_order, (0, 1, -1))
            assert ties == (2 if width >= 4 else 0) and abs(raw) <= best
            local_orders = (order(base, p), order(base, q))
            assert zeros <= 3 * sum(Fraction(1, r) + Fraction(1, width) for r in local_orders)
            print(f"N={n}, g={base}, d={odd_order}, L={width}, split={divisor}, "
                  f"single correlation={raw}, best 3-feature correlation={best}, zero fraction={zeros}")
    print(f"Checked {transforms} complete Fourier coefficients and the exact local criteria.")


if __name__ == "__main__":
    check()
