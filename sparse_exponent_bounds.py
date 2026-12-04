"""When a sparse expansion of the signed-count distribution loses its peaks.

Take distinct uniform primes p,q in [X,2X], N=pq and b=bit_length(N).
Fix a base |a| >= 2 of polynomial bit length and a list of poly(b) exponents.
The list may depend on N. Require each difference between unequal exponents
to divide a nonzero value f(N) of one of poly(b) predetermined nonzero integer
polynomials, of polynomial degree and coefficient bit length. The polynomials
can be chosen separately for each bit length and base. Lists given directly
by polynomials are included: if two values coincide, combine the duplicate
positions. Constant polynomials also allow arbitrary exogenous b-bit choices.

Except on a proportion exp(-Omega(sqrt(b log b))) of the inputs, no two
unequal selected exponents give equal residues modulo either prime. We include
p or q dividing a in the exceptions. Consequently every half-wave score
on that sparse support equals the sum of the squared magnitudes of the
weights in every bin and shift, provided the weights and positions do not
depend on the bin or shift. Its normalized bin law is uniform. This concerns
the signed-count formula in four_phase_fourier.py restricted to the chosen
positions; the complete-register law uses all exponents. Arbitrary algorithms
that branch on the numerical modular residues can choose other supports.

For the usual Shor register Q >= N², uniform bins hit the nearest bins
to the true fractions j/r with probability at most r/Q <= 1/N, for
r=ord_N(a). The comparison concerns that particular useful event.

Proof. Put L=ln X, V=sqrt(L ln L), y=exp(V), R=floor(X^(1/3)).
For each p with ord_p(a)<=R, p divides the nonzero integer

    abs(a) * product_(1<=i<=R) abs(a^i-1).

Its log is O((R+1)^2 log(2|a|)). The same product catches p dividing a.
The prime number theorem and p>=X bound the exceptional fraction by
X^(-1/3) poly(b). For the remaining p the order exceeds R. If every
prime divisor of the order is <=y, then p-1 has a y-smooth divisor d>R.
Counting all integers p=1 mod d, for d<=2X there are <=3X/d possibilities.
To bound the reciprocal sum over these divisors, use Rankin's inequality
with t=(ln L)/(4V):

    sum_(d>R, d smooth) 1/d <= R^(-t) prod_(primes l<=y)(1-l^(-1+t))^(-1).

For t<=1/4 the higher powers in the logarithm of the product contribute
O(1). The first powers sum to at most y^t sum_(l<=y) 1/l =
O(L^(1/4) ln L) by the Mertens bound for reciprocals of primes. Meanwhile
t ln R=(1/12+o(1))V. Dividing the count by the number of primes costs
only O(ln X). Thus except for exp(-Omega(V)) of p there is a prime
l>y dividing ord_p(a). Choose one as a function of p and a only.
For background on Rankin's method see Hildebrand and Tenenbaum,
https://doi.org/10.5802/jtnb.101 .

Pool the polynomial families for the at most three possible bit lengths
in [X^2,4X^2]. The union of prime divisors of their contents (the gcd of
each polynomial's coefficients) has polynomial cardinality. For any such
prime l>y, p=1 mod l costs at most O(log(X)(1/l+1/X)) of the prime
choices for p. Discard these exceptions. Each remaining f is a nonzero
polynomial mod the chosen l. Since p=1 mod l, f(pq)=f(q) mod l. A degree D
polynomial has <=D roots, hence <=D(X/l+1) candidate integers q, even
before requiring primality. The conditional exceptional fraction, summed
over f, is poly(b)/y. For other q none of the f(N) is divisible by l.
Then ord_p(a) cannot divide a nonzero difference on the list. Interchange
p and q to finish. Negative exponents are harmless for unit bases.

The bound is uniform in a and in the displayed polynomial size bounds.
Independent random choices of the dictionary are allowed. A conventional
uniform unit a modulo N is allowed even if the dictionary depends on the
representative a: its conditional point masses are <=1/(X-1)^2, at most
five times those of an independent uniform representative in [1,4X^2] for
large X. Apply the fixed-base result under the independent law and use this
domination. The corner a=1 costs O(X^-2). Having polynomially many bases
with these marginals multiplies the bound by a polynomial.

Typical cost of the explicit interval search. Under the same balanced prime
model, now take a uniform unit a modulo N. Let E range over positive divisors
of nonzero values f(N) in a dictionary with the polynomial size, degree and
coefficient bounds above. This covers the default E=2^b as a constant
polynomial indexed by b, and the cyclotomic multipliers in sparse_vote_projection.py.
For every fixed epsilon in (0,1) and A>0, except with probability O(b^-A),
simultaneously for every such E and both primes p,q,

    ord_p(a^E) >= X^(1-epsilon),       ord_q(a^E) >= X^(1-epsilon).

Proof. Set y=b^K for a sufficiently large fixed K. There are poly(b) prime
divisors of the contents. The probability that any of those exceeding y
divides p-1 is poly(b)(1/y+1/X) by the progression count above. For the
remaining p and any prime l>y dividing p-1, all the f are nonzero
polynomials modulo l, and f(pq)=f(q) there. Count q by the root bound as
above and union over the <=b prime divisors l and the dictionary. The
probability is again poly(b)(1/y+1/X), hence O(b^-A) with this choice of K.
Outside these cases gcd(E,p-1) divides the entire y-smooth part of p-1.
The chance that this smooth part exceeds X^(epsilon/3) is exp(-Omega(b)):
sum over all y-smooth divisors d>X^(epsilon/3) up to 2X, using <=3X/d
integers p per divisor. In the same reciprocal-tail estimate as above,
take t=1/(2K) for K>=2. The logarithm of the Euler product is at most
O(b^(1/2) log b), whereas the logarithm of the tail factor is
-(epsilon/(6K)) ln X. This survives division by the number of primes.

For a uniform local unit the expected value of (p-1)/ord_p(a) is at most
tau(p-1), the divisor count: in a cyclic group there are phi(d) elements
of order d. Thus Markov's inequality and tau(p-1)=X^o(1) bound the
probability of a missing index greater than X^(epsilon/3) by
X^(-epsilon/3+o(1)). The remaining order of a^E is ord_p(a) divided by
gcd(E,ord_p(a)); it exceeds X^(1-epsilon) for large X. Repeat for q.
If the dictionary depends on the base representative, apply the domination
argument to the polynomial-divisor exclusions and use the original uniform
unit law for the missing-index estimate. Independent extra randomness can
be fixed first. Polynomially many trials are covered by increasing A.

Hence the explicit square-root block construction in interval_projection.py
typically builds at least N^(1/4-eta) coefficients for every fixed eta>0.
Indeed a first hit at j requires a stage of size at least a constant times
sqrt(j). This lower bound is for that construction and the stated multiplier
family. Arbitrary functions of the digits of N, or faster tests of whole
intervals, require different arguments.

For the actual default multiplier 2^b, the expected number of linear factors
built in a trial is Theta(sqrt(X)) = Theta(N^(1/4)) at this input size.
Here the expectation is over p,q and the uniform base. Write I=(p-1)/ord_p(a).
For each prime power h=l^k dividing p-1, the chance that h divides I
is exactly 1/h, by writing a as a uniform power of a generator. For h<=sqrt(X),
Brun--Titchmarsh on [X,2X] and the prime number theorem give
Pr_p[h divides p-1] <= C/phi(h). Thus the contribution of these h to
E log I is bounded by sum_h C log(l)/(h phi(h)), a convergent series.
The higher powers contribute <=log(2X)/sqrt(X) conditional on any p.
Similarly E log(2^v2(p-1)) is bounded, summing C/phi(2^k) for the smaller
powers; for the larger ones the total is O((log X)^2/sqrt(X)) by counting
integers in progressions. See Montgomery and Vaughan, Multiplicative Number
Theory I, Theorem 3.9 (Brun--Titchmarsh).
Since ord_p(a^(2^b)) >= (p-1)/(I * 2^v2(p-1)), the expected logarithmic
loss is bounded. Markov's inequality for the sum of the two nonnegative
logarithmic losses shows that, with any fixed confidence 1-delta, both
orders exceed c_delta X. This costs Omega_delta(sqrt(X)) explicit factors
on that event. The matching upper bound follows from j<=2X. This is a
bound on the number of explicit factors, independent of the cost of the
implementation's integer multiplier or of subsequent certificate conversion.
"""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

from sparse_vote_projection import half_wave_score


def order(base, prime):
    residue = 1
    for exponent in range(1, prime):
        residue = residue * base % prime
        if residue == 1:
            return exponent
    raise ValueError("base must be a unit modulo the supplied prime")


def check():
    # For both primes there is a prime divisor of the local order excluding
    # all six unequal differences in the explicitly N-dependent support.
    p, q, base = 47, 59, 2
    n = p * q
    support = [0, 1, n, n*n]
    for prime, large_factor in ((p, 23), (q, 29)):
        assert order(base, prime) % large_factor == 0
        assert all((v-u) % large_factor for u, v in combinations(support, 2))
        assert len({pow(base, x, prime) for x in support}) == len(support)
        assert all(half_wave_score(prime, base, support, 32, k, s) == len(support)
                   for k in range(32) for s in range(32))

    # A second reference check for the even simpler iid support. Two iid
    # uniform grid exponents coincide locally with this exact probability.
    grid = 256
    for prime in (7, 11, 17, 47):
        rates = []
        for a in range(1, prime):
            r = order(a, prime)
            for multiplier in (2, 12, prime+1):
                assert order(pow(a, multiplier, prime), prime) == r // gcd(r, multiplier)
            quotient, extra = divmod(grid, r)
            exact = Fraction(extra*(quotient+1)**2 + (r-extra)*quotient**2, grid**2)
            rates.append(exact)
            assert exact <= Fraction(1, r) + Fraction(1, grid)
        divisors = sum(1 + (d*d != prime-1) for d in range(1, isqrt(prime-1)+1)
                       if (prime-1) % d == 0)
        assert sum(rates) / (prime-1) <= Fraction(divisors, prime-1) + Fraction(1, grid)
    print("Verified the large-order-divisor certificate at N=2773 and the iid collision bounds.")


if __name__ == "__main__":
    check()
