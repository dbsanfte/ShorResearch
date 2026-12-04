"""Uniform-offset gcds and Euclidean degree drops for the folded binomial defect.

Claim. Draw distinct primes p and q uniformly from [X, 2X], and let N = pq.
At each width m <= M, let c be uniform among units modulo N conditional on N.
The offsets at different widths may be the same or dependent. For
F(c,Y) = (c+Y)^N - c^N - Y^N, the probability that either local field has
positive deg gcd(F(c,Y), Y^m-1) at any of these widths is

    O(M^(5/2) X^(-1/2+o(1))).

In particular this bounds the probability that the two terminal degrees
differ. For M polynomial in the bit length n of N, n = 2 log_2 X + O(1),
and this probability is at most 2^(-n/4+o(n)). This is an average over
inputs and offsets. Intermediate Euclidean pivots are outside the claim.

Proof. Fix p and a width m before drawing q. The at most m distinct roots
z of Y^m-1 in an algebraic closure of F_p are independent of q. At such
a root the Frobenius identity gives

    F(c,z) = ((c+z)^q - c^q - z^q)^p.

Put A=c/z and B=1+A. The vanishing condition is B^q = 1+A^q. Uniformity
of the CRT offset makes c mod p uniform in F_p^* for each possible q.
The exception B=0 costs at most 1/(p-1) for this z. Otherwise (A,B)
generates a finite cyclic subgroup of order R in the coordinatewise
multiplicative group.

The line {(u,u+1): u(u+1) != 0} is multiplicatively Sidon. A nonidentity
ratio (a,b) of two line points determines the denominator (u,u+1):
(a-b)u=b-1 and a!=b. In any interval of L <= R consecutive exponents,
all orbit points are distinct. Every positive difference between a pair
of hits is unique: equal differences give equal ratios, hence identical
ordered pairs of points and therefore identical exponents. Thus H hits
satisfy H(H-1)/2 <= L-1. In the interval [X,2X] there are consequently
O(X/sqrt(R)+sqrt(X)) hits. For R<=X+1 split into blocks of length R and
a final remainder; for larger R apply the pair bound to the whole interval.

Because z^m=1, R >= ord(A^m) = ord(c^m) >= ord(c)/m. In the cyclic group
F_p^*, exactly phi(d) elements have order d for each divisor d of p-1.
Writing tau for the divisor-counting function, we get

    E_c[ord(c)^(-1/2)] <= tau(p-1)/sqrt(p-1),

by summing phi(d)/sqrt(d) <= sqrt(p-1). The prime number theorem gives
Theta(X/log X) choices for q after excluding p. Bounding the prime hits
by all integer hits and dividing by this denominator costs O(log X).
Thus the probability for one root is O(sqrt(m) X^(-1/2+o(1))), using the
standard divisor bound tau(p-1)=X^o(1). Union-bound over the roots and all
widths, then exchange p and q. This does not require independence between
widths, or that a width selected after seeing N is independent of N.

All small integer offsets, even without randomization. Let C and M be
polynomially bounded in the bit length b=2 log_2 X+O(1). On the same
balanced random semiprimes the probability that *there exists* |c|<=C
and m<=M with unequal terminal gcd degrees is at most X^(-1/5+o(1)).
This controls adaptive selection within this box. It does not bound
intermediate pivots for such offsets.

Proof. For every nonzero integer c in the box and complex m-th root z,
put A=c/z, B=1+A in the cyclotomic field Q(z). Both are algebraic integers.
If B=0, A=-1 and the defect vanishes at z for every odd exponent. If
both A and B are roots of unity, then |A|=|1+A|=1, so |c|=1 and A is
a primitive cube root of unity. For all q coprime to 6, B=-A^2 implies
B^q=1+A^q. These roots persist modulo every prime p>3. The offset c=0
has zero defect in both fields.

For every remaining pair choose a nontorsion U among A,B. Omit primes
dividing the absolute norms of AB or of U^k-1 for some k<=D=floor(X^(2/5)).
All these norms are nonzero integers. The field degree is <=m, and every
complex conjugate of U has absolute value <=C+1. Thus the total log of the
absolute norms for one pair is O(m(D+1)^2 log(C+2)). There are O(C M^2)
pairs. Each omitted prime in [X,2X] contributes at least log X, so the
prime number theorem bounds the omitted fraction by X^(-1/5+o(1)).
Omitting a rational prime covers every prime of Q(z) above it.

For each remaining p>m, reduction of the m-th roots into an algebraic
closure of F_p is a bijection: the polynomial Y^m-1 is separable and
its complex roots reduce to distinct roots there. For every nonstructural
pair the reduced A,B are nonzero and their joint orbit has order >D.
The short-interval Sidon estimate above bounds the chance of an extra root,
over q, by O(log(X)*(D^(-1/2)+X^(-1/2))). Union over all pairs and then
exchange p and q, preserving the bound X^(-1/5+o(1)). When there are no
extra roots, the terminal degrees agree: each counts the same structural
roots, with multiplicity one in Y^m-1.

Intermediate-pivot theorem at smaller widths. In the same input and offset
model, write b for bitlength(N). Fix 0 < eta < 1. For all sufficiently large
X and widths 1 <= m <= M <= floor(log_4((1-eta) log_2 b)), the probability
of finding a factor in any initial folded coefficient or any leading pivot of
ordinary polynomial Euclid is at most exp(-Omega_eta(b^eta)). Polynomially
many repetitions at uniform unit offsets obey the same asymptotic bound.
This is an average-case statement for this particular test. The numerical
verification below concerns only width one.

1. Detecting a degree drop. Work over F_p, where p>m. Let f=Y^m-1 and let
g be F reduced by f. Define L(P) as the coefficient of Y^(-1) in P*g/f
expanded at infinity. Set K_j=det(L(Y^(i+k))) for 0<=i,k<j, 1<=j<=m.
A first skipped degree in Euclid forces one K_j=0. Indeed, write a remainder
as r=v*g modulo f, with t=deg v=m-deg(previous remainder). This degree
formula follows from v=1 for the initial g and from the Euclidean quotient
degree at each subsequent division. If the new degree skips a step,
deg r <= m-t-2 (including r=0 before reaching a constant). Then
L(Y^i v)=0 for 0<=i<=t, because deg(Y^i r)<=m-2. The nonzero coefficient
vector of v is in the kernel of the matrix for K_(t+1). Thus if every K_j
is nonzero in both fields, both Euclidean degree sequences visit every
degree and all leading pivots over Z/N are units.

2. An exponential sum in the other prime. Partial fractions give
L(Y^h)=sum_z z^h F(c,z)/f'(z) over the distinct m-th roots z. By
Cauchy-Binet, K_j sums over size-j subsets of roots the products of
F(c,z)/f'(z) times their squared Vandermonde determinants. For fixed
q modulo m, each F(c,z)=(c+z^p)^q-c^q-z^(pq) has three terms, with the
last term constant in that residue class. Expanding and grouping gives
sum_i a_i lambda_i(c)^q with at most binom(m,j)*3^j <= 4^m terms. The
distinct lambda_i are monic polynomials of degree <=j, including possibly
1. Group identical bases and discard zero coefficients in characteristic p.
For each subset S the base product_{z in S}(c+z^p) occurs exactly once:
all j of its distinct nonzero-labeled linear factors must have been chosen.
Its coefficient survives since z -> z^p permutes the roots, the Vandermonde
is nonzero, and each f'(z) is a unit. For initial coefficient i the same
argument uses sum_z z^(-i) F(c,z)/m. Every base c+z^p survives, and there
are at most m+2 terms.

3. Bounding zeros. Write s=4^m and T=floor(X^(1/4)). Outside at most
m*s + m*binom(s,2)*T*(T+1)/2 exceptional c's all bases are nonzero
and all distinct base ratios have multiplicative order >T. Indeed, for
distinct monic lambda,mu the polynomial lambda^d-mu^d is nonzero (their
ratio is nonconstant), of degree <=md, for all 1<=d<=T. Count roots
even in the algebraic closure. This bound applies separately to each choice
of statistic and residue class q mod m.

On a block of length U<=T an exponential sum with l>=2 surviving terms
has at most 4*U^(1-e_l) zeros, e_l=2^(2-l). Two terms have at most one
zero by the order bound; one term has none. For l>=3, each pair of zeros
at distance h gives a zero of S(k+h)-beta_l^h*S(k), where beta_l is the last
base evaluated at c. Exactly l-1 terms survive because 0<h<T. Summing over
the possible positive h gives Z*(Z-1) <= 2*U*4*U^(1-e_(l-1)) for Z zeros.
When Z>=2 this yields the claimed bound, with the same constant 4.

4. Averaging. For each residue class q mod m use its own sum and bound its
zero count on the entire integer interval [X,2X] by splitting into T-blocks.
Among the Theta(X/log X) permissible primes this costs O(log X)*T^(-e_s),
in addition to the exceptional offset fraction. Union over residue classes,
the <=2m statistics, all widths and both primes. With S=4^M the total is

    O(M^4 S^2 (T+1)^2/X + M^3 log(X) T^(-2^(2-S))).

Here b=2 log_2 X+O(1) throughout the interval (an upper endpoint for b
can be used when bounding M uniformly). Since 2^S<=b^(1-eta), the
second exponent in T supplies exp(-Omega(b^eta)); the first term decays
exponentially in b up to polynomial factors. Nothing here implies a bound
on intermediate pivots at widths polynomial in b.

All small offsets and all intermediate degrees. Fix A >= 0. For uniformly
drawn distinct primes p,q in [X,2X], put N=pq and b=bitlength(N). Except
with probability exp(-Omega_A(sqrt(b))), simultaneously for every integer
|c| <= b^A and every 1 <= m <= floor(log_4((log_2 b)/2)), the two fields
give the same zero pattern of initial folded coefficients and the same
ordinary Euclidean remainder degrees, including the terminal degree. Hence
choosing parameters adaptively within this box does not expose a proper
factor through an initial coefficient or a leading Euclidean pivot. This
assertion permits structural zeros on both sides.

1. A common expression before reduction. In Q(zeta_m) form the folded
polynomial for a positive *integer* exponent t, without using either prime.
Fix h=t mod 2m. Each initial coefficient or moment determinant K_j above,
multiplied by m or by m^j respectively, is an exponential sum

    sum_i beta_i(h) lambda_i^t.

Indeed, the same Fourier coefficient or Cauchy-Binet expansion applies over
the cyclotomic field. Replace z^t by z^h. The bases are products of at
most m factors of the form c+z or c, or the empty product 1. Drop zero
bases, since t>0. Group bases whose ratio is a root of unity, keeping a
representative from the original list. All roots of unity in Q(zeta_m)
have order dividing 2m, so each torsion ratio contributes just its h-th
power to the coefficient. Drop zero grouped coefficients. There are at
most S=4^m surviving terms. If none survive, the original integer
statistic vanishes for *every* positive t in this residue class. In
particular its vanishing at t=pq agrees in both characteristics. Otherwise
all surviving base ratios between different terms are nontorsion.

2. Good reduction for all the expressions at once. Every surviving beta
is an algebraic integer. After clearing m^j the Cauchy-Binet weights are
products of roots of unity and squared Vandermonde determinants. In every
complex embedding each Vandermonde factor is a product of at most m(m-1)/2
differences of unit roots, all of magnitude at most 2. Summing at most
4^m terms therefore gives log max(2,|beta|)=O(m^2+1). The same bound
holds for the simpler initial coefficients. For every embedding,
|lambda_i| <= (|c|+1)^m (with the usual empty-product convention).

Put T=floor(X^(1/4)). Exclude rational primes dividing m or an absolute
norm of a nonzero beta, a nonzero retained base, or
lambda_i^k-lambda_j^k for distinct retained bases and 1 <= k <= T.
These differences are nonzero by construction. Their log magnitudes
above 1 in any embedding are O(1+mk log(|c|+2)); the field degree is at
most m. Over all |c| <= b^A, allowed m, h, statistics, and pairs of
terms, the sum of log absolute norms is at most poly_A(b)(T+1)^2. Here
4^m <= (log_2 b)/2, so even the number of pairs is polynomial in b.
Uniform upper endpoints for b can be used across [X,2X]. Each excluded
prime in that interval costs at least log X from this sum. By the prime
number theorem their fraction is X^(-1/2+o(1)). For every other prime
p all these assertions hold at every prime ideal over p: the retained
terms stay nonzero and distinct base ratios have order greater than T.

3. Specializing the other prime. Fix a good p, statistic, offset, width,
and residue class of q modulo 2m. This fixes h=pq mod 2m. The nonempty
sum at t=pq, reduced in characteristic p, has bases lambda_i^p and
coefficients beta_i(h). Frobenius preserves multiplicative orders, so the
short-interval zero bound in part 3 of the preceding theorem applies.
It bounds roots on the whole interval, which also bounds roots in the
chosen class; divide by the total number of primes, not the number in a
particular class. A one-term sum has no zero. With S=4^M the probability
of any extra zero in either field, after summing over all the parameters
and both choices of first prime, is therefore at most

    X^(-1/2+o(1)) + poly_A(b) log(X) T^(-2^(2-S)).

Since 2^S <= sqrt(b), this is exp(-Omega_A(sqrt(b))). At c=0 the actual
folded defect is identically zero, which also gives identical signatures.
No assertion here concerns the time needed to determine the structural
zeros or to perform the exclusions; these are used only in the proof.

4. Matching normal indices suffices even in the presence of zeros. The
normal-index correspondence says that the j>0 with K_j != 0 are precisely
m-deg(r) for the nonzero Euclidean remainders r after f (starting with g).
Gragg and Gutknecht give the continued-fraction formulation in "Stable
Look-Ahead Versions of the Euclidean and Chebyshev Algorithms":
https://people.math.ethz.ch/~mhg/pub/mhg-published/60-GraGut94-ISNM119.pdf
Here is the finite-field argument. K_j is singular iff some nonzero v of
degree <j has r=v*g mod f of degree <m-j (zero allowed). This follows by
successive vanishing of the first j Laurent coefficients of r/f. Write
the Euclidean remainders as r_i=u_i*f+v_i*g. The consecutive coefficient
pairs have unit determinant, hence gcd(u_i,v_i)=1, and
deg v_i=m-deg(previous remainder). If j=m-deg r_i, such a putative v
would give deg(v*r_i-v_i*r)<m. This difference is divisible by f, so
it vanishes. Writing r=u*f+v*g yields v*u_i=v_i*u. Thus (u,v) is a
polynomial multiple of (u_i,v_i), contradicting deg r<deg r_i, since
v is nonzero. For j strictly between adjacent normal indices, v_i from
the remainder at the upper index witnesses singularity. Beyond the last
index take v=f/gcd(f,g); it has degree below j and residue zero. If g=0
all K_j vanish. This proves the stated equivalence and hence agreement
of the entire degree profiles.
"""

from fractions import Fraction
from math import gcd, isqrt


def is_prime(value):
    return value >= 2 and all(
        value % divisor for divisor in range(2, isqrt(value) + 1)
    )


def local_unit_rate(prime, exponent):
    """Fraction of nonzero c satisfying (c+1)^exponent = c^exponent + 1."""
    hits = sum(
        (pow(c + 1, exponent, prime) - pow(c, exponent, prime) - 1) % prime == 0
        for c in range(1, prime)
    )
    return Fraction(hits, prime - 1)


def unit_split_rate(p, q):
    """Exact width-one split probability by independence of the CRT residues."""
    left = local_unit_rate(p, q)
    right = local_unit_rate(q, p)
    return left * (1 - right) + right * (1 - left)


def direct_unit_split_rate(p, q):
    """Check the local calculation by enumerating units modulo the product."""
    n = p * q
    hits = 0
    for c in range(1, n):
        if gcd(c, n) == 1:
            defect = pow(c + 1, n, n) - pow(c, n, n) - 1
            hits += 1 < gcd(defect, n) < n
    return Fraction(hits, (p - 1) * (q - 1))


def check():
    for bound in (30, 100, 300):
        primes = [p for p in range(bound, 2 * bound + 1) if is_prime(p)]
        total = Fraction(0)
        pairs = 0
        for index, p in enumerate(primes):
            for q in primes[index + 1:]:
                rate = unit_split_rate(p, q)
                if bound == 30:
                    assert rate == direct_unit_split_rate(p, q)
                total += rate
                pairs += 1
        mean = total / pairs
        print(f"[{bound}, {2*bound}]  {pairs} prime pairs  "
              f"mean width-one split rate {float(mean):.8%}")


if __name__ == "__main__":
    check()
