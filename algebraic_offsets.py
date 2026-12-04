"""Input-dependent modular offsets constrained by a public algebraic family.

Let N=pq with p,q uniform distinct primes in [X,2X] and b=bit_length(N).
For each b, fix a family of nonconstant primitive irreducible integer
polynomials BEFORE choosing the primes. Its cardinality, degrees and
coefficient bit lengths are bounded by fixed polynomials in b. The family
may differ for each b; there are only O(1) possible b in the prime box.
After seeing N, choose any family member F and any c with F(c)=0 mod N.
The choices may depend on the entire input and may be different at every
width. No algorithm for computing such c is assumed. Then simultaneously:

* Unequal terminal gcd degrees at any width up to a fixed polynomial in b
  have probability at most X^(-1/5+o(1)).
* For any fixed eps in (0,1), unequal zero statuses of initial coefficients
  or leading K_j at m<=(1-eps) log_2 b have probability at most
  exp(-Omega_eps(b^eps/log b)).
* For fixed J, the bound for all initial coefficients and K_j with j<=J
  through m<=b^((1-eps)/J) is exp(-Omega_(eps,J)(b^eps)).

The underlying bounds and their elementary short-interval arguments are
in offset_density.py and power_sum_pivots.py. The points below justify
their uniform extension to algebraic offsets.

One common number field, independent local roots. Fix F, one complex root
alpha, and its leading coefficient A. For F of degree d, beta=A*alpha is
an algebraic integer since A^(d-1)F(T/A) is monic integral. The root
bound gives log max(2,|beta|,|A|)=poly(b) in every embedding. Discard
primes dividing A. Any root c of F modulo p defines a map Z[beta] -> F_p
sending beta to A*c. Lying over in K=Q(beta,zeta_m) extends this map to
the integers of K with values in the algebraic closure of F_p. This uses
irreducibility of F to identify the defining polynomial of beta. Apply it
independently at q with its own c modulo q. The cyclotomic grid reduces
bijectively as p,q>m. For each good p one must union over ALL choices of
reduction, since c can depend on q. There are at most D=[K:Q]<=dm such
maps into a fixed algebraic closure (sum of residue degrees <=D).

Leading minors. Clear A^t in each defect value at general positive t:

    V_z(t)=(beta+A*z)^t-beta^t-A^t z^t.

This rescales the jth determinant by A^(tj) and preserves zero status.
The roots of unity of K form a group of order w<=2D², since phi(w)<=D
and phi(w)>=sqrt(w/2). Fix t mod lcm(w,2m), a polynomially bounded
number of classes. As in power_sum_pivots.py, multiply K_j by m^j
and expand by Cauchy-Binet. The bases for a subset S and integer l are

    prod_{z in S}(beta+A*z) * beta^l * A^(j-|S|-l).

There are <=(m+1)2^m, or O_J((m+1)^J) for j<=J. Initial coefficients
use <=m+2 bases; clear m. Group equal bases and bases whose ratio is a
root of unity, move the torsion factor into the coefficient using the
fixed class, and discard zero terms. An empty sum vanishes identically in
both fields, for all local choices, even if the chosen roots differ.

The surviving coefficients are algebraic integers of logarithmic absolute
size O(m²+1) in every embedding by the integral Vandermonde weights. The
logarithmic size of each base is bounded by m poly(b). Omit prime divisors
of norms of nonzero bases, coefficients and lambda_i^h-lambda_j^h for
distinct retained bases and 1<=h<=T=floor(X^(1/4)). The comparisons are
nonzero by torsion grouping. Summing logs of absolute norms over all pairs,
statistics, widths, families and classes costs poly(b)(T+1)^2. This excludes
at most an X^(-1/2+o(1)) fraction of the primes. The reductions of distinct
base ratios now have order >T. Fix p, its reduction map, and the residue
class of q. The terms at t=pq are powers of lambda_i^p raised to q;
Frobenius preserves the required orders. Apply the short-interval bound
of power_sum_pivots.py to each specialization, union over the polynomially
many choices (including the reduction maps), and exchange p,q. Its term
counts and hence the two asserted leading-minor error exponents persist.

Terminal degree. Away from alpha=0, put U=alpha/z and V=1+U at each grid
point. If V=0, or if U and V are both roots of unity, this is a structural
root at N: in the latter case |U|=|1+U|=1 forces U primitive cubic and
V=-U², and N is coprime to 6. Apart from these cases one of U,V is
nontorsion. Write it as C/E using algebraic integers with embedding
log sizes poly(b), using A and z to clear denominators. Exclude primes
dividing relevant nonzero base or denominator norms and norms of C^h-E^h
for h<=floor(X^(2/5)). The total log norm is poly(b)X^(4/5), giving
an exceptional fraction X^(-1/5+o(1)). On the remaining primes the
coordinatewise multiplicative orbit of (U,V) has order >floor(X^(2/5)).
At p the root condition at t=pq is V^q=1+U^q, by Frobenius. The Sidon
argument of offset_density.py now bounds accidental root probabilities
by O(log X * (X^(-1/5)+X^(-1/2))) per specialization. Union as above.
Structural roots have the same count for either reduction; each is
simple in Y^m-1. If alpha=0 the entire defect is zero in both fields.

Applications. An irreducible quadratic can have independent modular
square-root choices at p,q. For a reducible F, first factor it over Q:
if some irreducible factor gives gcd(F_i(c),N) strictly between 1 and N,
this computation exhibits a divisor. Otherwise F(c)=0 mod N implies some
component vanishes at both primes, and that component supplies the common
model. Genuinely variable offsets include rational values u/v mod N, or
floor(P(N)/v) for polynomial P and public positive v, where the latter
reduces to (P(0)-(P(N) mod v))/v. A family-size bound on the possible
rational values is needed; a bound on their bit lengths alone is insufficient.

An exact identity for modular roots of unity. Let u^m=1 mod N and allow
arbitrary c. Substituting X/u gives B_t(uc,X)=u^t B_t(c,X/u). The ith
folded coefficient scales by u^(t-i); the leading Hankel determinant K_j
scales by u^(j(t+j)) by row and column scaling, since its (g,h) entry is
the coefficient at -1-g-h mod m. Therefore the gcds of all these values
with N are identical for c and uc, regardless of local orders of u.
"""

from itertools import product
from math import comb

from binomial_projection import folded_defect
from hankel_projection import hankel, integer_determinant


def check():
    # F(T)=2T²-3; beta=2T satisfies beta²=6 in the common algebraic model.
    p, q = 5, 19
    n = p*q
    local_roots = [[z for z in range(prime) if (z*z-6) % prime == 0]
                   for prime in (p, q)]
    assert all(len(options) == 2 for options in local_roots)
    root_checks = 0
    for beta_p, beta_q in product(*local_roots):
        beta = beta_p + p*((beta_q-beta_p)*pow(p, -1, q) % q)
        c = beta*pow(2, -1, n) % n
        assert (2*c*c-3) % n == 0
        for m in (1, 3, 5, 8):
            # Pair (u,v) represents u+v*beta before either local reduction.
            symbolic = [[0, 0] for _ in range(m)]
            for i in range(1, n):
                exponent = n-i
                symbolic[i % m][exponent % 2] += comb(n, i)*2**i*6**(exponent//2)
            actual = folded_defect(n, m, c)
            for prime, beta_local in ((p,beta_p), (q,beta_q)):
                reduced = [(u+v*beta_local) % prime for u,v in symbolic]
                assert reduced == [pow(2,n,prime)*x % prime for x in actual]
                for j in range(1,m+1):
                    before = integer_determinant(hankel(actual,j))
                    after = integer_determinant(hankel(reduced,j))
                    assert (after - pow(2,n*j,prime)*before) % prime == 0
                    root_checks += 1

    symmetry_checks = 0
    for n,m in ((65,4),(91,3),(133,6)):
        for u in range(n):
            if pow(u,m,n) != 1:
                continue
            for c in (1,2,5):
                before, after = folded_defect(n,m,c), folded_defect(n,m,c*u)
                assert after == [value*pow(u,n-i,n) % n for i,value in enumerate(before)]
                for j in range(1,m+1):
                    base = integer_determinant(hankel(before,j))
                    changed = integer_determinant(hankel(after,j))
                    assert (changed - pow(u,j*(n+j),n)*base) % n == 0
                    symmetry_checks += 1
    print(f"Verified {root_checks} independently specialized algebraic determinants "
          f"and {symmetry_checks} modular-root symmetries.")


if __name__ == "__main__":
    check()
