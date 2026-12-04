"""Average bounds on the leading Hankel minors of the folded binomial defect.

Let p,q be uniformly sampled distinct primes in [X,2X], N=pq and
b=bitlength(N)=2 log_2 X+O(1). For a width m and offset c put
f=Y^m-1, g=((c+Y)^N-c^N-Y^N) mod f. Write K_j for the j by j leading
Hankel determinant of the Laurent moments of g/f at infinity (1 <= j <= m).
The nonzero K_j in a field are precisely the indices m-deg(r) of its
nonzero Euclidean remainders after f, beginning with g. The correspondence
and its proof, including structural zeros, are in offset_density.py.

Theorem. Fix 0<epsilon<1. The following ranges have the stated bounds
on the probability that a statistic has a different zero status modulo
p and modulo q. Each line controls all the indicated statistics at once.

* All initial coefficients and all K_j throughout m <= (1-epsilon) log_2 b:
  probability exp(-Omega_epsilon(b^epsilon/log b)).
* All initial coefficients and K_1,...,K_min(J,m) for a fixed J >= 1
  throughout m <= b^((1-epsilon)/J):
  probability exp(-Omega_(epsilon,J)(b^epsilon)).
  In particular all initial coefficients alone have this bound up to
  m <= b^(1-epsilon).

Both conclusions apply (i) to one uniform unit offset conditional on N
at each width, including polynomially many such trials, and (ii) to the
whole integer box |c| <= b^A at once for each fixed A>=0. In (i) every
listed statistic is in fact nonzero in both fields outside the stated
exception. In (ii) structural zeros may occur in both fields. Thus for
fixed J the second assertion concerns the degree cutoff m-J. A shared
degree skip can move an actual Euclidean step past this cutoff.

Proof of the term count. Let z run through the m-th roots of unity. We
may take p>m. For an exponent t write F_t(c,z)=(c+z)^t-c^t-z^t. The i-th
initial coefficient is sum_z z^(-i) F_t(c,z)/m. The (a,k) Hankel entry
is sum_z z^(a+k) F_t(c,z)/f'(z), by partial fractions. Cauchy-Binet gives

    K_j = sum_{|U|=j} Vandermonde(U)^2 prod_{z in U} F_t(c,z)/f'(z).

Fix h=t mod m, so z^t=z^h. For each U, partition its labels into
disjoint S,D,E according as we pick (c+z)^t, -c^t, or -z^h. That term's
base and coefficient, in addition to the Vandermonde and derivative
weight, are

    lambda_(S,l)(c)=c^l prod_{z in S}(c+z),     l=|D|,
    (-1)^(j-|S|) prod_{z in E} z^h.

For each S of size u<=j, there are at most j-u+1 choices of l. Thus the
number of grouped bases is at most

    B(m,j) = sum_{u=0}^j (j-u+1) binom(m,u) <= (m+1)2^m.

For fixed J and j<=J it is O_J((m+1)^J). Each initial coefficient has
at most m+2 bases, namely c+z for every z, and c,1. Distinct pairs (S,l)
give distinct monic polynomials in indeterminate c by unique factorization:
the m nonzero roots z are distinct and each (c+z) has its own root.
For |S|=j, the base with l=0 occurs only from U=S, with a nonzero weight.
Thus at least one grouped coefficient survives in every characteristic
p>m before specializing c. For an initial coefficient every c+z survives.

Uniform units. Fix p, one statistic and a class q mod m. For t=pq in
characteristic p replace (c+z)^t by (c+z^p)^q and c^t by c^q, using
c^p=c. The fixed residue of pq mod m handles z^t. The same count and
noncancellation hold, since z -> z^p permutes the labels. Let S bound the
number of bases throughout the chosen range (use S>=2) and T=floor(X^(1/4)).
Discarding identically zero weights, exclude the specializations c where
a base vanishes or lambda_i(c)^d=lambda_k(c)^d for i!=k, 1<=d<=T.
Each difference is a nonzero polynomial, since distinct monic bases have
nonconstant ratio. Its degree is at most md. There are consequently at
most mS+m binom(S,2)T(T+1)/2 exceptional c, even over the algebraic
closure. In F_p^* this gives probability poly(b)(T+1)^2/X. The CRT
marginal c mod p is uniform independently of q after p is fixed.

Small integer offsets. Work instead over Q(zeta_m) with t a general
positive integer and h=t mod 2m. Clear the harmless denominator m or
m^j. Now fix the integer c and discard zero bases. Group bases differing
by any root of unity, using (omega*lambda)^t=omega^h lambda^t, since
all roots of unity here have order dividing 2m. Discard zero grouped
coefficients. An empty sum is a common structural zero for the entire
h-class. Otherwise the remaining bases are nonzero algebraic integers
with pairwise nontorsion ratios. All cleared coefficients are integral
since m/f'(z)=z. In each embedding their absolute values are <=4^m
times 2^(m(m-1)), by the original ungrouped expansion (at most 4^m
terms), the Vandermonde product, and |omega|=1. Bases have absolute
value <=(|c|+1)^m. Exclude prime divisors of norms of nonzero bases,
retained coefficients, and all lambda_i^d-lambda_k^d for 1<=d<=T.
Each such difference is nonzero, with log absolute norm at most
m(log 2+md log(|c|+2)). The width, offset bound, term count and numbers
of classes and statistics are polynomially bounded in b. The sum of the log norms
across all boxes is at most poly(b)(T+1)^2. An excluded prime costs
at least log X. The prime number theorem therefore bounds its probability
by poly(b)(T+1)^2/X. At good p, fixing q mod 2m fixes h=pq mod 2m.
After reduction every nonempty expression at t=pq has bases lambda_i^p
raised to q. Frobenius preserves their ratio orders, all greater than T.

The short-interval step. On an interval of H consecutive integers assume
that every pairwise base ratio has order greater than T, where H,T>=2.
For a nonzero sum with s>=2 nonzero terms we show the zero count is at most

    2(s-1) H (1/H + 1/T)^(1/(s-1)).

Use the nonsingular-tuple argument of Banks, Friedlander, Konyagin &
Shparlinski, Lemma 6, Incomplete exponential sums and Diffie-Hellman
triples (2006), p. 198, https://doi.org/10.1017/S0305004105008947 .
We give the argument because the factor linear in s matters here.
Let B_l be the maximum zero count for a sum supported on any nonempty
subset of at most l bases from the given set, with arbitrary nonzero
coefficients on that support. B_1=0. Consider l>=2 terms with actual
zero count Z; enumerate these bases as theta_1,...,theta_l. At each zero
k form the vector v(k)=(theta_i^k)_(1<=i<l). A proper linear subspace
of this (l-1)-dimensional vector space lies in a nonzero linear form's
kernel. At most B_(l-1) times in the interval can give vectors there,
because the linear form is a nonempty sum on at most l-1 bases. Starting
with the zero subspace and successively choosing independent vectors,
there are >= max(0,Z-B_(l-1))^(l-1) ordered independent (l-1)-tuples
of zero times.

For such a tuple (k_1,...,k_(l-1)) fix x=k_(l-1), write d_i=k_i-x
and regard d_1,...,d_(l-2) alone as fixed data. There are at most
(2H)^(l-2) difference patterns, since d_(l-1)=0. The original zero
equations at k_i, divided by theta_l^x, form a linear system in the
l-1 unknowns (theta_j/theta_l)^x, j<l. Its matrix entries are
a_j theta_j^d_i (a_j are the original nonzero coefficients), its
right side is -a_l theta_l^d_i, and its matrix is invertible: rescaling
its columns recovers the independent vectors' matrix. Hence a difference
pattern specifies at most one value of (theta_1/theta_l)^x. Its order
exceeds T, so at most 1+H/T choices for x are possible, and these
determine all other k_i. Comparing the two counts gives

    B_l <= B_(l-1) + ((2H)^(l-2) (1+H/T))^(1/(l-1)).

This includes sums of fewer than l terms by monotonicity. Divide by H;
the increment is <=2(1/H+1/T)^(1/(l-1)). Since 1/H+1/T<=1, summing
for l=2,...,s yields the advertised bound. A one-term sum has no zeros.

Final union bound. Apply the estimate on the entire interval
[X,2X] separately to the expression for each residue class of q. This
upper bounds the prime hits in that class. Divide by the Theta(X/log X)
prime choices for q among *all* classes. Sum over classes, tested
statistics, widths and offsets or trials as applicable, and exchange
p and q. Taking uniform upper endpoints for b throughout the sampling
interval only changes constants. For H=X+O(1), the probability is at most

    poly(b) ((T+1)^2/X + S exp(-log(X)/(6S))).

Indeed 1/H+1/T <= X^(-1/6) for large X. The all-index range has
S=O(b^(1-epsilon) log b), and the fixed-J range has S=O_J(b^(1-epsilon)).
Substitution proves both bounds. More generally S=O(b/(log b)^(1+delta))
for fixed delta>0 gives exp(-Omega((log b)^(1+delta))). This applies to
all indices at m <= log_2 b - (2+delta) log_2(log b), or to j<=J at
m <= (b/(log b)^(1+delta))^(1/J).
Common structural zeros are handled by the normal-index correspondence.
This argument leaves middle minors at m=b^delta, fixed delta>0, open:
each of the binom(m,j) size-j subsets has its own surviving formal
base. For j around m/2 this alone is exponential in m. The short-interval
bound loses its saving when the support is this large. This counts formal
bases and gives no impossibility result for a different analysis.

The executable checks compare the grouped sums with independently computed
Laurent determinants for small split fields, including at degenerate
offsets. They test the algebraic identities used by the proof.
"""

from itertools import combinations, product
from math import comb, gcd, prod

from hankel_projection import hankel, integer_determinant


def grouped_weights(roots, size, residue, prime):
    """Cauchy-Binet coefficients keyed by (shift labels, number of c factors)."""
    width = len(roots)
    weights = {}
    for labels in combinations(roots, size):
        weight = prod((v - u) ** 2 for u, v in combinations(labels, 2))
        weight *= prod(labels) * pow(width, -size, prime)
        for choices in product(range(3), repeat=size):
            shifted = tuple(z for z, choice in zip(labels, choices) if choice == 0)
            key = shifted, choices.count(1)
            sign = (-1) ** (size - len(shifted))
            constants = prod(pow(z, residue, prime)
                             for z, choice in zip(labels, choices) if choice == 2)
            weights[key] = (weights.get(key, 0) + weight * sign * constants) % prime
    return weights


def check_zero_count_recurrence():
    """Calculate the worst case over every coefficient choice in one field."""
    prime, generator = 97, 5
    assert len({pow(generator, k, prime) for k in range(prime - 1)}) == prime - 1
    exponents = (0, 5, 25, 31)
    orders = [(prime - 1) // gcd(j - i, prime - 1)
              for i, j in combinations(exponents, 2)]
    length = 75
    largest = 0
    worst = [largest]
    for size in range(2, len(exponents) + 1):
        previous = largest
        for support in combinations(exponents, size):
            # Scale the first coefficient to 1. At each time, the other
            # prescribed coefficients force a unique last coefficient.
            rows = [
                tuple(-pow(generator, (i - support[-1]) * k, prime) % prime
                      for i in support[:-1])
                for k in range(9, 9 + length)
            ]
            for free in product(range(1, prime), repeat=size - 2):
                coefficients = (1, *free)
                counts = [0] * prime
                for row in rows:
                    value = sum(a * x for a, x in zip(coefficients, row)) % prime
                    counts[value] += 1
                largest = max(largest, max(counts[1:]))
        completions = 1 + (length - 1) // min(orders)
        assert (largest - previous) ** (size - 1) <= (2 * length) ** (size - 2) * completions
        worst.append(largest)
    print(f"Exact maximum zero counts at support sizes 1 through 4: {worst}.")


def check():
    determinant_count = 0
    coefficient_count = 0
    for width in range(1, 9):
        prime = 421 if width <= 7 else 241
        roots = [z for z in range(1, prime) if pow(z, width, prime) == 1]
        assert len(roots) == width
        for residue in sorted({0, 1 % width, width - 1}):
            exponents = (residue + width, residue + 3 * width)
            offsets = sorted({0, 1, -1, 2, 7, -roots[-1]})
            cases = []
            for exponent, c in product(exponents, offsets):
                folded = [0] * width
                for k in range(1, exponent):
                    folded[k % width] += comb(exponent, k) * c ** (exponent - k)
                folded = [v % prime for v in folded]
                for i, value in enumerate(folded):
                    weighted = sum(pow(z, -i, prime) *
                                   (pow(c + z, exponent, prime)
                                    - pow(c, exponent, prime) - pow(z, residue, prime))
                                   for z in roots)
                    assert (weighted * pow(width, -1, prime)) % prime == value
                    coefficient_count += 1
                cases.append((exponent, c, folded))
            for size in range(1, width + 1):
                weights = grouped_weights(roots, size, residue, prime)
                bound = sum((size - u + 1) * comb(width, u) for u in range(size + 1))
                assert len(weights) == bound <= (width + 1) * 2 ** width
                assert all(weights[labels, 0] for labels in combinations(roots, size))
                for exponent, c, folded in cases:
                    value = 0
                    for (labels, ell), weight in weights.items():
                        base = c ** ell * prod(c + z for z in labels)
                        value += weight * pow(base, exponent, prime)
                    expected = integer_determinant(hankel(folded, size)) % prime
                    assert value % prime == expected
                    determinant_count += 1
    print(f"Verified {determinant_count} grouped determinants and "
          f"{coefficient_count} Fourier coefficients at widths 1 through 8.")


if __name__ == "__main__":
    check()
    check_zero_count_recurrence()
