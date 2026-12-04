"""The last Hankel pivots for the folded defect at c=1.

Use the sampling model of power_sum_pivots.py: p,q are distinct uniform
primes in [X,2X], N=pq, b=bit_length(N). In each field fold
B(Y)=(1+Y)^N-1-Y^N modulo Y^m-1. Write K_j for the j-by-j leading Laurent
moment determinant as in hankel_projection.py; K_0=1. Fix 0<eps<1. For all
sufficiently large X the following zero statuses agree in the two fields
simultaneously, except with probability exp(-Omega_eps(b^eps)):

* All K_j for 1<=m<=(2/log_2(3))*(1-eps)*log_2 b.
* K_(m-1) for 2<=m<=2*(1-eps)*log_2 b.
* K_(m-2) for 3<=m<=2*(1-eps)*log_2 b if 2|m or 3|m, or if
  N equals 3, 4, or 5 modulo m.

In addition, at any widths up to a fixed polynomial in b, let
s=[2|m]+2[3|m]. For k=1 or 2, when m>=k and s>=k the terminal-degree
result of offset_density.py fixes K_(m-k) simultaneously outside an
X^(-1/5+o(1)) exceptional fraction: it is nonzero for s=k and zero for
s>k. These conclusions are specific to this offset and to zero status.

Common expression. Work first in Q(zeta_m) for positive integer exponent
t, with t coprime to 6m. Fix h=t mod 6m (there are at most 6m classes).
At grid roots z put B_z=(1+z)^t-1-z^h. Then B_(1/z)=z^(-h) B_z.
Inversion has at most two fixed grid roots. In the Cauchy-Binet expansion
of K_j, a pair {z,1/z} therefore contributes at most the square of one
representative B_z, and a fixed point at most its first power. Expanding
each power shows that at most 2^f * 3^((m-f)/2) exponential bases occur,
where f<=2 is the number of fixed roots. All dependence on t in a base
term is lambda^t, with lambda a product of at most m factors 1+z.

Structural roots. For t=N and X sufficiently large, every z=-1 and every
primitive cube root on the grid is a zero. The former follows from oddness,
the latter from 1+z=-z² and t coprime to 6. The small-integer-offset
terminal theorem in offset_density.py proves that, simultaneously at all
polynomial widths, these are the only roots in both fields except with
probability X^(-1/5+o(1)). Write E for the grid with these s roots omitted,
and n=m-s. On this good event rank is n, K_n is nonzero by the unique
size-n Cauchy-Binet term, and all K_j for j>n vanish by rank.

One below rank. For j=n-1>=1 each contributing subset omits exactly one
w from E. Let O be the inversion orbits on E with one representative v
per orbit, multiplicity l_v=1 or 2. Write B_z=theta_z B_v for z in v's
orbit: theta_z is 1 or v^(-h). From each term remove the common product
prod_v B_v^(l_v-1). The remaining product is prod_{v not in orbit(w)} B_v,
meaning one factor for each orbit other than w's. Thus K_(n-1) times
m^(n-1) is the common product times a sum with at most 2^|O| exponential
bases. This identity involves no division even at an extra zero. On the
good event its common product cannot vanish. Since |O| <= (m+2)/2, this
gives the stronger width bound for K_(m-1) at s=0 and K_(m-2) at s=1.
The other cases with s>=k were covered by the rank argument.

Two below full rank in selected congruence classes. Suppose s=0 and B is
a unit of the cyclic quotient. Let U=B^-1 in that quotient. If C_B is
the circulant for multiplication by B, J is the reversing permutation and
H(B)=J C_B, then H(B)^-1=C_U J. Reversing both axes of the complementary
bottom-right k-by-k block gives H_k(U). Jacobi's complementary minor
identity gives K_(m-k)(B)=K_m(B)K_k(U). In particular K_2(U) is
U_(-1)U_(-3)-U_(-2)^2, subscripts read modulo m. Inversion symmetry gives
U_i=U_(-h-i). Thus when h=3 mod m, U_(-1)=U_(-2); when h=5 mod m,
U_(-2)=U_(-3); when h=4 mod m, U_(-1)=U_(-3). In all three cases K_2(U)
factors into two linear forms in U. To clear any such form use
m U_i=sum_z z^(-i)/B_z and multiply by prod_v B_v, one factor per orbit.
The resulting numerator is again a sum of at most 2^|O| exponential
bases. Its zero status suffices on the good event.

Uniformity and reduction. In Cauchy-Binet the weights after multiplying
by m^j are squared Vandermonde products times roots of unity since
m/(Y^m-1)'(z)=z. For the one-below-rank numerator these are the same
weights with additional roots of unity theta_z. The reciprocal-form
numerators have weights that are sums of at most two roots of unity per
label. Every numerator has algebraic-integer coefficients after grouping
identical bases. In every embedding the logarithmic height bound on the
absolute value of any coefficient is O(m²+1): each Vandermonde difference
has modulus <=2, each constant term 1+z^h has modulus <=2, and the
ungrouped sums contain at most exp(O(m)) terms. Each base has modulus
<=2^m and the field degree is <=m. Remove zero bases and group ratios
that are roots of unity; their orders divide 2m, so this preserves the
fixed residue class. Zero expressions vanish identically in both fields.

For the remaining sums use exactly the norm exclusion and short-interval
argument of power_sum_pivots.py. For T=floor(X^(1/4)), omit primes
dividing m, nonzero grouped coefficients or bases, or norms of nonzero
lambda_i^u-lambda_j^u for distinct retained bases, 1<=u<=T. Here and
above, divisibility of an algebraic integer means divisibility of its
absolute norm. The total log of these norms is poly(b)(T+1)^2 by the
height and degree bounds and polynomially many classes, terms and tests.
Consequently the omitted prime fraction is X^(-1/2+o(1)). At other p,
fix the residue of q mod 6m: h=pq mod 6m is then fixed, and the bases
lambda_i^p in characteristic p raised to q have pairwise ratios of order
>T. If S bounds the number of terms the interval theorem and union bounds
in that file give poly(b)*S*exp(-log(X)/(6S)) in addition to the excluded
fraction. In both claimed logarithmic ranges S=O(b^(1-eps)); apply the
same reasoning interchanging p,q. The structural-root exception is also
absorbed in the asserted probability. For arbitrary m and offsets c this
argument supplies no simplification of the reciprocal denominators.
"""

from math import prod

from hankel_projection import hankel, integer_determinant


def check():
    examples = common_products = reciprocal_products = 0
    for p in (61, 73, 97, 211):
        generator = next(g for g in range(2, p)
                         if len({pow(g, i, p) for i in range(p-1)}) == p-1)
        for m in range(3, 13):
            if (p-1) % m:
                continue
            roots = [pow(generator, i*((p-1)//m), p) for i in range(m)]
            active = [z for z in roots if z != p-1 and (z == 1 or pow(z, 3, p) != 1)]
            reps = {z: min(z, pow(z, -1, p)) for z in active}
            orbits = sorted(set(reps.values()))
            for q in (17, 19, 23, 29, 31, 37, 41, 43, 47):
                t = p*q
                values = {z: (pow(1+z, t, p)-1-pow(z,t,p)) % p for z in roots}
                assert all(values[z] == 0 for z in roots if z not in active)
                coefficients = [sum(values[z]*pow(z,-i,p) for z in roots)
                                * pow(m,-1,p) % p for i in range(m)]
                j = len(active)-1
                if j:
                    common = prod(values[v] for v in orbits if pow(v,-1,p) != v)
                    residual = 0
                    for w in active:
                        take = [z for z in active if z != w]
                        vand = prod(y-x for i,x in enumerate(take) for y in take[i+1:])
                        phases = prod(pow(reps[z],-t,p) for z in take if z != reps[z])
                        residual += vand**2 * prod(take) * phases * prod(
                            values[v] for v in orbits if v != reps[w])
                    determinant = integer_determinant(hankel(coefficients,j))
                    assert (determinant * pow(m,j,p) - common*residual) % p == 0
                    common_products += 1
                if all(values.values()):
                    u = [sum(pow(z,-i,p)*pow(values[z],-1,p) for z in roots)
                         * pow(m,-1,p) % p for i in range(m)]
                    full = integer_determinant(hankel(coefficients,m))
                    for k in (1, 2):
                        lhs = integer_determinant(hankel(coefficients,m-k))
                        rhs = full * integer_determinant(hankel(u,k))
                        assert (lhs-rhs) % p == 0
                    a, b, c = u[-1], u[-2], u[-3]
                    two = a*c - b*b
                    for residue, factored in [(3, a*(c-a)), (4,(a-b)*(a+b)), (5,c*(a-c))]:
                        if (t-residue) % m == 0:
                            assert (two-factored) % p == 0
                            reciprocal_products += 1
                examples += 1
    assert common_products and reciprocal_products
    print(f"Checked {examples} field instances, {common_products} common products, "
          f"and {reciprocal_products} selected reciprocal factorizations.")


if __name__ == "__main__":
    check()
