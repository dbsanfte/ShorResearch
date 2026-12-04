"""Factor from nonunit bits of one fixed algebraic generating function.

Write b_k=C(2k,k), so G(x)=sum b_k x^k=(1-4x)^(-1/2), independent of N.
Equivalently b_k is the constant Fourier mode of (2 cos theta)^(2k):
in (z+1/z)^(2k) only the term with k positive powers has exponent zero.
For odd N with least prime divisor p,

    gcd(b_k,N)=1 for 2k<p;     gcd(b_k,N)>1 for p<=2k<2p.

Indeed, in the second range p divides (2k)! but not k!. Every prime
divisor of b_k is at most 2k. The first positive nonunit index is thus
(p+1)/2. Test doubling indices up to ceil(floor(sqrt(N))/2), clipping
the last probe to the cap. On composites the first positive probe is
less than p: the preceding negative probe was at most (p-1)/2. Binary
search on this bracket therefore uses a monotone predicate. On odd
primes the cap gives 2k<N, so the algorithm certifies no proper factor.
There are O(log N) Boolean probes. The default modular coefficient
algorithm has numerical square-root costs; compact G alone does not
provide a bit-polynomial coefficient oracle.

Why binary coefficient extraction does not close this gap by keeping a
small defining polynomial. For any m>=1, 0<=r<m, write G_{m,r}(x)=
sum_{j>=0} b_{mj+r} x^j. Let K be algebraically closed of characteristic
zero, or of odd characteristic coprime to m. For a primitive m-th root
zeta, the root-of-unity filter gives

    G_{m,r}(t^m) = t^(-r)/m * sum_l zeta^(-lr) / sqrt(1-4*zeta^l*t).

Each square root is the formal branch with constant term one. The m
linear radicands are independent modulo squares in K(t): any nonempty
subset product has a simple zero. Their multiquadratic extension has
Galois group (Z/2)^m with independent sign flips. The m inverse radicals
are linearly independent over K(t), since flipping just one sign isolates
its coefficient in any relation. All weights are nonzero, so the displayed
sum has 2^m distinct conjugates. In particular any nonzero polynomial
over K(x) annihilating G_{m,r}(x) has degree at least 2^m in its value
variable (substitute x=t^m). After j binary sections this is 2^(2^j),
also after reduction modulo EVERY odd prime. Even a division-free
straight-line circuit for one such nonzero equation in Y, starting with
Y and scalars in K(x), needs at least m binary multiplications: the largest
Y-degree can at most double per multiplication, and addition cannot raise
it. One can equivalently count all gates for circuits with division by
tracking the numerator and denominator degrees, whose maxima at most
double per binary gate. A binary-encoded exponent equal to or exceeding
2^m by itself needs at least m+1 bits. With j binary sections m=2^j,
so this lower bound already excludes cost polynomial in j for building
such an equation. A method computing just the coefficient or its nonunit
bit need never output an equation for an entire section. The same degree
argument applies for mixed radices coprime to the characteristic.

If p divides m, write m=p^a h and r=p^a v+u with 0<=u<p^a and p∤h.
By Kummer, a carry in the low a digits of u+u kills every b_{mj+r}
modulo p. Otherwise no carry crosses the digit boundary, and Lucas gives
b_{mj+r}=b_u*b_{hj+v} mod p with b_u nonzero. The surviving section
therefore has degree at least 2^h. In particular r=0 always survives.
For distinct odd p,q dividing N the removed prime powers are coprime and
their product divides m, so at least one remaining h is >=sqrt(m). This
gives a 2^sqrt(m) lower bound in at least one local characteristic when
both sections survive, including when the public radix is divisible by N.

Sparse annihilators in characteristic zero. For r=0 the monic minimal
polynomial over C(t) is the product of Y minus each of the 2^m sign sums.
Its coefficients also lie in C[[t]], since the radicals are regular at 0.
If H in C(t)[Y] vanishes on the section, multiply by a scalar in C(t) to
make every coefficient regular at zero and at least one nonzero there.
Monic division by the minimal polynomial preserves regularity; thus H(0,Y)
is nonzero and divisible by

    prod_{h=0}^m (Y-(m-2h)/m)^C(m,h).

Either the real or imaginary part of H(0,Y) is nonzero and has all of
these real roots with their multiplicities. By Descartes' rule of signs
H needs at least 1+sum_{0<=h<m/2} C(m,h) distinct Y-monomials, regardless
of its degree. The count is 1+(2^m-C(m,m/2))/2 for even m and 1+2^(m-1)
for odd m. This conclusion also holds over C(x), x=t^m.

For r>0 and m=2^j remove the pole by scaling the section by t^r, which
preserves the Y-support of any annihilator. The weights zeta^(-lr) form
m/2 pairs of opposites since zeta^r has even order. Give the members of
one pair opposite signs and those of every other pair equal signs. At t=0
one nonzero complex number is then a root of multiplicity >=2^(m/2-1).
A T-term polynomial in Y has multiplicity at most T-1 at a nonzero root
in characteristic zero: apply (Y d/dY)^i for i=0,...,T-1 and use the
invertible Vandermonde matrix on its distinct exponents. The same monic
specialization therefore forces >=1+2^(m/2-1) terms for every nonzero
binary residue too. The term counts strengthen the bounds for an explicit
sparse encoding. The separate degree argument above applies to circuits.

In odd characteristic p coprime to m, a sparse annihilator always exists.
Take the F_p-linear span V of the m weighted summands in the root filter,
including the common factor t^(-r)/m. The subspace polynomial
prod_{v in V}(Y-v) has only terms Y^(p^i), 0<=i<=m. Indeed adjoining one
generator w to a span with subspace polynomial L replaces L by
L^p-L(w)^(p-1)*L. Sign flips and t->zeta*t preserve V, the latter by
cyclically permuting its weighted generators. Hence the coefficients are
in K(t^m), and the section, which is in V, is a root. Large algebraic
degree thus coexists with at most m+1 monomials here. The construction
does not provide low-cost access to the coefficients for unknown p.
"""

from math import gcd, isqrt

from modular_binomial import binomial_mod


def central_nonunit(n, k):
    """Test whether the k-th central binomial coefficient is a nonunit modulo n."""
    return gcd(n, binomial_mod(2*k, k, n)) != 1


def least_factor(n, nonunit=central_nonunit):
    """Return the least prime factor of composite n, and None on primes."""
    if not isinstance(n, int) or n < 2:
        raise ValueError("expected an integer >= 2")
    if n % 2 == 0:
        return None if n == 2 else 2
    cap = (isqrt(n)+1)//2
    lo, hi = 0, 1
    while not nonunit(n, hi):
        if hi == cap:
            return None
        lo, hi = hi, min(2*hi, cap)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if nonunit(n, mid):
            hi = mid
        else:
            lo = mid
    factor = 2*hi-1
    if not 1 < factor < n or n % factor:
        raise ValueError("inconsistent central-binomial nonunit responses")
    return factor


def check():
    from collections import Counter
    from itertools import product
    from math import comb

    limit = 2500
    primes = composites = maximum_queries = 0
    for n in range(2, limit+1):
        exact = next((p for p in range(2, isqrt(n)+1) if n%p == 0), None)
        trace = []

        def observe(modulus, k):
            value = central_nonunit(modulus, k)
            assert value == (gcd(comb(2*k, k), modulus) != 1)
            trace.append(k)
            return value

        assert least_factor(n, observe) == exact
        if exact is None:
            primes += 1
        else:
            composites += 1
            if trace:
                assert max(trace) < exact
        maximum_queries = max(maximum_queries, len(trace))

    terms = 36
    for p in (17, 97):
        for m in (1, 2, 4, 8):
            zeta = next(z for z in range(1, p) if pow(z, m, p) == 1 and
                        (m == 1 or pow(z, m//2, p) != 1))
            for r in range(m):
                for j in range(terms):
                    b = comb(2*j, j) % p
                    filtered = b*sum(pow(zeta, (j-r)*a, p) for a in range(m))
                    assert filtered*pow(m, -1, p) % p == (b if j % m == r else 0)

        # For m=2, r=0 the defining quartic is
        # (1-16x)^2*y^4 - (1-16x)*y^2 + 4x = 0.
        def mul(a,b):
            return [sum(a[i]*b[j-i] for i in range(j+1)) % p for j in range(terms)]

        y = [comb(4*i, 2*i) % p for i in range(terms)]
        d = [1, -16]+[0]*(terms-2)
        dy2 = mul(d, mul(y,y))
        dy4 = mul(dy2,dy2)
        assert all((dy4[j]-dy2[j]+4*int(j == 1)) % p == 0 for j in range(terms))
    for p, m in ((3, 9), (3, 45), (5, 45), (5, 25), (7, 21)):
        h = m
        while h % p == 0:
            h //= p
        for r in range(m):
            v, u = divmod(r, m//h)
            for j in range(12):
                k, low = m*j+r, h*j+v
                assert comb(2*k,k) % p == comb(2*u,u)*comb(2*low,low) % p
    for m in range(1, 10):
        sums = Counter(sum(signs) for signs in product((-1, 1), repeat=m))
        assert sums == {m-2*h: comb(m,h) for h in range(m+1)}
    for m in (2, 4, 8):
        # Power basis 1,zeta,...,zeta^(m/2-1), with zeta^(m/2)=-1.
        for r in range(1, m):
            exponents = [(-i*r) % m for i in range(m)]
            sums = Counter()
            for signs in product((-1, 1), repeat=m):
                vector = [0]*(m//2)
                for j, sign in zip(exponents, signs):
                    vector[j % (m//2)] += sign if j < m//2 else -sign
                sums[tuple(vector)] += 1
            assert max(count for v, count in sums.items() if any(v)) >= 2**(m//2-1)
    print(f"{composites} composites and {primes} primes verified, "
          f"at most {maximum_queries} probes; all section checks passed")


if __name__ == "__main__":
    check()
