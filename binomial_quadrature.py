"""Aliasing in complex-wave estimates of a signed modular binomial.

Set n=N-1, k=floor(sqrt(N)) and c_j=binom(n,j). For N=pq with
p<q<4p, (-1)^k c_k = 1-q mod N (see binomial_probe.py). The sign is
known, so the compact wave for estimating the ordinary c_k is (1+X)^n.

At radius rho>0 take m equally spaced angles theta+2*pi*l/m. Average
the corresponding wave values times X^(-k). Root-of-unity orthogonality
gives the exact Cauchy quadrature output

    T(theta) = sum_{j=k mod m} c_j rho^(j-k) exp(i*(j-k)*theta).

For 1<=m<=k and 4k<=n (in particular every N>=18), the two nearest
aliases k-m and k+m are present. At theta=0 all terms are positive, so

    T(0)-c_k >= 2*sqrt(c_(k-m)*c_(k+m)) >= 2*sqrt(c_k).

The first inequality is arithmetic-geometric mean for the pair at
every radius, including the binomial saddle rho=k/(n-k). The second
uses c_(k-m)>=1 and k<=k+m<=n/2. A uniform random rotation instead
gives E T=c_k. Orthogonality of the distinct nonzero harmonics gives

    E |T-c_k|² = sum_{j!=k, j=k mod m} c_j² rho^(2*(j-k))
               >= 2*c_(k-m)*c_(k+m) >= 2*c_k.

For s independent rotations the squared RMS error of their mean is
therefore at least 2*c_k/s. Achieving ordinary absolute RMS error E
requires s>=2*c_k/E². Since c_k >= (n/k)^k, this cost exceeds every
polynomial in log N even for E=N. The variance statement uses the
complex estimator and does not assert an absolute error on every draw.

Both estimates concern extracting the ordinary coefficient and then
reducing it modulo N. They give no general bound on circular error
after modular reduction: an ordinary alias could be a multiple of N.
For an explicit bad residue, N=15, k=3, rho=1, m=2 give c_k=364 and
T(0)=8192. Their signed residues are respectively 11 and 13 modulo 15.
"""

from fractions import Fraction
from math import comb, isqrt


def alias_terms(n, k, nodes, radius):
    """Return the exact coefficients of T as a Laurent polynomial in exp(i*m*theta)."""
    if not 0 <= k <= n or nodes < 1 or radius <= 0:
        raise ValueError("expected 0<=k<=n, positive nodes and positive radius")
    radius = Fraction(radius)
    return {(j-k)//nodes: comb(n, j) * radius**(j-k)
            for j in range(k % nodes, n+1, nodes)}


if __name__ == "__main__":
    # Check the aliases against the original compact wave at its two sample points.
    for n in range(3, 25):
        for k in range(1, n):
            for r in (Fraction(1, 3), Fraction(1), Fraction(k, n-k)):
                actual = ((1+r)**n + (-1)**k*(1-r)**n)/(2*r**k)
                assert actual == sum(alias_terms(n, k, 2, r).values())

    # Four exactly represented rotations of exp(i*m*theta) integrate the
    # squared error exactly here, since the harmonic span is three.
    roots = ((1, 0), (0, 1), (-1, 0), (0, -1))
    terms = alias_terms(6, 2, 2, Fraction(1, 2))
    expected = terms.pop(0)
    assert expected == 15
    moment = 0
    for shift in range(4):
        real = sum(v*roots[h*shift % 4][0] for h,v in terms.items())
        imag = sum(v*roots[h*shift % 4][1] for h,v in terms.items())
        moment += real**2 + imag**2
    assert moment/4 == sum(v**2 for v in terms.values())

    cases = 0
    for modulus in (15, 21, 35, 77, 143, 323):
        n, k = modulus-1, isqrt(modulus)
        assert 4*k <= n
        for nodes in range(1, k+1):
            for r in (Fraction(1), Fraction(k, n-k)):
                terms = alias_terms(n, k, nodes, r)
                center = terms.pop(0)
                assert sum(terms.values())**2 >= 4*center
                assert sum(v**2 for v in terms.values()) >= 2*center
                cases += 1
    aliased = sum(alias_terms(14, 3, 2, 1).values())
    assert aliased == 8192 and (-aliased) % 15 == 13 and (-comb(14, 3)) % 15 == 11
    print(f"Checked two-node wave evaluation, the exact rotation moment and {cases} bounds.")
