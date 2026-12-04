"""Limits of public exponent searches on fresh elliptic curves.

Fix ANY prime p>3, put b=ln p, w=sqrt(b ln b), T=exp(w/100). Consider a
portfolio of nonzero integer multipliers whose combined bit lengths are
<=O(T³). It can depend arbitrarily on the composite N, even on p itself,
provided it is chosen independently of this fresh curve/point sample.
Write B for the product of their absolute values. For a uniformly random
nonsingular short Weierstrass equation over F_p, except with probability
exp(-(1/16-o(1))*w), the part of #E(F_p) supported on primes dividing B
is <p^(1/4). Constants and o(1) are uniform in the choice of portfolio.

Proof. The Hasse interval I has length L~4 sqrt(p). Lenstra, Factoring
integers with elliptic curves, Prop. 1.9(a), bounds the probability of a
set of orders S in I by O(|S| log(p) (log log p)^2 / sqrt(p)). His count
weights each isomorphism class by 1/|Aut|; the uniform equation model
gives exactly these relative weights. See
https://pages.cs.wisc.edu/~cs812-1/Lenstra1987.pdf#page=10 .
Set y=exp(w). An integer in I shares a prime >y with B on a fraction
O(T³(1/y+1/L)) of I, by counting multiples of the primes dividing B.
If the y-smooth part of an order is >=p^(1/4), it has a y-smooth divisor
d between p^(1/4) and y*p^(1/4), by multiplying prime factors one at a
time. Such d<L eventually. Its multiples take up O(1/d) of I.
With z=(1/4)sqrt(ln b/b), the sum of 1/d over these smooth divisors is
at most p^(-z/4) prod_{ell<=y prime}(1-ell^(-1+z))^(-1).
The logarithm of the product is O(y^z sum_{ell<=y}1/ell)
=O(b^(1/4) log b)=o(w) by the elementary prime harmonic sum bound.
Multiplying by Lenstra's logarithmic factor proves the claim.

For a uniform point, the kernel of multiplication by any multiplier in
the portfolio has size at most that supported part, by Lagrange and
Cauchy's theorem for finite groups. Thus even any fixed translate of
the kernel has probability O(p^(-3/4)) on a good curve. A nonzero
linear relation among independent uniform point registers has the same
bound after conditioning on the others and using any nonzero coefficient.
For balanced semiprimes the two primes can be union-bounded. Sampling
uniform triples (A,x,y) with B_curve determined by the equation instead
weights each curve by #E(F_p)-1, a bounded distortion by Hasse; affine
points are uniform conditional on the curve.

Restriction on computation. Up to T group additions, fresh uniform
curves/points, and comparisons of formal point words are permitted,
including comparisons up to sign. The only information used to choose
words, besides the public input and independent random bits, is whether
a comparison agrees formally or reveals a new equality. On the path
before any new equality, coefficient vectors are fixed, with magnitudes
<=2^(T+1). Including a nonzero coefficient for each comparison costs
O(T²) bits, or O(T³) if all are retained. Union over <=T curves and
comparisons preserves a probability tending to zero. For this kind of
collision search even exp(w/100) operations are insufficient for constant
success at large p. This statement bounds the collision readout; it does
not bound other computations performed on N. Arbitrary arithmetic on
coordinates, point counting and custom curve families require separate
arguments. Actual generic group oracles do not automatically expose
which prime caused a comparison; granting that event only helps.

Explicit distinguished point. Also take uniform t in F_p with nonsingular
E_t: y²=x³+t*x+1 and use ONLY P=(0,1). The j map is nonconstant of
degree 3 for p>3. Each j has <=3 parameter preimages, and each contributing
F_p-isomorphism class has weight >=1/6. Thus the same Lenstra upper bound
applies up to constants. On a good curve a portfolio hit now requires
ord(P)<p^(1/4). At t=0, good reduction sends P to order 3. Reduction is
injective on j-torsion for j prime to p (formal group, linear term j).
Hence the generic P over F_p(t) cannot have order j<p unless that order
is 3. Its third division polynomial is -t², excluding this possibility.
For every 1<=j<p the division polynomial evaluated at P is therefore
nonzero. Its degree in t is at most j²: the standard division-polynomial
recursion is homogeneous of weight j²-1 with weights 2,3,4,6 for x,y,A,B.
Consequently at most O(sum_{j<=p^(1/4)}j²)=O(p^(3/4)) parameters give
a small-order point. This proves the same asymptotic obstruction for this
fixed-section family. A Lean source for the specialization step is
https://github.com/TauCetiProject/TauCeti/blob/1844920e9c82791e848e12fd5313fa212e542731/TauCeti/AlgebraicGeometry/EllipticCurve/Affine/Point/TorsionReduction.lean#L181-L189 .
The asymptotic argument here is mathematical; the code checks its local
algebra on finite examples.
"""

from functools import lru_cache
from math import gcd

from torsion_coverage import supported_part


def _add(p, a, first, second):
    if first is None:
        return second
    if second is None:
        return first
    x, y = first
    u, v = second
    if x == u and (y+v) % p == 0:
        return None
    if first == second:
        slope = (3*x*x+a)*pow(2*y,-1,p) % p
    else:
        slope = (v-y)*pow(u-x,-1,p) % p
    z = (slope*slope-x-u) % p
    return z, (slope*(x-z)-y) % p


def _division_values(p, t):
    initial = (0, 1, 2, -t*t, -4*(8+t**3))

    @lru_cache(maxsize=None)
    def value(j):
        if j < len(initial):
            return initial[j] % p
        h = j//2
        if j % 2:
            return (value(h+2)*value(h)**3-value(h-1)*value(h+1)**3) % p
        return (value(h)*pow(2,-1,p)*(value(h+2)*value(h-1)**2
                                     - value(h-2)*value(h+1)**2)) % p

    return value


def check():
    curves = values = kernels = 0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43):
        for t in range(p):
            if (4*t**3+27) % p == 0:
                continue
            points = [None]+[(x,y) for x in range(p) for y in range(p)
                             if (y*y-x**3-t*x-1) % p == 0]
            size = len(points)
            assert (size-(p+1))**2 <= 4*p
            curves += 1
            psi = _division_values(p,t)
            point = None
            for j in range(1, 2*p):
                point = _add(p,t,point,(0,1))
                assert (point is None) == (psi(j) == 0)
                values += 1
            for exp in (1,2,3,6,p-1,p+1,2*p+3):
                killed = 0
                for point in points:
                    multiple, addend, remaining = None, point, exp
                    while remaining:
                        if remaining % 2:
                            multiple = _add(p,t,multiple,addend)
                        addend = _add(p,t,addend,addend)
                        remaining //= 2
                    killed += multiple is None
                part = supported_part(size, (exp,))
                assert part % killed == 0 and gcd(size//part,exp) == 1
                kernels += 1
    print(f"{curves} nonsingular family members, {values} division-polynomial "
          f"values and {kernels} torsion kernel bounds verified")


if __name__ == "__main__":
    check()
