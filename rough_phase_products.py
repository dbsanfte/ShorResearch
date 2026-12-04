"""Classical comparisons of products of trigonometric binomials at a hidden phase.

Input U,V are signed monomials times products of (1-X^e)^m given by binary
e,m, m>=0. Put A=a mod N, r=ord(A), and let z be any primitive r-th root.
compare_or_multiple returns exact Booleans for |U(z)|=|V(z)| and U(z)=V(z)
OR a verified positive multiple of r. compare_after_strip always returns
exact Booleans at a phase of the powered base a^S. Both have polynomial
bit cost. This allows fully expanded differences to have exponentially many
terms. These comparisons alone do not guarantee an order multiple on every
input or for a specified polynomial-size sequence of queries.

Primitive characters. The symmetric finitely supported relation
sum_y c_y log|1-y|=0 among roots of unity y!=1 implies the same identity
after every Galois automorphism (square before conjugating the algebraic
product). Group the signed coefficients by conductor d=ord(y), after
cancellation of equal and conjugate roots. Choose divisibility-maximal
nonempty d. Index that layer by c on U_d=(Z/dZ)^*. Pull a primitive even
character chi of U_d up to the full ambient Galois group. Terms of any
other conductor c' have zero Fourier coefficient against it: a character
factoring modulo c' must have conductor dividing c'. The d-layer multiplies
the coefficient of c by the Fourier coefficient of log|1-exp(2 pi i j/d)|.
For primitive even chi this multiplier is nonzero by the Gauss-sum formula
for L(1,chi) and Dirichlet nonvanishing. Symmetry kills odd coefficients.
Consequently c has zero primitive Fourier components, for d>1. See
https://www.math.mcgill.ca/darmon/courses/11-12/nt/notes/lecture36.pdf .

For p^v||d let K_p be the kernel of U_(p^v) -> U_(p^(v-1)), with local
size p (v>1) or p-1 (v=1). Every imprimitive character of U_d is trivial
on some K_p. Consequently prod_p(1-T_(h_p))c=0 for any h_p in K_p,
where T denotes translation in its own coordinate. If every prime of r
exceeds 2s+1 for s listed factors, every kernel has more than the support
size <=2s. At one support point g, choose each h_p so that the changed
local coordinate occurs nowhere in the support. The product of differences
evaluated at g is c(g)!=0, a contradiction. Thus sparse multiplicative
relations among the magnitudes are precisely pair cancellations. This
proof permits arbitrary exponents, including ones not coprime to r.
compare_after_strip ensures this rough-order hypothesis by taking S=((2s+1)!)^b,
b=bit_length(N). This S has polynomial bit length. It then groups modular
powers up to inversion as in franz_phase_products.py.

For the original unmodified order, handle singular factors and remove
formal cancellations, leaving s distinct positive e with nonzero signed
m_e. Set T=4s+1 and S=(T!)^b. Among k in {e,2e}, test A^(Sk)=1 and equality
of A^(Sk) with A^(±Sk') for distinct positive k,k'. Each hit supplies a
positive annihilator Sk or S|k±k'|. Assume no hit. Thus these rough
components are nontrivial and distinct up to conjugation. The proof alone
(not the algorithm) rewrites every y=z^e of order d==2 mod 4 using
|1-y|=|1-y^2|/|1-(-y)|. Both new roots have odd order. Each numerical
index k in {e,2e} now labels one possible actual root: z^k unless its order
is 2 mod 4, in which case -z^k. A child at 2e already has odd order.
The least original e remains with coefficient +m_e or -m_e, so some layer
survives. Since S is even, changing a sign does not affect the S-th
power. Select a maximal surviving conductor d as above and one support
point g. The layer's symmetric support is <=4s. For every prime p>T,
choose h_p as before to move its coordinate outside all support projections.
At unchanged rough coordinates there is exactly one support point g: all
the selected roots and their inverses have distinct S-th powers. The
rough part has odd order, and its nontriviality distinguishes g from -g.
For the remaining primes choose any nonidentity h_p, possible because
d==2 mod 4 was eliminated. Every nonempty subset of these shifts leaves
the support, contradicting vanishing of the product of differences. Thus
nonsyntactic magnitude equality always supplies a verified order multiple.
"""

from collections import defaultdict
from dataclasses import dataclass
from math import factorial, gcd

from franz_phase_products import Comparison, compare_products


@dataclass(frozen=True)
class Decision:
    equal_magnitudes: bool | None
    equal_values: bool | None
    order_multiple: int | None


def _normalized(n, a, left, right, lm, rm):
    if n < 2 or gcd(n,a)!=1:
        raise ValueError("expected a modular unit")
    for sign,e in (lm,rm):
        if sign not in (-1,1) or not isinstance(e,int):
            raise ValueError("invalid signed monomial")
    sign, shift = lm[0]*rm[0], lm[1]-rm[1]
    powers = defaultdict(int)
    zeros, multiple = [],0
    for side,factors in ((1,left),(-1,right)):
        zero = False
        for e,m in factors:
            if not isinstance(e,int) or not isinstance(m,int) or m<0:
                raise ValueError("invalid binomial factor")
            if m==0:
                continue
            if pow(a,e,n)==1:
                zero = True
                multiple = gcd(multiple,e)
            if e<0:
                shift += side*e*m
                if m%2:
                    sign = -sign
            powers[abs(e)] += side*m
        zeros.append(zero)
    if any(zeros):
        return Decision(all(zeros),all(zeros),multiple or None),None
    residual = {e:m for e,m in powers.items() if m}
    if not residual:
        phase = pow(a,shift,n)
        equal = phase==1 if sign==1 else phase!=1 and pow(phase,2,n)==1
        if equal and shift:
            multiple = abs(shift) * (1 if sign==1 else 2)
        return Decision(True,equal,multiple or None),None
    return None,residual


def compare_or_multiple(n, a, left, right, left_monomial=(1,0), right_monomial=(1,0)):
    """At the original primitive phase, return exact decisions or a certificate."""
    known, residual = _normalized(n,a,left,right,left_monomial,right_monomial)
    if known is not None:
        return known
    cutoff = 4*len(residual)+1
    scale = factorial(cutoff)**n.bit_length()
    stripped = pow(a,scale,n)
    seen = {}
    for e in sorted(set(residual) | {2*k for k in residual}):
        value = pow(stripped,e,n)
        multiple = 0
        if value==1:
            multiple = e*scale
        elif value in seen:
            multiple = abs(e-seen[value])*scale
        if multiple:
            if pow(a,multiple,n)!=1:
                raise ArithmeticError("unverified order multiple")
            return Decision(None,None,multiple)
        seen[value],seen[pow(value,-1,n)] = e,-e
    return Decision(False,False,None)


def compare_after_strip(n, a, left, right, left_monomial=(1,0), right_monomial=(1,0)):
    """Return (S,comparison), evaluated at order ord(a^S), certificates for a."""
    left,right = list(left),list(right)
    if n<2 or gcd(n,a)!=1:
        raise ValueError("expected a modular unit")
    scale = factorial(max(2,2*(len(left)+len(right))+1))**n.bit_length()
    stripped = pow(a,scale,n)
    if stripped==1:
        answer,_ = _normalized(n,1,left,right,left_monomial,right_monomial)
        return scale,Comparison(answer.equal_magnitudes,answer.equal_values,scale)
    answer = compare_products(n,stripped,left,right,left_monomial,right_monomial)
    multiple = answer.order_multiple*scale if answer.order_multiple else None
    if multiple and pow(a,multiple,n)!=1:
        raise ArithmeticError("unverified lifted order multiple")
    return scale,Comparison(answer.equal_magnitudes,answer.equal_values,multiple)


def _check():
    from functools import lru_cache
    from math import isqrt
    from random import Random

    def divmod_monic(poly,divisor):
        rem = poly[:]
        quotient = [0]*max(0,len(poly)-len(divisor)+1)
        for i in reversed(range(len(quotient))):
            quotient[i] = rem[i+len(divisor)-1]
            if quotient[i]:
                for j,v in sparse(divisor):
                    rem[i+j] -= quotient[i]*v
        return quotient,rem[:len(divisor)-1]

    @lru_cache(maxsize=None)
    def sparse(poly):
        return tuple((i,v) for i,v in enumerate(poly) if v)

    @lru_cache(maxsize=None)
    def cyclotomic(d):
        data = [-1]+[0]*(d-1)+[1]
        for j in range(1,d):
            if d%j==0:
                data,rem = divmod_monic(data,cyclotomic(j))
                assert not any(rem)
        return tuple(data)

    def expand(order,factors,monomial):
        data = {monomial[1]%order:monomial[0]}
        for e,m in factors:
            for _ in range(m):
                new = defaultdict(int,data)
                for i,v in data.items():
                    new[(i+e)%order] -= v
                data = {i:v for i,v in new.items() if v}
        return data

    def square(order,data):
        out = defaultdict(int)
        for i,v in data.items():
            for j,w in data.items():
                out[(i-j)%order] += v*w
        return out

    def equal(order,left,right):
        diff = [left.get(i,0)-right.get(i,0) for i in range(order)]
        return not any(divmod_monic(diff,cyclotomic(order))[1])

    def reference(order,L,R,lm,rm):
        x,y = expand(order,L,lm),expand(order,R,rm)
        return equal(order,square(order,x),square(order,y)),equal(order,x,y)

    rng = Random(332788781)
    decided,certified,rough_mixed = 0,0,0
    for r in (1,2,6,12,17,19,34,51,57,68,85,143,209,221,323,646):
        for n in range(r+1,200*r+2,r):
            if all(n%j for j in range(2,isqrt(n)+1)):
                break
        a = next(i for i in range(1,n) if pow(i,r,n)==1
                 and all(pow(i,r//j,n)!=1 for j in range(2,r+1) if r%j==0))
        for trial in range(60):
            L = [(rng.randint(-r,r),rng.randint(1,2)) for _ in range(rng.randrange(1,4))]
            R = ([(rng.choice((-1,1))*e+r*rng.randrange(-1,2),m) for e,m in L]
                 if trial%2 else [(rng.randint(-r,r),rng.randint(1,2))
                                  for _ in range(rng.randrange(1,4))])
            lm,rm = (1,rng.randrange(r)),(rng.choice((-1,1)),rng.randrange(r))
            answer = compare_or_multiple(n,a,L,R,lm,rm)
            expected = reference(r,L,R,lm,rm)
            if answer.equal_values is not None:
                assert expected == (answer.equal_magnitudes,answer.equal_values)
                decided += 1
            else:
                assert answer.order_multiple is not None
                certified += 1
            assert not answer.order_multiple or answer.order_multiple%r==0
            scale, stripped = compare_after_strip(n,a,L,R,lm,rm)
            d = r//gcd(r,scale)
            if d not in (1,2) and any(d%j==0 for j in range(2,isqrt(d)+1)):
                rough_mixed += 1
            assert reference(d,L,R,lm,rm)==(stripped.equal_magnitudes,stripped.equal_values)
            assert not stripped.order_multiple or stripped.order_multiple%r==0
    assert decided and certified and rough_mixed
    print(f"{decided} original-phase exact decisions; {certified} certificate branches; "
          f"{decided+certified} exact stripped comparisons including {rough_mixed} composite orders.")


if __name__ == "__main__":
    _check()
