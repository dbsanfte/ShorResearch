"""Compare exponentially expanded binomial products on a hidden cyclic phase.

Let A have unknown odd PRIME order l modulo N. At any primitive complex
l-th root z, compare U,V of the form sign*z^d*prod_i(1-z^e_i)^m_i,
with binary nonnegative multiplicities and signed exponents. This detects
both U=V and |U|=|V| deterministically in polynomial bit time. It also
compares signed-multiplicity products by cross-multiplication wherever
their denominators are nonzero. No factorization or order is needed.

In the nonsingular case group the factors across both sides by exponent
modulo sign and l. The public values A^e and A^(-e) do this without l.
The (l-1)/2 positive numbers |1-z^j|, 1<=j<= (l-1)/2, are multiplicatively
independent. To see this, square a relation with exponents m_j, obtaining
the product of (1-z^j)(1-z^(-j)) to these exponents. Taking the field
norm gives l^(2 sum m_j)=1. Galois conjugation gives this squared relation
at every nonidentity l-th root, because l is prime. Franz's independence
lemma now applies to the symmetric exponents with zero sum. See Theorem 3.2
of https://msp.org/agt/2006/6-3/agt-v6-n3-p19-s.pdf#page=8 .
Hence the magnitudes agree exactly when the signed multiplicities vanish
in every class. The identity 1-z^e=-z^e(1-z^(-e)) leaves a signed
monomial to check for complex equality. For odd l a minus sign cannot be
a power of z. Every accidental collision gives a verified order multiple,
including when an individual factor is singular. The code trusts the prime
order promise. At order 6, |1-z|=1 is already a counterexample to the
independence argument.

There is a second, composite-order interpretation of the same procedure.
For arbitrary hidden r=ord(A)>2, suppose each e of nonzero multiplicity
is coprime to r. Then the two Boolean outputs decide the corresponding
equalities SIMULTANEOUSLY at every nonidentity r-th root. To prove
necessity for magnitudes, evaluating at a root of any prime order dividing
r and taking the field norm gives sum m_j=0. Galois conjugation need not
cover all nonidentity r-th roots here: that equality at every one is
precisely the tested condition. Apply Franz's lemma with modulus r and
the symmetric signed exponents on its units. Sufficiency follows by
cancelling equal classes. A remaining monomial -X^D cannot equal 1 at
both a primitive r-th root and its square, which is nonidentity when r>2.
This interpretation applies, for instance, to dyadic exponents on an odd
order. For any initial modular unit a one may ensure this by replacing it
with a^(2^b), b=bit_length(N), and checking its resulting order exceeds 2.

For an odd prime power r=l^k, with gcd(e,r)=1 for every participating
exponent, this also decides the two equalities at a single primitive root.
An equality of squared magnitudes at a primitive root descends through the
field norms from Q(zeta_(l^k)) to Q(zeta_(l^d)) for all 1<=d<=k: the norm
of 1-zeta_(l^k)^e is 1-zeta_(l^d)^e, by the product over the l^(k-d)
conjugates. All nonidentity roots now satisfy the magnitude equality, and
the remaining signed monomial can be tested at the original primitive
root. Oddness precludes a minus sign there.

Universal coverage bound. Consider one nonidentical comparison U-V as a
Laurent polynomial. All singular prime orders divide the product of the
nonzero e's, after trivial identically zero products are handled. As rational
functions over Q(X), absorb signs on exponents using the displayed binomial
identity and cancel identical positive exponents across both sides. If a
residual nonzero multiplicity exists at e0, choose the smallest such e0.
At every nonsingular prime order admitting equality, Franz forces this
factor to match a different residual positive exponent e modulo sign, so
the prime divides one of the nonzero e-e0 or e+e0. Otherwise the rational
ratio is sign*X^D and a nonsingular odd prime root requires sign=+ and l|D.
For a nonidentity ratio this last case has D!=0. All listed witness integers
together have O(S) bits, with S the full binary input length: e0<=e for
every other residual e, and D is a sum of binary exponent products. The
sum of log l over covered odd primes is therefore O(S). A nonzero such
filter covering all prime orders B/2<l<=B needs Omega(B) bits by the
prime number theorem. This statement is independent of the multiplicities
of the binomials and of the number of terms in their expanded difference.
An additive layer with three or more arbitrary products is outside it.

For a product of signed powers of arbitrary rational sparse polynomials,
one can also determine the order of a zero or pole from the valuations of
its individual factors. Test (X*d/dX)^j P at z for j=0,...,s-1 by
sparse_phase_zero.py. A nonzero s-term P has multiplicity at most s-1
by the Vandermonde determinant on its distinct exponents. A single anchor
in each numerator factor suffices to bound the prime orders it can cover:
at prime l>s, any zero forces another term congruent to the anchor modulo l,
since reduction mod X^l-1 has an empty residue and is divisible by Phi_l.
Choosing an anchor of smallest bit length gives the same Omega(B) bound
on total binary input size for representing the universal interval filter.

The regularized geometric product H_B=prod_{j=1}^B(1+X+...+X^(j-1))
covers precisely the orders 2,...,B. At X=1 its value is B!, so a uniform
bit-polynomial modular evaluator including X=1 would factor every N by
binary-searching the first B with gcd(N,B!)>1. This factorial reduction
is discussed by Qi Cheng, https://qcheng2023.github.io/paper/factorial.pdf .
The coverage bound restricts particular algebraic expressions; it supplies
no lower bound on a general division-free circuit evaluating H_B.
"""

from collections import defaultdict
from dataclasses import dataclass
from math import gcd


@dataclass(frozen=True)
class Comparison:
    equal_magnitudes: bool
    equal_values: bool
    order_multiple: int | None


def compare_products(modulus, unit, left, right, left_monomial=(1,0), right_monomial=(1,0)):
    """Compare at prime order or across every nonidentity power under the coprimality promise.

    Each factor is (signed e, nonnegative m). Monomials are (sign,power).
    """
    if modulus < 2 or gcd(modulus,unit) != 1:
        raise ValueError("expected a modular unit")
    if pow(unit,2,modulus)==1:
        raise ValueError("expected a unit of order greater than two")
    for sign, power in (left_monomial,right_monomial):
        if sign not in (-1,1) or not isinstance(power,int):
            raise ValueError("invalid signed monomial")
    sign = left_monomial[0]*right_monomial[0]
    shift = left_monomial[1]-right_monomial[1]
    multiple = 0
    multiplicities = defaultdict(int)
    anchors = {}
    singular = []
    for side, factors in ((1,left),(-1,right)):
        zero = False
        for e,m in factors:
            if not isinstance(e,int) or not isinstance(m,int) or m < 0:
                raise ValueError("expected integer exponents and nonnegative powers")
            if m == 0:
                continue
            root = pow(unit,e,modulus)
            if root==1:
                zero = True
                multiple = gcd(multiple,e)
                continue
            inverse = pow(root,-1,modulus)
            key = min(root,inverse)
            representative = e
            if root!=key:
                representative = -e
                shift += side*e*m
                if m%2:
                    sign = -sign
            original = anchors.setdefault(key,representative)
            multiple = gcd(multiple,original-representative)
            multiplicities[key] += side*m
        singular.append(zero)
    if any(singular):
        equal_magnitudes = equal_values = all(singular)
    else:
        equal_magnitudes = not any(multiplicities.values())
        equal_values = equal_magnitudes and sign==1 and pow(unit,shift,modulus)==1
        if equal_values:
            multiple = gcd(multiple,shift)
    if multiple and pow(unit,multiple,modulus)!=1:
        raise ArithmeticError("unverified order multiple")
    return Comparison(equal_magnitudes,equal_values,multiple or None)


def _check():
    from random import Random

    def dense_product(order, factors, monomial):
        coeff = [0]*order
        coeff[monomial[1]%order] = monomial[0]
        for exponent,multiplicity in factors:
            for _ in range(multiplicity):
                coeff = [v-coeff[(i-exponent)%order] for i,v in enumerate(coeff)]
        return coeff

    def dense_square(coeff):
        return [sum(v*coeff[(i-k)%len(coeff)] for i,v in enumerate(coeff))
                for k in range(len(coeff))]

    def equivalent(left,right):
        return len(set(a-b for a,b in zip(left,right)))==1

    rng = Random(632821)
    count = 0
    for modulus, order in ((7,3),(11,5),(29,7),(23,11),(53,13),(103,17)):
        unit = next(u for u in range(2,modulus) if pow(u,order,modulus)==1)
        for i in range(250):
            def fresh_factors():
                return [(rng.randint(-3*order,3*order),rng.randint(1,4))
                        for _ in range(rng.randrange(5))]
            left = fresh_factors()
            right = fresh_factors() if i%2 else [(e+rng.randint(-3,3)*order,m) for e,m in left]
            if i%3==0:
                right = [(-e,m) for e,m in right]
            lm,rm = (rng.choice((-1,1)),rng.randint(-10,10)),(rng.choice((-1,1)),rng.randint(-10,10))
            result = compare_products(modulus,unit,left,right,lm,rm)
            L,R = dense_product(order,left,lm),dense_product(order,right,rm)
            assert result.equal_values == equivalent(L,R)
            assert result.equal_magnitudes == equivalent(dense_square(L),dense_square(R))
            assert not result.order_multiple or result.order_multiple%order==0
            count += 1
    global_count = 0
    for modulus, order in ((5,4),(7,6),(17,8),(19,9),(13,12),(31,15),(17,16)):
        unit = next(u for u in range(2,modulus) if pow(u,order,modulus)==1
                    and all(pow(u,j,modulus)!=1 for j in range(1,order)))
        exponents = [e for e in range(-2*order,2*order) if gcd(e,order)==1]
        for i in range(100):
            left = [(rng.choice(exponents),rng.randrange(1,4)) for _ in range(rng.randrange(1,6))]
            right = ([(rng.choice(exponents),m) for _,m in left] if i%2
                     else [(rng.choice((-1,1))*e+order*rng.randrange(3),m) for e,m in left])
            lm,rm = (1,rng.randrange(order)),(rng.choice((-1,1)),rng.randrange(order))
            answer = compare_products(modulus,unit,left,right,lm,rm)
            L,R = dense_product(order,left,lm),dense_product(order,right,rm)
            # On all nonidentity r-th roots the only linear relation among
            # the r monomials is divisibility by 1+X+...+X^(r-1).
            assert answer.equal_values == equivalent(L,R)
            assert answer.equal_magnitudes == equivalent(dense_square(L),dense_square(R))
            assert not answer.order_multiple or answer.order_multiple%order==0
            if order==9:
                def primitive_equal(x,y):
                    difference = [v-w for v,w in zip(x,y)]
                    return all(len(set(difference[j::3]))==1 for j in range(3))
                assert answer.equal_values == primitive_equal(L,R)
                assert answer.equal_magnitudes == primitive_equal(dense_square(L),dense_square(R))
            global_count += 1
    power = 10**1000+1
    # Exact conjugate magnitudes and the compensated monomial phase.
    assert compare_products(23,2,[(1,power)],[(10,power)]).equal_magnitudes
    compensated = compare_products(23,2,[(1,power)],[(10,power)],(1,0),(-1,power))
    assert compensated.equal_values and compensated.order_multiple%11==0
    print(f"{count} prime-order and {global_count} composite all-root comparisons, "
          "plus 1,001-digit multiplicity, passed.")


if __name__ == "__main__":
    _check()
