"""Factor conditionally from equality of two coefficients of any Frobenius antiderivative.

For prime p coprime to N set g=p mod N, r=ord_N(p), and v=g^e.
In F_p[X]/(X^N-1) every solution of Y-Y^p=X-X^v has the same
difference [X]Y - [X^(g^floor(e/2))]Y. The kernel is precisely the
vectors constant on each permutation cycle, and both indices lie on the
same cycle. A particular solution is sum_(j=0)^(e-1) X^(g^j mod N).
For 1<=e<r its two coefficients are both 1. For r<e<2r the first is 2
and the second 1: e-r<=floor(e/2)<r. Their difference is nonzero even
in characteristic 2. At e=r the coefficients agree, but g^e=1 detects
this case by ordinary modular powering. The recovery routine first
doubles e and then bisects strictly below 2r. It handles r=1 directly.

Kalai sampling supplies a uniform a in [1,N-1] together with its prime
factors. A nonunit yields a gcd immediately. For a unit a, the lcm of the
orders of all its distinct prime factors annihilates a. Fresh uniform
units split an odd mixed composite via the standard squaring ladder
with probability at least 1/2. Exact primality and prime-power handling
give complete factoring, in expected polynomial bit time if the equality
oracle runs in polynomial time. No extension field, scalar parameter,
special selection of primes, or uniqueness of Y is used. The reference
evaluator explicitly traverses the orbit and has exponential worst-case
bit complexity. See https://doi.org/10.1007/s00145-003-0051-5 for Kalai.

Index symmetry can turn the difference into the coefficient [X] of
Y(X)-Y(X^h), where h=g^(-floor(e/2)) mod N is efficiently computed.
The arbitrary solution's single untreated coefficient by itself carries
no invariant information: the orbit indicator may be added with any
scalar. The transformation annihilates this kernel. The two-index
comparison above remains its exact underlying observable.

A different single-index normalization works when p>N. Define Y to be
fixed by Frobenius with X-Y=Z-Z^p for some Z. On each cycle the image
of I-P consists exactly of the coefficient vectors summing to zero.
Every cycle length is invertible in F_p, so Y is unique: it is the
cyclewise average of X, and [X]Y=1/r in F_p. Inverting that one field
element gives r as an ordinary integer. No twist, extension, or factors
of p+/-1 are needed. The rough-base sampler from rough_factored_bases.py
supplies large prime factors for the corresponding all-input reduction.
For small p dividing r, the system is inconsistent on the marked cycle
because it would require r*[X]Y=1 in F_p. This conditioned normalization
is an additional equation, unlike the raw first coefficient of an
arbitrary solution above.
"""

from dataclasses import dataclass
from math import gcd,lcm
from random import SystemRandom

from additive_orbit import kalai
from conditional_factoring import is_prime,verified_factor_tree
from rough_factored_bases import rough_factored_base
from sparse_vote_projection import ladder_split


@dataclass(frozen=True)
class ArcQuery:
    modulus: int
    characteristic: int
    endpoint: int
    second_index: int


def recover_order(n,p,coefficients_equal):
    if n<2 or not is_prime(p) or gcd(n,p)!=1:
        raise ValueError("expected a prime coprime to the modulus")
    g = p%n
    if g==1:
        return 1

    def compare(e):
        endpoint = pow(g,e,n)
        if endpoint==1:
            return 0
        query = ArcQuery(n,p,endpoint,pow(g,e//2,n))
        return -1 if coefficients_equal(query) else 1

    lo,hi = 1,2
    while True:
        side = compare(hi)
        if side==0:
            return hi
        if side>0:
            break
        lo,hi = hi,2*hi
        if hi>=2*n:
            raise ValueError("inconsistent arc comparisons")
    while hi-lo>1:
        mid = (hi+lo)//2
        side = compare(mid)
        if side==0:
            return mid
        if side<0:
            lo = mid
        else:
            hi = mid
    raise ValueError("comparisons failed to identify the modular return")


def reference_equal(query):
    """Forward substitution with an arbitrary constant gauge on the marked cycle."""
    n,p = query.modulus,query.characteristic
    pos,level = 1,0
    first=second=None
    while True:
        # Coefficients solve y_i - y_(i/p) = 1_{i=1}-1_{i=endpoint}.
        level = (level+int(pos==1)-int(pos==query.endpoint))%p
        if pos==1:
            first = level
        if pos==query.second_index:
            second = level
        pos = pos*p%n
        if pos==1:
            break
    if second is None or level!=0:
        raise ValueError("expected endpoint and query index on the marked cycle")
    return first==second


def factor_from_arcs(n,coefficients_equal,rng=None):
    rng = SystemRandom() if rng is None else rng
    def split(modulus):
        while True:
            a,primes = kalai(modulus-1,rng)
            common = gcd(modulus,a)
            if common>1:
                return common
            orders = [recover_order(modulus,p,coefficients_equal) for p in sorted(set(primes))]
            multiple = lcm(*orders)
            if pow(a,multiple,modulus)!=1:
                raise ValueError("base-order multiple failed verification")
            hit = ladder_split(modulus,a,2*multiple)
            if hit:
                return hit.equal_block
    return verified_factor_tree(n,split)


def factor_from_orbit_average(n,first_coefficient,rng=None):
    """first_coefficient(N,p) returns [X]Y under the fixed/coboundary normalization."""
    rng = SystemRandom() if rng is None else rng
    def split(modulus):
        while True:
            a,primes = rough_factored_base(modulus,rng)
            orders = []
            for p in sorted(set(primes)):
                u = first_coefficient(modulus,p)
                if not 0<u<p:
                    raise ValueError("the orbit average must be nonzero")
                r = pow(u,-1,p)
                if r>=modulus or pow(p,r,modulus)!=1:
                    raise ValueError("orbit average did not give a verified order")
                orders.append(r)
            multiple = lcm(*orders)
            if pow(a,multiple,modulus)!=1:
                raise ValueError("base-order multiple failed verification")
            hit = ladder_split(modulus,a,2*multiple)
            if hit:
                return hit.equal_block
    return verified_factor_tree(n,split)


def _check():
    from random import Random
    rng = Random(191128)
    checks,queries = 0,0
    def counted(query):
        nonlocal queries
        queries += 1
        return reference_equal(query)
    for n in range(2,100):
        for p in (2,3,5,7,11,13,17,23,37,59,101):
            if gcd(n,p)!=1:
                continue
            r = next(i for i in range(1,n) if pow(p,i,n)==1)
            assert recover_order(n,p,counted)==r
            for e in (1,max(1,r-1),r,r+1,2*r-1):
                k = e//2
                q = ArcQuery(n,p,pow(p,e,n),pow(p,k,n))
                # The endpoint integration and the particular forward sum are independent.
                s1 = sum(pow(p,j,n)==1 for j in range(e))
                s2 = sum(pow(p,j,n)==q.second_index for j in range(e))
                assert reference_equal(q)==((s1-s2)%p==0)
            checks += 1
    def reference_average(n,p):
        orbit = [1]
        x = p%n
        while x!=1:
            orbit.append(x)
            x = x*p%n
        # Verify Y fixed and propagate a witness Z for X-Y on the marked cycle.
        weight = pow(len(orbit),-1,p)
        z = 0
        for x in orbit:
            z = (z+int(x==1)-weight)%p
        assert z==0
        return weight
    tests = {15:[3,5],21:[3,7],27:[3,3,3],30:[2,3,5],33:[3,11],
             45:[3,3,5],77:[7,11],175:[5,5,7],1001:[7,11,13]}
    for n,expected in tests.items():
        assert factor_from_arcs(n,counted,rng)==expected
        if n<=45:
            assert factor_from_orbit_average(n,reference_average,rng)==expected
    print(f"{checks} exact orders, {queries} coefficient comparisons, nine arc factorizations "
          "and six fixed orbit-average factorizations passed.")


if __name__=="__main__":
    _check()
