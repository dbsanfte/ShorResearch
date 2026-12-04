"""Recover ord_N(p) from the first coefficient of an ordinary trinomial root.

Given a prime p>N+1 with the prime factors of p-1 available, choose a
certified primitive scalar t0 in F_p. In an extension K=F_{p^m}, Q=p^m,
query only u(t)=[X]Y in the unique solution of Y-tY^Q=X in K[X]/(X^N-1).
Since Q-Frobenius permutes exponents by Q mod N, u(t)=1/(1-t^r_m) where
r_m=ord_N(p^m)=r/gcd(r,m), r=ord_N(p). Thus 1-1/u(t)=t^r_m.

For a small prime l dividing Q-1, recover r_m modulo l. If l|p-1, raise
t0^r_m to the (p-1)/l power and compare with powers of t0^((p-1)/l).
Otherwise find a root w of order l by raising a random nonzero field
element to (Q-1)/l, repeating if it becomes 1. Query at t0 and at t0*w
and divide the recovered powers. The quotient is w^r_m. The latter
scalar has order (p-1)*l before exponentiation because the factors have
coprime orders. EVERY queried t has order at least p-1>N, ensuring a
unique solution on every exponent cycle. The tiny discrete logarithm
is found by at most l multiplications.

Take consecutive primes through L until their product exceeds N; L=O(log N)
by Chebyshev's estimate. For each small prime l, only valuations of r
through the largest l-power dividing some h-1, h<=L a selected prime,
are needed. At m=(l-1)*l^j, Fermat ensures l|p^m-1, and l divides r_m
iff v_l(r)>j. These tests give the requisite truncated valuations. Then
for each selected prime h take m=h-1, form d=gcd(r,m) using those
valuations, and compute r mod h=d*(r_m mod h) mod h. CRT gives r exactly.
All extension degrees used are <=L^2 (in fact <=L for these scheduled
valuations), and their representations and the binary Q have polynomial
length. Finite-field construction and scalar selection take expected
polynomial bit time. The only conditional operation is extracting [X]Y
in time polynomial in the input bit length. reference_first walks the
actual modular orbit and is intended for checking this reduction.

factor_from_trinomials combines this order calculation with the proved
rough-base sampler in rough_factored_bases.py. Its sampled units have
total variation distance below 1/32 from uniform, and all prime factors
p of the sampled integer exceed the odd input modulus N (hence p>N+1).
Their predecessors are already factored using the nested Kalai sampler.
The lcm of the recovered orders annihilates the sampled unit modulo N.
For an odd input with distinct prime divisors, the squaring ladder has
success probability at least 1/2-1/32 per trial. The verified factor tree
handles primes, powers, even inputs, and repeated factors. Conversely an
integer factoring oracle factors N and phi(N), allowing prime stripping
to recover r_m and hence u(t). This equivalence concerns the fixed first
coefficient. No polynomial-time classical coefficient extractor is known
from this derivation.
"""

from dataclasses import dataclass
from math import gcd,lcm,prod
from random import SystemRandom

from additive_orbit import Field,certified_primitive_scalar,kalai_with_predecessors
from conditional_factoring import is_prime, verified_factor_tree
from rough_factored_bases import rough_factored_base
from sparse_vote_projection import ladder_split


@dataclass(frozen=True)
class FirstCoefficient:
    n: int
    field: Field
    scalar: tuple


def reference_first(query):
    """Exact [X] of Y-tY^Q=X by enumerating the cycle through 1."""
    n,F,t = query.n,query.field,query.scalar
    g = F.size%n
    if gcd(n,g)!=1:
        raise ValueError("expected invertible Frobenius index")
    position,weight = g,t
    while position!=1:
        position = position*g%n
        weight = F.multiply(weight,t)
    denominator = F.add((1,),F.negative(weight))
    if not denominator:
        raise ValueError("equation has no unique solution")
    return F.power(denominator,F.size-2)


def recover_prime_order(n,p,predecessors,first_coefficient,rng=None):
    """The oracle receives FirstCoefficient and returns a canonical tuple in its field."""
    if n<2 or p<=n+1 or gcd(n,p)!=1:
        raise ValueError("expected a prime greater than N+1")
    rng = SystemRandom() if rng is None else rng
    base = (certified_primitive_scalar(p,predecessors,rng),)
    primes,product,candidate = [],1,2
    while product<=n:
        if is_prime(candidate):
            primes.append(candidate)
            product *= candidate
        candidate += 1

    fields,base_powers,residues = {},{},{}

    def read_power(field,scalar):
        u = first_coefficient(FirstCoefficient(n,field,scalar))
        if not u:
            raise ValueError("the first coefficient must be nonzero")
        return field.add((1,),field.negative(field.power(u,field.size-2)))

    def order_mod(degree,ell):
        key = (degree,ell)
        if key in residues:
            return residues[key]
        if degree not in fields:
            field = Field.make(p,degree,rng)
            fields[degree] = field
            base_powers[degree] = read_power(field,base)
        field,value = fields[degree],base_powers[degree]
        if (p-1)%ell==0:
            root = (pow(base[0],(p-1)//ell,p),)
            twisted = field.power(value,(p-1)//ell)
        else:
            if (field.size-1)%ell:
                raise ArithmeticError("required roots of unity absent")
            root = (1,)
            while root==(1,):
                root = field.power(field.nonzero(rng),(field.size-1)//ell)
            twist = read_power(field,field.multiply(base,root))
            twisted = field.multiply(twist,field.power(value,field.size-2))
        power = (1,)
        for i in range(ell):
            if power==twisted:
                residues[key] = i
                return i
            power = field.multiply(power,root)
        raise ValueError("inconsistent root-of-unity images")

    factorizations = {}
    needed = {}
    for h in primes:
        fac = {}
        rem = h-1
        for ell in primes:
            if ell>rem:
                break
            while rem%ell==0:
                fac[ell] = fac.get(ell,0)+1
                rem //= ell
        factorizations[h] = fac
        for ell,degree in fac.items():
            needed[ell] = max(needed.get(ell,0),degree)
    valuations = {}
    for ell,height in needed.items():
        j = 0
        while j<height and order_mod((ell-1)*ell**j,ell)==0:
            j += 1
        valuations[ell] = j
    r,M = 0,1
    for h in primes:
        common = prod(ell**min(v,valuations[ell]) for ell,v in factorizations[h].items())
        residue = common*order_mod(h-1,h)%h
        r += M*((residue-r)*pow(M,-1,h)%h)
        M *= h
    if not 1<=r<n or pow(p,r,n)!=1:
        raise ValueError("CRT order failed verification")
    return r


def factor_from_trinomials(n,first_coefficient,rng=None):
    """Factor every integer n>=2 using only fixed-index ordinary trinomial coefficients."""
    rng = SystemRandom() if rng is None else rng
    def split(modulus):
        while True:
            a,factors,predecessors = rough_factored_base(modulus,rng,kalai_with_predecessors)
            orders = [recover_prime_order(modulus,p,predecessors[p],first_coefficient,rng)
                      for p in sorted(set(factors))]
            multiple = lcm(*orders)
            if pow(a,multiple,modulus)!=1:
                raise ArithmeticError("recovered base-order multiple failed verification")
            hit = ladder_split(modulus,a,2*multiple)
            if hit is not None:
                return hit.equal_block
    return verified_factor_tree(n,split)


def _check():
    from random import Random
    rng = Random(662321)
    calls,mixed,nonconstant,checks = 0,0,0,0
    def counted(query):
        nonlocal calls,mixed,nonconstant
        calls += 1
        mixed += int(query.field.degree>1 and query.field.degree&(query.field.degree-1)!=0)
        nonconstant += int(len(query.scalar)>1)
        return reference_first(query)

    for n in (2,4,7,9,15,21,25,35,45,65,77,85,91,105,143,175,221,257):
        for p in list(v for v in range(n+2,2*n+40) if is_prime(v))[:2]:
            rem,fac = p-1,[]
            for ell in range(2,p):
                while rem%ell==0:
                    fac.append(ell)
                    rem //= ell
            result = recover_prime_order(n,p,fac,counted,rng)
            expect = next(i for i in range(1,n) if pow(p,i,n)==1)
            assert result==expect
            checks += 1
    assert mixed and nonconstant
    cases = {15:[3,5],21:[3,7],33:[3,11],45:[3,3,5],27:[3]*3,30:[2,3,5],31:[31]}
    for n,expected in cases.items():
        assert factor_from_trinomials(n,counted,rng)==expected
    print(f"{checks} prime-base orders recovered by {calls} first-coefficient probes; "
          f"{mixed} probes at non-power-of-two extension degrees, {nonconstant} "
          f"using a scalar outside the prime field. {len(cases)} complete factorizations passed.")


if __name__=="__main__":
    _check()
