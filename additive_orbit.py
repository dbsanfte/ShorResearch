"""Factor given coefficient-zero tests on a four-term additive equation.

Let K=F_Q for Q=p^m and p prime to N. On K[X]/(X^N-1), Frobenius
Y -> Y^Q permutes the exponent positions by multiplication by g=Q mod N.
For r=ord_N(g), all cycles have lengths dividing r. For t in K^*, the
operator Y-tY^Q is invertible precisely when t^r != 1. For e>=0 set
v=g^e mod N and c=t^e. The equation

    Y - t Y^Q = X - c X^v

has the explicit (conceptual) solution sum_(0<=j<e) t^j X^(g^j mod N).
When t^r!=1 this is the unique solution. Its coefficient at index v is
zero for e<r and equals t^(e-r)!=0 for r<=e<2r. Doubling then binary
search returns r from O(log N) yes/no queries. The two RHS monomials can
be combined when v=1. With just X on the right, the unique solution has
coefficient t^(e mod r)/(1-t^r) at index v and has support exactly <g>;
varying t while keeping uniqueness cannot alter that support.

The oracle in this file is total on the consistent generated equations:
it reports whether EVERY solution has zero coefficient at index v. At
e=0 the RHS is zero and v=1. This query returns false exactly when t^r=1,
since the coefficient on that cycle can then vary freely in the kernel.
On unique instances it is simply a query about the unique root. A uniform
t is bad with probability gcd(r,Q-1)/(Q-1)<=N/(Q-1). If working only
with an always-terminating unique-root promise algorithm, arbitrary answers
on rare invalid trials can also be tolerated by limiting retries and
verifying any eventual factor.

For an odd N with at least two distinct primes, sample a uniform a in
[1,N-1] together with its factorization by Kalai's algorithm. A nonunit
gives an immediate split. For each distinct prime p dividing a, choose a
power-of-two degree m with Q=p^m>32N*bit_length(N). Construct F_Q by a
random monic irreducible, and find r=ord_N(Q) using these queries.
Then ord_N(p) divides mr, so the lcm of the answers mr annihilates a.
It is verified directly. The usual squaring ladder splits when the local
2-adic orders differ, with probability >=1/2 among uniform units.
Recursive splitting, exact primality tests and perfect-power extraction
yield complete factoring in expected polynomial bit time CONDITIONAL on
polynomial-time coefficient tests. The degree m is O(log N); log Q and
the number of oracle queries are polynomial in log N. The explicit
reference oracle below walks a cycle and does not meet that time bound.

Kalai's decreasing random chain records its prime entries. Its acceptance
probability for a proposal product z<=B is z/B; accepted z is exactly
uniform on [1,B] and the expected primality-test count is O(log^2 B).
Source: https://doi.org/10.1007/s00145-003-0051-5 .
For the variant kalai_with_predecessors, a uniform chain step s in [1,B]
is 1 with probability 1/B. Otherwise generate s-1 by an independent
ordinary Kalai draw on [1,B-1]. This preserves the outer chain law and
gives its prime entries p along with full factorizations of p-1. One
nested level takes a polynomial expected number of primality tests.
For successors one instead samples a factored y uniformly in [1,B+1]
until y>=2, then takes s=y-1; acceptance is at least 1/2.
For any retained p>N+1, a certified primitive scalar modulo p then has
order >N, guaranteeing uniqueness for every such equation. A uniform
nonzero scalar is primitive with probability phi(p-1)/(p-1), at least
1/(1+log_2 p) by the Euler product and the ith prime being >=i+1.
For degree m>1, Rabin's irreducibility test for monic h is X^Q=X mod h
and gcd(h,X^(p^(m/l))-X)=1 for each prime l|m. At least 1/(2m) of the
monics are irreducible, by counting elements outside the proper subfields.
"""

from dataclasses import dataclass
from math import gcd, lcm, prod
from random import SystemRandom

from conditional_factoring import is_prime, verified_factor_tree
from sparse_vote_projection import ladder_split


def _trim(data):
    values = list(data)
    while values and values[-1]==0:
        values.pop()
    return tuple(values)


def _rem(a,h,p):
    rem = list(a)
    inverse = pow(h[-1],-1,p)
    while len(rem)>=len(h):
        shift = len(rem)-len(h)
        factor = rem[-1]*inverse%p
        for j,c in enumerate(h):
            rem[shift+j] = (rem[shift+j]-factor*c)%p
        while rem and rem[-1]==0:
            rem.pop()
    return tuple(rem)


def _poly_gcd(a,b,p):
    while b:
        a,b = b,_rem(a,b,p)
    return a


@dataclass(frozen=True)
class Field:
    p: int
    modulus: tuple

    @property
    def degree(self):
        return len(self.modulus)-1

    @property
    def size(self):
        return self.p**self.degree

    def add(self,a,b):
        return _trim(((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%self.p
                     for i in range(max(len(a),len(b))))

    def negative(self,a):
        return tuple((-c)%self.p for c in a)

    def multiply(self,a,b):
        if not a or not b:
            return ()
        out = [0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                out[i+j] += u*v
        return _rem(_trim(x%self.p for x in out),self.modulus,self.p)

    def power(self,a,k):
        if k<0:
            raise ValueError("expected a nonnegative exponent")
        result = (1,)
        while k:
            if k%2:
                result = self.multiply(result,a)
            a = self.multiply(a,a)
            k //= 2
        return result

    @classmethod
    def make(cls,p,m,rng):
        if p<2 or m<1:
            raise ValueError("expected prime characteristic and positive degree")
        if m==1:
            return cls(p,(0,1))
        x = (0,1)
        tests = {m//ell for ell in range(2,m+1) if m%ell==0 and is_prime(ell)}
        while True:
            h = (rng.randrange(1,p),)+tuple(rng.randrange(p) for _ in range(m-1))+(1,)
            field = cls(p,h)
            frobenius = x
            for i in range(1,m+1):
                frobenius = field.power(frobenius,p)
                if i in tests:
                    delta = field.add(frobenius,field.negative(x))
                    if len(_poly_gcd(h,delta,p))!=1:
                        break
            else:
                if frobenius==x:
                    return field

    def nonzero(self,rng):
        while True:
            value = _trim(rng.randrange(self.p) for _ in range(self.degree))
            if value:
                return value


@dataclass(frozen=True)
class CoefficientQuery:
    n: int
    field: Field
    t: tuple
    exponent: int
    target: int
    rhs_weight: tuple


def make_query(n,field,t,e):
    """Y-tY^Q = X-rhs_weight*X^target; read its target coefficient."""
    return CoefficientQuery(n,field,t,e,pow(field.size,e,n),field.power(t,e))


def reference_zero(query):
    """Exact all-solutions predicate by explicit O(r) orbit traversal."""
    n,F,t,v,c = query.n,query.field,query.t,query.target,query.rhs_weight
    inverse = pow(F.size,-1,n)
    pos,power,total = v,(1,),()
    while True:
        if pos==1:
            total = F.add(total,power)
        if pos==v:
            total = F.add(total,F.negative(F.multiply(power,c)))
        pos = pos*inverse%n
        power = F.multiply(power,t)
        if pos==v:
            break
    return power!=(1,) and not total


def recover_order(n,field,t,coefficient_zero):
    """None denotes singularity detected by the homogeneous query."""
    if not coefficient_zero(make_query(n,field,t,0)):
        return None
    lo,hi = 0,1
    while coefficient_zero(make_query(n,field,t,hi)):
        lo,hi = hi,2*hi
        if hi>=2*n:
            return None
    while hi-lo>1:
        mid = (hi+lo)//2
        if coefficient_zero(make_query(n,field,t,mid)):
            lo = mid
        else:
            hi = mid
    return hi if pow(field.size,hi,n)==1 else None


def kalai(bound,rng):
    if bound<1:
        raise ValueError("expected a positive bound")
    while True:
        step, value, factors = bound,1,[]
        while step>1:
            step = rng.randrange(1,step+1)
            if is_prime(step):
                value *= step
                factors.append(step)
                if value>bound:
                    break
        if value<=bound and rng.randrange(bound)<value:
            return value,factors


def _kalai_with_neighbors(bound,rng,offset):
    if bound<1:
        raise ValueError("expected a positive bound")
    while True:
        step,value,factors,neighbors = bound,1,[],{}
        while step>1:
            if offset==-1:
                if rng.randrange(step)==0:
                    break
                previous,known = kalai(step-1,rng)
                step = previous+1
            else:
                successor,known = kalai(step+1,rng)
                while successor==1:
                    successor,known = kalai(step+1,rng)
                step = successor-1
            if is_prime(step):
                value *= step
                factors.append(step)
                neighbors[step] = known
                if value>bound:
                    break
        if value<=bound and rng.randrange(bound)<value:
            return value,factors,neighbors


def kalai_with_predecessors(bound,rng):
    """Return uniform a and prime factors, including factorizations of every p-1."""
    return _kalai_with_neighbors(bound,rng,-1)


def kalai_with_successors(bound,rng):
    """Return uniform a and prime factors, including factorizations of every p+1."""
    return _kalai_with_neighbors(bound,rng,1)


def certified_primitive_scalar(p,predecessors,rng):
    """Given the complete prime factorization of p-1, return a primitive element."""
    predecessors = tuple(predecessors)
    if not is_prime(p) or prod(predecessors)!=p-1 or not all(is_prime(q) for q in predecessors):
        raise ValueError("expected a prime and a certified full factorization of its predecessor")
    divisors = sorted(set(predecessors))
    while True:
        scalar = rng.randrange(1,p)
        if all(pow(scalar,(p-1)//q,p)!=1 for q in divisors):
            return scalar


def split_trial(n,coefficient_zero,rng):
    a,factors = kalai(n-1,rng)
    common = gcd(a,n)
    if common>1:
        return common
    multiple = 1
    for p in sorted(set(factors)):
        m = 1
        while p**m<=32*n*n.bit_length():
            m *= 2
        field = Field.make(p,m,rng)
        r = recover_order(n,field,field.nonzero(rng),coefficient_zero)
        if r is None:
            return None
        multiple = lcm(multiple,m*r)
    if pow(a,multiple,n)!=1:
        return None
    hit = ladder_split(n,a,2*multiple)
    return hit.equal_block if hit else None


def factor_with_coefficient_zero(n,coefficient_zero,rng=None):
    """Las Vegas reduction with a total correct coefficient-zero oracle."""
    rng = SystemRandom() if rng is None else rng
    def split(value):
        while True:
            d = split_trial(value,coefficient_zero,rng)
            if d is not None and 1<d<value and value%d==0:
                return d
    return verified_factor_tree(n,split)


def _check():
    from collections import Counter
    from random import Random

    rng = Random(105112)
    for n in (1,2,10,19):
        counts = Counter()
        for _ in range(500*n):
            a,ps = kalai(n,rng)
            assert prod(ps)==a and all(is_prime(p) for p in ps)
            counts[a] += 1
        assert set(counts)==set(range(1,n+1))
        assert all(370<=c<=630 for c in counts.values())
    counts = Counter()
    for _ in range(2000):
        value,ps,predecessors = kalai_with_predecessors(20,rng)
        assert prod(ps)==value and set(ps)==set(predecessors)
        for p,fs in predecessors.items():
            assert prod(fs)==p-1
            t = certified_primitive_scalar(p,fs,rng)
            assert all(pow(t,j,p)!=1 for j in range(1,p-1))
        counts[value] += 1
    assert set(counts)==set(range(1,21)) and min(counts.values())>60
    counts = Counter()
    for _ in range(2000):
        value,ps,successors = kalai_with_successors(20,rng)
        assert prod(ps)==value and set(ps)==set(successors)
        assert all(prod(fs)==p+1 and all(is_prime(v) for v in fs)
                   for p,fs in successors.items())
        counts[value] += 1
    assert set(counts)==set(range(1,21)) and min(counts.values())>60

    checked = 0
    for p,m in ((2,1),(2,2),(2,4),(3,2),(5,2),(7,1),(11,2)):
        field = Field.make(p,m,rng)
        for _ in range(5):
            x = field.nonzero(rng)
            assert field.power(x,field.size-1)==(1,)
        for n in (7,9,11,13,15,17,21,23):
            if gcd(n,p)!=1:
                continue
            g = field.size%n
            r = next(i for i in range(1,n) if pow(g,i,n)==1)
            for t in (field.nonzero(rng),(1,)):
                singular = field.power(t,r)==(1,)
                assert recover_order(n,field,t,reference_zero)==(None if singular else r)
                # Check the canonical particular solution by direct forward updates.
                accum,position,weight = {},1,(1,)
                for e in range(3*r+1):
                    query = make_query(n,field,t,e)
                    assert query.target==position
                    assert reference_zero(query)==(not singular and not accum.get(position,()))
                    accum[position] = field.add(accum.get(position,()),weight)
                    position = position*g%n
                    weight = field.multiply(weight,t)
                    checked += 1
    cases = {2:[2],11:[11],15:[3,5],45:[3,3,5],91:[7,13],
             165:[3,5,11],315:[3,3,5,7],625:[5]*4,1001:[7,11,13]}
    for n,factors in cases.items():
        assert list(factor_with_coefficient_zero(n,reference_zero,rng))==factors
    print(f"{checked} independent coefficient checks, Kalai sampling checks, "
          f"and {len(cases)} complete verified factorizations passed.")


if __name__=="__main__":
    _check()
