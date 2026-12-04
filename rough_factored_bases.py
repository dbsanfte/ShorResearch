"""Reduce factoring to one fixed coefficient per prime of a sampled base.

Sample m uniformly from the N-rough integers in [1,X] with its complete
prime factorization (N-rough here means every prime factor is >N). For
X with O(log^2 N) bits as below, m mod N is within 1/32 of a uniform
unit. In particular a standard modular order splitting trial has constant
success. Each prime p of m is >N. Use the field F_(p²) and P(Y)=Y^(p²)
on its polynomial ring modulo X^N-1. Choose t of order p+1. A single
coefficient query returns v=[X]Z of the unique solution of

  (I-tP)^2 Z = X,  i.e.  Z - 2t Z^(p²) + t² Z^(p⁴) = X.

On the marked orbit r=ord_N(p²), P is an r-cycle and all other cycle
lengths divide r. Put w=t^r!=1, u=1/(1-w). In the square of the geometric
inverse the contribution to [X] comes from indices summing to 0 or r,
so v=(1+(r-1)w)/(1-w)^2. Field conjugation sends w to 1/w, giving
  u = (1+v-v^p)/2,   (v-u)/(u²-u) = r mod p.
This is r as an ordinary integer since 0<r<N<p. A public modular power
test distinguishes order r from 2r for the original base p. To construct
t, record factorizations of p+1 via an inner Kalai sampler at each outer
Kalai step. A random field unit raised to p-1 is uniform in the norm-one
subgroup of order p+1. Check generator status against each known prime
divisor of p+1; the expected number of trials (p+1)/phi(p+1) is polynomial
by the Euler-product estimate below. Every coefficient query is nonsingular.
The running time is expected polynomial in log N conditional on a
polynomial-time coefficient evaluator. The reference evaluator traverses
the orbit and retains the original exponential worst-case cost.

Elementary sieve proof for the base sampler. Write b=bit_length(N),
K=32b, X=N^(K+8), and fix a unit residue c. For a squarefree product h
of small primes not dividing N, CRT gives X/(Nh) + error <=1 in the
progression c for the count divisible by h (absolute error). Apply the
even and odd Bonferroni truncations through levels K and K-1. Across
both truncations the rounding error per class, after normalizing by X/N,
is <=2N^(K+1)/X for N>=3 (the number of subsets is <=sum_(j<=K)N^j).
The corresponding independent Bernoulli model has survival probability
V=prod_(p<=N,p∤N)(1-1/p). The two truncations differ by at most
  (sum_(p<=N) 1/p)^K / K! <= (e*log(N)/K)^K <= (1/8)^K
using sum_{i=2}^N 1/i<=log(N). Therefore each unit class count is
(X/N)*(V+err), |err| <= 2/N^7+8^(-K). Telescoping the product over
all integers 2..N gives V>=1/N. The relative error is <1/64 for N>=3,
so normalizing over the unit classes costs <1/32 TV.

For efficient rejection a stronger bound follows from the Euler product
at s=1+1/log(N): sum_{p<=N}1/p <= e log(zeta(s)) <= e log(1+log N).
Since -log(1-1/p)<=2/p, the product over all p<=N is at least
(1+log N)^(-2e). This product equals (phi(N)/N)*V. Hence accepting a
uniform factored integer takes an expected polynomial number of trials.
Kalai's exact sampler is implemented in additive_orbit.py, see
https://doi.org/10.1007/s00145-003-0051-5 . When N itself is small
enough to enumerate its small primes in polynomial bit time, use an
exact CRT box for quicker sampling. Neither branch factors the input.

Matrix evaluation check. Suppose one tries to extract the folded coefficient
by substituting a matrix A over F_Q of dimension at most D, with A^N=I
so that evaluation descends to the quotient. Take L=lcm(1,...,D) and
compute h=gcd(N,Q^L-1) using modular powering. Every eigenvalue of A
lies in some extension of degree at most D, hence in F_(Q^L), and its
order divides h. Since char(F_Q)=p>N, X^N-1 is separable and A is
diagonalizable over the closure. If h=1 then every allowed A is I.
A proper h factors N outright. If h=N then L is already an order
multiple for Q modulo N. This includes point evaluations in algebras or
nonreduced rings of dimension <=D by their regular matrix representation.
It gives a deterministic factor-or-order test in poly(D,log Q,log N)
before constructing any test matrices. It is specific to evaluations
respecting X^N=1; coefficient extraction by other operations remains open.
"""

from dataclasses import dataclass
from math import gcd, lcm, prod
from random import SystemRandom

from additive_orbit import Field, kalai, kalai_with_successors
from conditional_factoring import verified_factor_tree
from sparse_phase_zero import _primes
from sparse_vote_projection import ladder_split


def rough_box(n):
    if not isinstance(n, int) or n < 3:
        raise ValueError("expected N >= 3")
    b = n.bit_length()
    if n <= max(48, b*b):
        return n * prod(p for p in _primes(n) if n % p)
    return pow(n, 32*b+8)


def rough_factored_base(n, rng=None, factored_sampler=kalai):
    """Sample a nearly uniform unit with factors >N, retaining sampler metadata."""
    rng = SystemRandom() if rng is None else rng
    bound = rough_box(n)
    while True:
        value, factors, *metadata = factored_sampler(bound, rng)
        if all(p > n for p in factors):
            return (value % n, factors, *metadata)


def matrix_probe(n, q, dimension):
    """Return (h,L); h=1 forces all matrix evaluations of X to be identity.

    q is the size of a finite field of characteristic prime to N.
    """
    if n < 2 or q < 2 or gcd(n,q) != 1 or dimension < 1:
        raise ValueError("expected a coprime field size and a positive dimension")
    length = 1
    for k in range(2,dimension+1):
        length = lcm(length,k)
    return gcd(n,pow(q,length,n)-1), length


def probe_coefficient(query, dimension):
    """Return (proper factor, coefficient). Both None means all D-matrix tests collapse.

    In the full-divisor case L is already completely smooth, so the order and
    coefficient are recovered exactly using only public modular powers.
    """
    n, field, t = query.modulus, query.field, query.scalar
    h, length = matrix_probe(n,field.size,dimension)
    if h < n:
        return (h if h > 1 else None), None
    order = length
    for prime in _primes(dimension):
        while order%prime==0 and pow(field.size,order//prime,n)==1:
            order //= prime
    w = field.power(t,order)
    den = field.add((1,),field.negative(w))
    if not den:
        raise ValueError("singular equation")
    num = field.add((1,),field.multiply(((order-1)%field.p,),w))
    return None,field.multiply(num,field.power(field.power(den,2),field.size-2))


@dataclass(frozen=True)
class CoefficientQuery:
    modulus: int
    field: Field
    scalar: tuple


def prime_order(n, p, successor_factors, coefficient, rng):
    """Use exactly one coefficient query; successor_factors factor p+1."""
    if p <= n or gcd(n,p) != 1 or prod(successor_factors) != p+1:
        raise ValueError("expected a prime above the modulus and its successor factors")
    field = Field.make(p,2,rng)
    while True:
        t = field.power(field.nonzero(rng),p-1)
        if all(field.power(t,(p+1)//l) != (1,) for l in set(successor_factors)):
            break
    v = coefficient(CoefficientQuery(n,field,t))
    twice_u = field.add((1,),field.add(v,field.negative(field.power(v,p))))
    u = field.multiply(twice_u,((p+1)//2,))
    den = field.add(field.multiply(u,u),field.negative(u))
    if not den:
        raise ArithmeticError("inconsistent coefficient")
    r = field.multiply(field.add(v,field.negative(u)),field.power(den,field.size-2))
    if len(r)!=1 or not 0<r[0]<n or pow(p,2*r[0],n)!=1:
        raise ArithmeticError("unverified order from coefficient")
    return r[0] if pow(p,r[0],n)==1 else 2*r[0]


def factor_from_diagonals(n, coefficient, rng=None):
    """Complete factoring reduction with verified splits and exact prime leaves."""
    rng = SystemRandom() if rng is None else rng
    def split(modulus):
        while True:
            a, factors, succ = rough_factored_base(modulus,rng,kalai_with_successors)
            orders = [prime_order(modulus,p,succ[p],coefficient,rng) for p in set(factors)]
            multiple = lcm(*orders)
            if pow(a,multiple,modulus) != 1:
                raise ArithmeticError("base order multiple failed to verify")
            result = ladder_split(modulus,a,2*multiple)
            if result is not None:
                return result.equal_block
    return verified_factor_tree(n, split)


def reference_coefficient(query):
    """Direct forward substitution along one cycle; time linear in its length."""
    n, field, t = query.modulus, query.field, query.scalar
    pos, rhs = 1, [(1,)]
    while (pos := (pos*field.size)%n) != 1:
        rhs.append(())
    r = len(rhs)
    den = field.add((1,),field.negative(field.power(t,r)))
    if not den:
        raise ValueError("singular equation")
    inverse = field.power(den,field.size-2)
    for _ in range(2):
        # Propagate c[j]=rhs[j]+t*c[j-1] around the circle with unknown c[-1].
        end = ()
        for v in rhs:
            end = field.add(v,field.multiply(t,end))
        prev = field.multiply(end,inverse)
        next_rhs = []
        for v in rhs:
            prev = field.add(v,field.multiply(t,prev))
            next_rhs.append(prev)
        rhs = next_rhs
    return rhs[0]


def _check():
    from collections import Counter
    from random import Random
    rng = Random(29096)
    prime_tests = 0
    for n in range(3,60):
        for p in _primes(n+35):
            if p > n:
                expected = next(k for k in range(1,n) if pow(p,k,n)==1)
                rest, factors = p+1, []
                for l in _primes(p+1):
                    while rest%l==0:
                        factors.append(l)
                        rest //= l
                assert prime_order(n,p,factors,reference_coefficient,rng) == expected
                prime_tests += 1
    for n in (3,4,5,6,8,10,12):
        box = rough_box(n)
        counts = Counter(x%n for x in range(1,box+1)
                         if all(x%p for p in _primes(n)))
        assert set(counts)=={x for x in range(n) if gcd(x,n)==1}
        assert len(set(counts.values()))==1
    for n in (15,21,33):
        a, primes = rough_factored_base(n,rng)
        assert all(p>n for p in primes) and prod(primes)%n==a
    assert matrix_probe(35,2,1) == (1,1)
    assert matrix_probe(35,2,3) == (7,6)
    assert matrix_probe(35,2,4) == (35,12)
    # Select all three outcomes for a fixed field and successively larger
    # dimension budgets. For q=53^2 mod 35, the local orders are 2 and 3.
    field = Field.make(53,2,rng)
    query = CoefficientQuery(35,field,(2,))
    assert probe_coefficient(query,1)==(None,None)
    assert probe_coefficient(query,2)==(5,None)
    assert probe_coefficient(query,3)==(None,reference_coefficient(query))
    for n, expected in [(15,[3,5]), (21,[3,7]), (27,[3,3,3]), (33,[3,11]),
                        (45,[3,3,5]), (2*15,[2,3,5])]:
        assert factor_from_diagonals(n,reference_coefficient,rng)==expected
    print(f"{prime_tests} fixed-coefficient order recoveries, seven exact CRT counts and six factorizations passed")


if __name__ == "__main__":
    _check()
