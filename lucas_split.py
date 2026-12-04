"""A quadratic quotient-algebra test for a public exponent E.

Let N be odd with at least two distinct prime divisors. In the algebra
(Z/N)[Z]/(Z²-uZ+1), let V_E(u)=Z^E+Z^(-E). This is a scalar computed
by binary doubling with no division. For uniform u mod N, define

    rho_p(E) = (gcd(E,p-1)+gcd(E,p+1))/(2p).

This is exactly Pr[V_E(u)=2 mod p] for every p|N. In F_(p²) any root
z of Z²-uZ+1 either belongs to F_p^* or lies in the norm-one cyclic
subgroup of size p+1: Frobenius fixes z or takes it to z^-1. Conversely
either group has z+z^-1 in F_p. The event is equivalent to z^E=1.
The two torsion sets have orders gcd(E,p-1), gcd(E,p+1); their common
elements are precisely the inversion-fixed points in the union (1 and,
for even E, -1). Counting inversion orbits therefore gives their sum
of orders divided by two. CRT makes the local events independent even
when N contains prime powers. The probability of a proper prime block is
1-prod_p rho_p-prod_p(1-rho_p). Saturating the gcd gives the complete
power of each prime in the block and hence an explicit CRT idempotent.

Add an ordinary squaring-ladder test with a fresh uniform unit. If **any**
p|N satisfies p-1|E or p+1|E, the combined trial succeeds with probability
at least 1/6. Such a prime has hit probability at least (p-1)/(2p)>=1/3.
A prime q with either neighbor failing to divide E has rho_q<=5/6, since
at least half of the corresponding cyclic group is missed. When distinct
primes of these two kinds exist, write their hit probabilities as x,y.
Then x+y-2xy>=1/6 on [1/3,1] x [0,5/6], by considering the four corners.
If the only qualifying prime of each kind were the same, every other
prime would have both neighbors dividing E and would also qualify as the
first kind. The remaining case is that both neighbors divide E at every
prime. A uniform unit then has local orders dividing E, and two distinct
primes have different 2-adic order valuations with probability >=1/2
(independent cyclic 2-components with maximum atom 1/2). The squaring
ladder isolates a block in this case. Only the orders modulo the primes
are required, so extra powers in N cause no difficulty.

For N=pq with p<q the cheap choices E=N-1,N+1 give common numerators

    G_minus = gcd(p-1,q-1)+gcd(p+1,q+1),
    G_plus  = gcd(p-1,q+1)+gcd(p+1,q-1).

For either exponent the exact trace split rate is x+y-2xy with x=G/(2p)
and y=G/(2q). The count of successful residues is G*(p+q-G)/2. This
gives probability at least G/(8p), since the q+1 summand is a proper
divisor of q+1 and hence y<3/4. It does not require knowing the gcds.

More generally, let eps,delta belong to {-1,+1}. If (p+eps)/gcd(p+eps,q+delta)
has all prime factors <=B, then p+eps divides

    (N-eps*delta) * lcm(1,...,B)^bit_length(N).

Indeed gcd(N-eps*delta,p+eps)=gcd(p+eps,q+delta). Each prime-power
valuation of p+eps is at most bit_length(N); the lcm power supplies even
high multiplicities at small primes. Both exponents can be tried without
knowledge of p,q or any gcd. The shared gcd itself may be large and rough.
For B polynomial in the bit length this construction and both trials
are polynomial time. A split is verified directly. This sufficient
condition is not known to hold for all semiprimes.

For the classical p+1 and higher cyclotomic factoring methods see
H. C. Williams, https://doi.org/10.1090/S0025-5718-1982-0658227-7
and Bach and Shallit, https://doi.org/10.1090/S0025-5718-1989-0947467-1.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm, prod
from random import SystemRandom

from sparse_vote_projection import equal_prime_block, ladder_probability, ladder_split


@dataclass(frozen=True)
class LucasSplit:
    block: int
    idempotent: int


def lucas_trace(u, exponent, n):
    """Compute V_E for E>=0 from adjacent traces using O(log(E+2)) products."""
    if n < 2 or exponent < 0:
        raise ValueError("expected modulus >=2 and nonnegative exponent")
    u %= n
    left, right = 2 % n, u
    for bit in bin(exponent)[2:]:
        middle = (left*right-u) % n
        if bit == "0":
            left, right = (left*left-2) % n, middle
        else:
            left, right = middle, (right*right-2) % n
    return left


def neighboring_exponents(n, smooth_bound=1):
    """Return E_minus and E_plus, optionally covering all small-prime powers."""
    if n < 3 or n % 2 == 0 or smooth_bound < 1:
        raise ValueError("expected an odd modulus >=3 and positive smoothness bound")
    small = 1
    for j in range(2, min(n, smooth_bound)+1):
        small = lcm(small, j)
    smooth_part = small**n.bit_length()
    return (n-1)*smooth_part, (n+1)*smooth_part


def from_block(n, block):
    if not 1 < block < n or n % block or gcd(block, n // block) != 1:
        raise ValueError("expected a proper coprime divisor block")
    cofactor = n // block
    # 1 on the block, 0 on its complement.
    value = cofactor * pow(cofactor, -1, block) % n
    return LucasSplit(block, value)


def split_trial(n, exponent, rng=None):
    """One independent trace/ladder trial using only N and the public E."""
    if n < 3 or n % 2 == 0 or exponent < 1:
        raise ValueError("expected odd N>=3 and a positive exponent")
    rng = SystemRandom() if rng is None else rng
    u = rng.randrange(n)
    block = equal_prime_block(n, lucas_trace(u, exponent, n)-2)
    if 1 < block < n:
        return from_block(n, block)
    while True:
        base = rng.randrange(1,n)
        if gcd(base,n) == 1:
            break
        block = equal_prime_block(n, base)
        if 1 < block < n:
            return from_block(n, block)
    hit = ladder_split(n, base, 2*exponent)
    return from_block(n, hit.equal_block) if hit is not None else None


def local_hit(p, e):
    return Fraction(gcd(e,p-1)+gcd(e,p+1), 2*p)


def check():
    from random import Random
    local = combined = 0
    for p in (3,5,7,11,13,17,19,23,29,31,37,41):
        for e in range(1,49):
            observed = sum(lucas_trace(u,e,p) == 2 for u in range(p))
            assert Fraction(observed,p) == local_hit(p,e)
            local += 1
    for n,primes in ((15,[3,5]),(45,[3,5]),(63,[3,7]),(105,[3,5,7])):
        for e in range(1,49):
            rates = [local_hit(p,e) for p in primes]
            trace_rate = 1-prod(rates)-prod(1-r for r in rates)
            blocks = [equal_prime_block(n,lucas_trace(u,e,n)-2) for u in range(n)]
            assert Fraction(sum(1 < d < n for d in blocks),n) == trace_rate
            for block in set(blocks) - {1,n}:
                result = from_block(n, block)
                assert 1 < result.idempotent < n
                assert pow(result.idempotent,2,n) == result.idempotent
            if any(e % (p+sign) == 0 for p in primes for sign in (-1,1)):
                units = [a for a in range(1,n) if gcd(a,n) == 1]
                ladder_rate = Fraction(sum(ladder_split(n,a,2*e) is not None for a in units),
                                       len(units))
                assert ladder_rate == ladder_probability(primes,2*e)
                assert 1-(1-trace_rate)*(1-ladder_rate) >= Fraction(1,6)
                combined += 1
    n = 59*241
    eminus, eplus = neighboring_exponents(n)
    for e,g in [(eminus,gcd(58,240)+gcd(60,242)),(eplus,gcd(58,242)+gcd(60,240))]:
        hits = sum(1 < equal_prime_block(n,lucas_trace(u,e,n)-2) < n for u in range(n))
        assert 2*hits == g*(59+241-g)
    assert from_block(n,equal_prime_block(n,lucas_trace(4,eplus,n)-2)) == LucasSplit(241,11328)
    rng = Random(846)
    assert any(split_trial(n,eplus,rng) is not None for _ in range(32))
    print(f"Checked {local} local trace counts and {combined} promised combined trials.")
    print("N=14219, E=N+1, u=4 gives factor 241 and CRT idempotent 11328.")


if __name__ == "__main__":
    check()
