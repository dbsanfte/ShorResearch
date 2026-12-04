"""A classical factor test using the cubic cyclotomic order Φ₃(p)=p²+p+1.

Given odd N with at least two distinct prime divisors and a positive public
exponent E, a trial returns a proper coprime divisor block and CRT idempotent
with probability at least 3/40 if p−1 or Φ₃(p) divides E for some p|N.
Its expected cost is polynomial in the bit lengths of N and E. Higher
cyclotomic factoring methods already appear in Williams and Judd and in Bach
and Shallit, https://doi.org/10.1090/S0025-5718-1989-0947467-1 .

Pick u and the three coefficients of g independently and uniformly mod N.
Work modulo f_u=X³−uX²−(u+3)X−1. Its automorphism σ takes X to T(X)=
−1−1/X=u+2+uX−X². The identity X³ f_u(T(X))=f_u(X) and T³(X)=X give
this substitution over every Z/N. Both X and X+1 are units by the constant
term and f_u(−1)=1. Test if σ(g^E)=g^E at each prime by taking the gcd
of the three coefficient differences with N and saturating. This computes
the norm-one test on units, and also gives a well-defined test on nonunits.

For p>3 put h=2 if p≡1 (mod 3), else h=0. Every root x≠0,−1 determines
u=(x³−3x−1)/(x²+x). T permutes these roots in triples except for its h
fixed points x²+x+1=0. At a fixed point u=3x, f_u=(X−x)^3. Thus the
numbers of parameters with split, irreducible, and ramified fibres are
(p−2−h)/3, (2p+2−2h)/3, and h. There are no other factorization types.

In the split algebra, σ cycles three field coordinates. Equality occurs if
all three are zero or their nonzero E-th powers agree. This gives exactly
1+(p−1)gcd(E,p−1)² hits out of p³. In the cubic field σ is a nontrivial
Frobenius power, so g^E must be scalar. The quotient of its multiplicative
group by F_p* is cyclic of order Φ₃(p), giving 1+(p−1)gcd(E,Φ₃(p)) hits.
In a ramified fibre let ε=X−x. The action on ε and ε² modulo higher powers
has eigenvalues x and x², respectively, so the fixed subring consists of
scalars. Principal units have exponent p. Hence all (p−1)p² units hit if
p|E, and otherwise precisely p−1 scalar units hit. For the nilpotents the
counts for E=1, E=2, and E≥3 are 1, p, and p² respectively.

After trial division through 11 all primes are at least 13. Each unramified
type occurs with probability at least 1/5. Conditional on that type, g is
a unit with probability at least (12/13)^3>3/4. If the corresponding order
divides E, all units hit. If it does not, at most half the units hit by the
cyclic group counts. Thus a prime with either order dividing E has hit rate
x≥3/20. A prime with either order failing to divide E has hit rate y≤37/40.
At distinct primes these events are independent by CRT, even for nonsquarefree
N. Their disagreement probability x+y−2xy is at least 3/40 by evaluating the
four corners. If only one prime is incomplete, each other prime is fully
covered and can play the role of the covered prime. If all primes are fully
covered, their p−1 divide E. At two primes a fresh uniform unit's 2-adic
order valuations differ with probability ≥1/2, since each cyclic 2-group's
valuation distribution has maximum atom 1/2. The ordinary squaring ladder
then separates the primes. This also covers the case where both local
algebra types give near-certain equality at every prime.

For N=pq, p³≡1 mod Φ₃(p), so gcd(Φ₃(p),N³−1)=gcd(Φ₃(p),q³−1). Also
pΦ₃(N)≡(q−1)(q−p) mod Φ₃(p), with p a unit. Public exponents
Φ₃(N) and N³−1 can each be multiplied by a smooth part S. If Φ₃(p)
divided by its gcd with either initial exponent is B-smooth, that augmented
exponent covers it, even when the shared gcd has large prime factors.
The promise need not hold for every N.
"""

from itertools import product
from math import gcd, lcm
from random import SystemRandom

from conditional_factoring import verified_factor_tree
from lucas_split import from_block, split_trial as lucas_trial
from sparse_vote_projection import equal_prime_block, ladder_split


def multiply(left, right, n, u):
    terms = [0] * 5
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            terms[i+j] += a*b
    for d in (4, 3):
        terms[d-1] += terms[d]*u
        terms[d-2] += terms[d]*(u+3)
        terms[d-3] += terms[d]
    return tuple(v % n for v in terms[:3])


def ring_power(g, e, n, u):
    if e < 0:
        raise ValueError("expected nonnegative exponent")
    result = (1, 0, 0)
    while e:
        if e & 1:
            result = multiply(result, g, n, u)
        e >>= 1
        if e:
            g = multiply(g, g, n, u)
    return result


def sigma(g, n, u):
    y = (u+2, u, -1)
    square = multiply(y, y, n, u)
    return tuple(((g[0] if i == 0 else 0) + g[1]*y[i] + g[2]*square[i]) % n
                 for i in range(3))


def cubic_block(n, e, u, g):
    if n < 2 or e < 1:
        raise ValueError("expected modulus >=2 and positive exponent")
    power = ring_power(g, e, n, u % n)
    image = sigma(power, n, u % n)
    return equal_prime_block(n, gcd(*(a-b for a, b in zip(power, image))))


def split_trial(n, exponent, rng=None):
    if n < 3 or n % 2 == 0 or exponent < 1:
        raise ValueError("expected odd N>=3 and positive exponent")
    for p in (3, 5, 7, 11):
        if n % p == 0:
            block = equal_prime_block(n, p)
            return from_block(n, block) if block < n else None
    rng = SystemRandom() if rng is None else rng
    block = cubic_block(n, exponent, rng.randrange(n), tuple(rng.randrange(n) for _ in range(3)))
    if 1 < block < n:
        return from_block(n, block)
    while True:
        base = rng.randrange(1, n)
        if gcd(base, n) == 1:
            hit = ladder_split(n, base, 2*exponent)
            return from_block(n, hit.equal_block) if hit else None
        block = equal_prime_block(n, base)
        if block < n:
            return from_block(n, block)


def public_exponents(n, smooth_bound=1):
    if n < 3 or smooth_bound < 1:
        raise ValueError("expected N>=3 and positive smoothness bound")
    small = 1
    for j in range(2, min(n*n+n+1, smooth_bound)+1):
        small = lcm(small, j)
    smooth_part = small**(2*n.bit_length()+1)
    return (n*n+n+1)*smooth_part, (n**3-1)*smooth_part


def factor_with_public_exponents(n, smooth_bound=None, failure_bits=8, rng=None):
    """Return verified prime factors or None using only the integer as arithmetic input.

    Each odd mixed composite m uses E=(m+1)(m^3-1) times the small-prime
    powers from public_exponents. If some prime p|m has p-1, p+1, or
    p^2+p+1 dividing E, one pair of independent tests splits m with
    probability at least 3/40. Ten pairs miss with probability below 1/2.
    If this local condition holds for every possible mixed node, a union
    bound over fewer than bit_length(n) splits gives failure <=2^-failure_bits
    (in particular under the condition on a semiprime). An uncovered input
    may return None. With the default digit-length bound the expected bit
    cost of one call is polynomial without any coverage assumption.
    """
    if n < 2 or failure_bits < 1 or (smooth_bound is not None and smooth_bound < 1):
        raise ValueError("expected n>=2 and positive bounds")
    rng = SystemRandom() if rng is None else rng
    trials = 10*(failure_bits + n.bit_length().bit_length())

    def split(m):
        bound = m.bit_length() if smooth_bound is None else smooth_bound
        exponent = (m+1)*public_exponents(m, bound)[1]
        for _ in range(trials):
            hit = lucas_trial(m, exponent, rng) or split_trial(m, exponent, rng)
            if hit is not None:
                return hit.block
        return None

    return verified_factor_tree(n, split)


def local_counts(p, e):
    """Count g's giving equality per fibre. Keys are the numbers of F_p-roots."""
    ramified_units = (p-1)*(p*p if e % p == 0 else 1)
    nilpotents = 1 if e == 1 else p if e == 2 else p*p
    return {3: 1+(p-1)*gcd(e, p-1)**2,
            0: 1+(p-1)*gcd(e, p*p+p+1),
            1: ramified_units+nilpotents}


def check():
    from collections import Counter
    from random import Random

    checks = 0
    primes = (5, 7, 11, 13, 17, 19)
    for p in primes:
        fibres = [sum((x**3-u*x*x-(u+3)*x-1) % p == 0 for x in range(p)) for u in range(p)]
        h = 2 if p % 3 == 1 else 0
        assert Counter(fibres) == Counter({3: (p-2-h)//3, 1: h, 0: (2*p+2-2*h)//3})
        for roots in set(fibres):
            u = fibres.index(roots)
            assert sigma(sigma(sigma((0, 1, 0), p, u), p, u), p, u) == (0, 1, 0)
            if p > 11:
                continue
            for e in {1, 2, 3, p-1, p, p*p+p+1}:
                observed = sum(cubic_block(p, e, u, g) == p for g in product(range(p), repeat=3))
                assert observed == local_counts(p, e)[roots]
                checks += 1

    n = 23*317
    e, _ = public_exponents(n)
    for p, q in product(primes, repeat=2):
        phi = p*p+p+1
        first, second = public_exponents(p*q)
        assert (p*first - (q-1)*(q-p)) % phi == 0
        assert gcd(phi, second) == gcd(phi, q**3-1)
    assert e % (23**2+23+1) == 0
    assert all(v % order for v in (e, 2*e, n-1, n+1) for order in (22, 24, 316, 318))
    g = (0, 1, 0)
    u = 0
    hit = from_block(n, cubic_block(n, e, u, g))
    assert (hit.block, hit.idempotent) == (23, 2853)
    assert pow(hit.idempotent, 2, n) == hit.idempotent
    rng = Random(79)
    for n, p, q in ((23*317, 23, 317), (13**2*17, 13, 17)):
        for _ in range(32):
            u0, e0 = rng.randrange(n), rng.randrange(1, 1000)
            g0 = tuple(rng.randrange(n) for _ in range(3))
            loc_p = cubic_block(p, e0, u0, g0) == p
            loc_q = cubic_block(q, e0, u0, g0) == q
            assert cubic_block(n, e0, u0, g0) == (n//q if loc_p else 1)*(q if loc_q else 1)
        hit0 = next(h for _ in range(200) if (h := split_trial(n, p*p+p+1, rng)))
        assert pow(hit0.idempotent, 2, n) == hit0.idempotent
    for n, expected in ((7291, [23,317]), (14219, [59,241]),
                        (2**4*13**2*17, [2,2,2,2,13,13,17]),
                        (76441244001377404782421093628801329,
                         [276480001935360001, 276480191935361329])):
        assert factor_with_public_exponents(n, smooth_bound=5, rng=rng) == expected
    print(f"Verified {checks} exhaustive local equality counts and 64 CRT comparisons.")
    print(f"N=7291, E={e}, u={u}, g=X gives factor {hit.block}, idempotent {hit.idempotent}.")


if __name__ == "__main__":
    check()
