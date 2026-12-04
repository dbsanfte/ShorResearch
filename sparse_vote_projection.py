"""Sparse signed counts, collisions modulo prime factors, and folded witnesses.

On a supplied list of exponents, a prime p partitions the positions by
equality of a**x modulo p. A signed score is the sum, over these classes,
of the square of the sum of the signs in the class. Equal partitions give
equal scores for every assignment of signs and every subset. Conversely,
unequal partitions disagree on some pair. With both signs positive (the
half-wave at frequency zero and shift zero), that pair scores 4 in one
field and 2 in the other. The full-list scores alone can agree accidentally.

For any pair, saturating gcd(a**x - a**y, N) gives the product of the full
prime-power components on which the residues agree modulo the prime. A
proper block therefore detects exactly a difference between partitions.
After a split, we build and independently check a degree difference in the
original cyclic binomial defect. Its offset can have magnitude comparable
to N. A sparse pair score is a diagnostic, not a sample from the dense
Fourier law. The ladder can use exponents beyond a prescribed Fourier grid.

For positive even E=2**v*u (u odd), compare exponents 0 and 2**j*u for
0 <= j <= v. For uniform invertible a the first local hit times are
independent across distinct prime divisors by CRT. At p their cumulative
mass through j is gcd(2**j*u,p-1)/(p-1); a final category is 'never'.
The anchored ladder splits unless all times coincide. For odd p every
finite-time mass is at most 1/2: the first subgroup has odd order, and
each later mass is either zero or half the new subgroup's mass. Hence each
category has mass at most max(1/2,1-gcd(E,p-1)/(p-1)). With at least two
distinct prime factors, the split probability is at least the complement
of this maximum for every odd p|N. For p=2, its time is always zero, and
any odd companion's probability of a zero-time hit is at most 1/2.
Scanning arbitrary pairs in the same support can produce additional hits.

At width one the defect is D(c)=(c+1)^N-c^N-1. On a prime field it
vanishes for all c iff p-1 divides N-1. Moreover, on every other prime
field at least 1/3 of the offsets have nonzero defect. Indeed for f(x)=x^N
every nonzero step h has the same failure fraction for f(x+h)=f(x)+f(h),
by scaling x by h. If this were below 1/3, for any u,v there would be
some x where steps u from x, v from x+u, and u+v from x all succeeded.
Then f(u+v)=f(u)+f(v) for all u,v; since f(1)=1 on a prime field, f is
the identity. Conversely that identity holds exactly when p-1 divides N-1.
Thus, given at least two distinct primes, a width-one witness exists iff
some prime field is nonidentity: put c=0 in the other field and choose a
nonzero defect in the first, using CRT. This is existence with at most b
bits in c; it alone does not locate c from N.

If an identity field and a nonidentity field coexist, a uniform offset
is a width-one witness with probability >=1/3. More generally put
d_p=(p-1)/gcd(N-1,p-1). Draw a uniform unit a and uniform t modulo N and
use c=t*(a^(N-1)-1). At p this is zero with probability at least 1/d_p.
At a different nonidentity prime q, independently, the multiplier is
nonzero with probability 1-1/d_q >=1/2, and then c is uniform modulo q.
Thus one masked offset succeeds with probability >=1/(6*d_p). When both
fields are nonidentity this bound remains valid. On these events the
intermediate modular power already exposes a factor by gcd.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from random import SystemRandom

from binomial_projection import folded_defect
from projection_certificate import witness_from_coprime_split


@dataclass(frozen=True)
class PairSplit:
    left: int
    right: int
    equal_block: int


@dataclass(frozen=True)
class FoldedWitness:
    width: int
    offset: int
    highest_degree: int
    lower_degree_block: int


def half_wave_score(modulus, base, exponents, grid, frequency, shift=0):
    """Compute the unnormalized squared histogram on the supplied support."""
    if modulus < 2 or grid < 2 or grid % 2:
        raise ValueError("expected a modulus >= 2 and a positive even grid")
    totals = {}
    for x in exponents:
        if x < 0:
            raise ValueError("expected nonnegative exponents")
        residue = pow(base, x, modulus)
        sign = 1 if (frequency*x + shift) % grid < grid//2 else -1
        totals[residue] = totals.get(residue, 0) + sign
    return sum(count * count for count in totals.values())


def equal_prime_block(n, difference):
    """Take each prime in the gcd to its full multiplicity in n."""
    common = gcd(n, difference)
    return gcd(n, pow(common, n.bit_length(), n))


def sparse_partition_split(n, base, exponents):
    if n < 2:
        raise ValueError("expected n >= 2")
    positions = []
    for x in exponents:
        if x < 0:
            raise ValueError("expected nonnegative exponents")
        positions.append((x, pow(base, x, n)))
    for (x, ax), (y, ay) in combinations(positions, 2):
        block = equal_prime_block(n, ax - ay)
        if 1 < block < n:
            return PairSplit(x, y, block)
    return None


def folded_degree_witness(n, width, offset):
    """Verify strict degree separation over distinct prime fields without factoring."""
    coefficients = folded_defect(n, width, offset)
    for degree in reversed(range(width)):
        block = equal_prime_block(n, coefficients[degree])
        if block != n:
            if block == 1:
                return None
            return FoldedWitness(width, offset, degree, block)
    return None


def sample_width_one(n, rng=None):
    """Try one uniform center and one center formed from a modular power."""
    if n < 2:
        raise ValueError("expected n >= 2")
    rng = SystemRandom() if rng is None else rng
    direct = folded_degree_witness(n, 1, rng.randrange(n))
    if direct is not None:
        return direct
    base = rng.randrange(1, n)
    while gcd(base, n) != 1:
        base = rng.randrange(1, n)
    center = rng.randrange(n) * (pow(base, n-1, n) - 1) % n
    return folded_degree_witness(n, 1, center)


def projection_from_block(n, block):
    if not 1 < block < n or n % block or gcd(block, n // block) != 1:
        raise ValueError("expected a proper coprime divisor block")
    for t in range(1, n.bit_length() + 1):
        for inactive in (block, n // block):
            candidate = folded_degree_witness(n, 1, (t * inactive - 1) % n)
            if candidate is not None:
                return candidate
    width, offset = witness_from_coprime_split(n, block)
    candidate = folded_degree_witness(n, width, offset)
    if candidate is None:
        raise ArithmeticError("constructed projection has equal local degrees")
    return candidate


def sparse_vote_projection(n, base, exponents):
    """Return a disagreeing pair and a verified folded witness, if the support splits."""
    pair = sparse_partition_split(n, base, exponents)
    if pair is not None:
        return pair, projection_from_block(n, pair.equal_block)
    return None


def n_only_exponent(n, bound):
    """lcm(1,...,B) times product(N**j-1, j=1,...,B), using O(B² log N+B log B) bits."""
    if n < 2 or bound < 1:
        raise ValueError("require n >= 2 and a positive bound")
    multiple = power = result = 1
    for j in range(1, bound + 1):
        multiple = lcm(multiple, j)
        power *= n
        result *= power - 1
    return multiple * result


def ladder_exponents(exponent):
    if exponent < 2 or exponent % 2:
        raise ValueError("expected a positive even ladder exponent")
    first = exponent // (exponent & -exponent)
    while first <= exponent:
        yield first
        first *= 2


def ladder_split(n, base, exponent):
    """Check only pairs with exponent zero, using one powering and repeated squaring."""
    if n < 2 or gcd(base, n) != 1:
        raise ValueError("expected a modulus >= 2 and a unit base")
    steps = ladder_exponents(exponent)
    first = next(steps)
    power = pow(base, first, n)
    block = equal_prime_block(n, power - 1)
    if 1 < block < n:
        return PairSplit(0, first, block)
    for step in steps:
        if block == n:
            break
        power = power * power % n
        block = equal_prime_block(n, power - 1)
        if 1 < block < n:
            return PairSplit(0, step, block)
    return None


def ladder_probability(primes, exponent):
    """Exact success for the anchored ladder, supplied the distinct prime divisors."""
    primes = tuple(primes)
    if not primes or len(set(primes)) != len(primes) or min(primes) < 2:
        raise ValueError("expected distinct prime divisors")
    steps = tuple(ladder_exponents(exponent))
    distributions = []
    for p in primes:
        previous = Fraction(0)
        masses = []
        for step in steps:
            cumulative = Fraction(gcd(step, p - 1), p - 1)
            masses.append(cumulative - previous)
            previous = cumulative
        distributions.append([*masses, 1 - previous])
    return 1 - sum(prod(masses) for masses in zip(*distributions))


def sample_ladder_projection(n, exponent, rng=None):
    """One uniform-unit trial using N, returning both checked certificates on success."""
    if n < 2:
        raise ValueError("expected n >= 2")
    rng = SystemRandom() if rng is None else rng
    base = rng.randrange(1, n)
    while gcd(base, n) != 1:
        base = rng.randrange(1, n)
    hit = ladder_split(n, base, exponent)
    if hit is not None:
        return base, hit, projection_from_block(n, hit.equal_block)
    return None


def check():
    from random import Random

    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        for exponent in range(1, p):
            failures = sum((pow(c+1, exponent, p) - pow(c, exponent, p) - 1) % p != 0
                           for c in range(p))
            assert (failures == 0) == ((exponent-1) % (p-1) == 0)
            assert failures == 0 or 3*failures >= p
    assert any(sample_width_one(77, Random(i)) for i in range(16))
    assert all(sample_width_one(561, Random(i)) is None for i in range(16))

    # Equality modulo every prime can still give a proper unsaturated gcd.
    assert gcd(16 - 1, 45) == 15 and sparse_partition_split(45, 16, [0, 1]) is None
    assert sparse_partition_split(45, 4, [0, 1]) == PairSplit(0, 1, 9)
    same_score = (0, 1, 4)
    assert [half_wave_score(p, 2, same_score, 16, 0) for p in (5, 7)] == [5, 5]
    pair, folded = sparse_vote_projection(35, 2, same_score)
    assert pair == PairSplit(0, 4, 5) and folded.lower_degree_block in (5, 7)
    assert (77 - 1) % 6 and (77 - 1) % 10
    cases = ((45, (3, 5)), (77, (7, 11)), (72, (2, 3)), (315, (3, 5, 7)), (81, (3,)))
    checked = 0
    for n, primes in cases:
        units = [a for a in range(1, n) if gcd(a, n) == 1]
        support = (0, 1, 3, 4, 6)
        for base in units:
            relations = [tuple(pow(base, x, p) == pow(base, y, p)
                               for x, y in combinations(support, 2)) for p in primes]
            pair = sparse_partition_split(n, base, support)
            assert (pair is not None) == (len(set(relations)) > 1)
            if pair:
                assert {half_wave_score(p, base, (pair.left, pair.right), 8, 0)
                        for p in primes} == {2, 4}
            else:
                for frequency, shift in ((0, 0), (1, 2), (3, 1)):
                    assert len({half_wave_score(p, base, support, 8, frequency, shift)
                                for p in primes}) == 1
        for exponent in (2, 4, 12, 42, n_only_exponent(n, 3)):
            probabilities = ladder_probability(primes, exponent)
            observed = sum(ladder_split(n, a, exponent) is not None for a in units)
            assert probabilities == Fraction(observed, len(units))
            if len(primes) > 1:
                assert all(probabilities >= min(Fraction(1, 2), Fraction(gcd(exponent, p-1), p-1))
                           for p in primes)
            checked += 1
        if len(primes) > 1:
            trial = None
            rng = Random(n)
            for _ in range(100):
                trial = sample_ladder_projection(n, n_only_exponent(n, 3), rng)
                if trial is not None:
                    break
            assert trial is not None
            base, pair, witness = trial
            defect = folded_defect(n, witness.width, witness.offset)
            degrees = [max((i for i, c in enumerate(defect) if c % p), default=-1) for p in primes]
            assert max(degrees) == witness.highest_degree and min(degrees) < max(degrees)
            assert all((witness.lower_degree_block % p == 0) == (d < max(degrees))
                       for p, d in zip(primes, degrees))
            print(f"N={n}, base={base}, pair={pair}, projection={witness}, local degrees={degrees}")
    fallback = projection_from_block(561, 3)
    assert fallback.width > 1  # Every width-one defect of a Carmichael number is zero.
    print(f"Verified {checked} exact ladder probabilities and a Carmichael fallback {fallback}.")


if __name__ == "__main__":
    check()
