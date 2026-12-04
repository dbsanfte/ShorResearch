"""Width and offset witnesses for the original cyclic binomial projection.

With any coprime split of N, a witness can be constructed deterministically
in polynomial time. The modulus may contain repeated prime factors. The
constructed offset has at most N.bit_length() bits and may reveal the split.
To see the width bound, put b=max(128, n.bit_length()). The AKS appendix
of OpenAI's "Exact quantum factoring over a fixed finite gate set" proves
there is a prime r <= b^8 with ord_r(n) > b^2. If the smallest prime p
dividing odd n is <= 8r, the scan stops by width p. At that width and
c=-1 the defect vanishes modulo p because X^p-1=(X-1)^p, p divides n,
and X^n-1 is a multiple of X^p-1. In another prime field choose a
primitive pth root z in the algebraic closure. The defect at z equals
(z-1)^n != 0, since z^n=1.

Otherwise choose any prime q in the active block. If all defects at
width r vanished modulo q for 1 <= a <= 8r, evaluation at X=1 would give
(a+1)^n=1+a^n. Starting at a=1, this forces a^n=a for each tested a.
All local AKS congruences (X+a)^n=X^n+a would then hold. The appendix's
root-counting contradiction uses only these local congruences, q>8r, and
multiplicative independence of q and n. A second prime divisor of n gives
that independence even when n is a perfect power. Thus some tested a is
nonzero in the active block modulo at least one prime. The CRT offset
makes the defect zero on the inactive block and preserves it at that prime.

Conversely, a divergence in local Euclidean degrees gives a proper divisor
at the first nonunit leading coefficient. Thus a general polynomial-time
sampler with inverse-polynomial success on these inputs would factor them.
"""

from itertools import count
from math import gcd, isqrt, prod
from random import Random, SystemRandom

from binomial_projection import folded_defect, gcd_pivot_factor


def witness_from_coprime_split(n, inactive):
    """Return (width, offset) with different degrees in two prime fields.

    The input inactive is a supplied proper divisor coprime to n/inactive.
    """
    if not 1 < inactive < n or n % inactive:
        raise ValueError("expected a proper divisor")
    active = n // inactive
    if gcd(inactive, active) != 1:
        raise ValueError("the divisor and cofactor must be coprime")
    if n % 2 == 0:
        return 1, -1
    crt_multiplier = inactive * pow(inactive, -1, active)
    for width in count(1):
        if gcd(width, n) > 1:
            # The first non-coprime width is the smallest prime dividing n.
            return width, -1
        for a in range(1, 8 * width + 1):
            defect = folded_defect(n, width, a)
            common = gcd(active, *defect)
            # Some coefficient survives modulo a prime in the active block.
            # This also handles active moduli containing prime powers.
            if pow(common, active.bit_length(), active) != 0:
                return width, (a * crt_multiplier) % n


def exponent_split(n, base):
    """Find a coprime factor block from the n-1 squaring ladder for a unit."""
    if n < 3 or n % 2 == 0 or gcd(base, n) != 1:
        raise ValueError("expected an odd modulus >= 3 and an invertible base")
    exponent = n - 1
    while exponent % 2 == 0:
        exponent //= 2
    power = pow(base, exponent, n)
    while exponent <= n - 1:
        divisor = gcd(power - 1, n)
        if 1 < divisor < n:
            # Take each prime in the divisor to its full multiplicity in n.
            block = gcd(pow(divisor, n.bit_length(), n), n)
            if block < n:
                return block
        if power == 1:
            break
        power = power * power % n
        exponent *= 2
    return None


def small_width_one(n):
    """Search numerically small offsets directly with no factor advice.

    Suppose p-1 divides n-1 for some prime divisor p, and q-1 does not for
    another q. Bach's small-generator bound under Dirichlet GRH gives a
    unit a <= 3*(log q)^2 outside the kernel of x -> x^(n-1) modulo q.
    If the successive differences of c^n had all been 1 up to a, then
    a^n=a. Some offset therefore splits those two prime fields at width 1.
    """
    if n < 2:
        raise ValueError("expected a modulus >= 2")
    b = n.bit_length()
    previous = 1
    for c in range(1, 3 * b * b + 1):
        current = pow(c + 1, n, n)
        divisor = gcd(current - previous - 1, n)
        if 1 < divisor < n and pow(divisor, b, n) != 0:
            return 1, c
        previous = current
    return None


def sample_projection(n, trials=1, rng=None):
    """Sample a witness using only n, returning None if the trials miss.

    On odd squarefree n with two or more primes and p-1 dividing n-1 for
    some prime p dividing n, each independent trial succeeds with probability
    at least 1/2. This includes all Carmichael numbers. The square-and-gcd
    step already gives a divisor on success. On other odd n there is no
    universal lower bound here.
    """
    if n < 3 or trials < 0:
        raise ValueError("require n >= 3 and a nonnegative trial count")
    if n % 2 == 0:
        return (1, -1) if n & (n - 1) else None
    rng = SystemRandom() if rng is None else rng
    for _ in range(trials):
        base = rng.randrange(1, n)
        while gcd(base, n) != 1:
            base = rng.randrange(1, n)
        block = exponent_split(n, base)
        if block is not None:
            return witness_from_coprime_split(n, block)
    return None


def check():
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    cases = 0
    for i, p in enumerate(primes):
        for q in primes[i + 1:]:
            for n, block in ((p*q, p), (p*q, q), (p*p*q, p*p), (p*q*q, q*q)):
                width, offset = witness_from_coprime_split(n, block)
                b = folded_defect(n, width, offset)
                assert any(x % p for x in b) != any(x % q for x in b)
                cases += 1
    print(f"Verified an entire zero component and a nonzero component in {cases} cases.")
    for n in (91, 561, 1105):
        units = [a for a in range(1, n) if gcd(a, n) == 1]
        hits = sum(exponent_split(n, a) is not None for a in units)
        assert 2 * hits >= len(units)
        print(f"{n}: exponent ladder found a coprime split for {hits}/{len(units)} units.")
    assert small_width_one(19 * 73) == (1, 2)
    assert small_width_one(561) is None

    factors = (526681, 1053361, 1580041)
    n = prod(factors)
    for p in factors:
        assert all(p % d for d in range(2, isqrt(p) + 1))
        assert (n - 1) % (p - 1) == 0
        assert all((p - 1) % width == 0 for width in range(1, 13))
    # The preceding conditions certify blindness at widths 1..12 for ALL
    # offsets by finite-field splitting. At width 13, c=1 already works.
    defect = folded_defect(n, 13, 1)
    degrees = [max(i for i, x in enumerate(defect) if x % p) for p in factors]
    assert degrees == [11, 12, 12] and gcd(defect[-1], n) == factors[0]
    print(f"{n}: widths 1..12 blind at every offset; width 13, offset 1: {degrees}.")
    witness = sample_projection(n, 20, Random(2026))
    assert witness is not None
    assert gcd_pivot_factor(n, folded_defect(n, *witness)) is not None
    print(f"Known-exponent sampler produced width and offset {witness}.")


if __name__ == "__main__":
    check()
