"""Factor every N>=2 given the anonymous pooled-denominator source for N.

The only oracle is sample_denominator(N) from robust_fourier.py. Its draws
must be independent, with overlap at least 1/H with the ideal denominator
law pooled over uniform units modulo the ORIGINAL N. No query uses a proper
divisor as modulus. H is a supplied integer bound, polynomial in bit length
for the conditional polynomial-time conclusion.

One round draws a fresh exponent E with pooled_denominator_multiple at
failure exponent 2. Thus lambda(N) divides E with probability >=3/4.
Every divisor m of N then satisfies lambda(m)|E: reduction of units to
modulo m is surjective, by lifting each prime-power component using CRT.
Process a factor tree, stripping twos, recognizing primes, and replacing
any perfect power by its root while recording multiplicity. Every remaining
odd composite has at least two distinct primes. Given a uniform unit, its
2-adic local order valuations differ at two primes with probability >=1/2;
the squaring ladder for 2E then splits. A nonunit strictly between 0 and m
already gives a proper gcd. Each fixed-length random draw below uses
bit_length(m) bits; at least half its values lie in [1,m) for these odd m.
Thus every draw gives a proper divisor with probability >=1/4 when E is
good, even conditioned on previous successful splits. The cap of
4*(bit_length(bit_length(N))+2) draws at a node makes its failure
probability <=1/(4*bit_length(N)). There are at most bit_length(N)
binary splits, since the product of the leaves is N and each is >=2.
A union bound gives success >=3/4 conditional on E being good. One full
round therefore succeeds with probability >=9/16. An unsuccessful round
restarts the tree with fresh draws at N. The bounded version returns None
with probability <=2^(-f) after f rounds. The Las Vegas version takes
fewer than two rounds in expectation. Both return only deterministic
primes with verified product. Local work, random bits and oracle calls
per round are polynomial in log N and H. These costs assume each supplied
oracle call takes polynomial time. No general classical source is supplied.

For N<2^64 the primality test uses the first twelve prime Miller-Rabin
bases. Sorenson and Webster, Theorem 1.1, showed the first simultaneous
strong pseudoprime is larger (https://doi.org/10.1090/mcom/3134).
Larger candidates that pass those bases go through deterministic AKS.
The fallback searches for ord_r(N)>b^2, b=bit_length(N), and tests at
least floor(sqrt(phi(r))*log_2 N) shifts. This strengthens the thresholds
in Agrawal, Kayal and Saxena (https://doi.org/10.4007/annals.2004.160.781).
A suitable r is polynomial in b: all bad primes not dividing N divide
prod_{k<=b^2}(N^k-1), whose log is O(b^5); the log product of primes
through x grows linearly in x. Consequently the explicit fallback runs
in polynomial bit time, although it is intended as a correctness fallback.
"""

from math import gcd, isqrt, prod
from random import SystemRandom

from binomial_projection import folded_defect
from robust_fourier import pooled_denominator_multiple
from sparse_vote_projection import ladder_split


_PRIME_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def perfect_power(n):
    """Return one exact (root, exponent>=2) with root>=2, or None."""
    if n < 4:
        return None
    root = isqrt(n)
    if root * root == n:
        return root, 2
    bits = n.bit_length()
    for exponent in range(3, bits, 2):
        lo = 1 << ((bits - 1) // exponent)
        hi = 1 << ((bits + exponent - 1) // exponent)
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if mid ** exponent <= n:
                lo = mid
            else:
                hi = mid
        if lo ** exponent == n:
            return lo, exponent
    return None


def _aks_is_prime(n):
    """Deterministic AKS, including the prime-power and small-divisor steps."""
    if n < 2 or perfect_power(n) is not None:
        return False
    bits = n.bit_length()
    r = 2
    while r < n:
        divisor = gcd(n, r)
        if divisor > 1:
            return False
        # A multiplicative order mod r is always smaller than r.
        if r > bits * bits:
            power = 1
            for _ in range(bits * bits):
                power = power * n % r
                if power == 1:
                    break
            else:
                break
        r += 1
    if r == n:
        return True
    shift_limit = bits * (1 + isqrt(r - 1))
    for a in range(1, shift_limit + 1):
        defect = folded_defect(n, r, a)
        # The AKS subtrahend at degree zero is a, while folded_defect used a^n.
        defect[0] = (defect[0] + pow(a, n, n) - a) % n
        if any(defect):
            return False
    return True


def is_prime(n):
    """Deterministic for every input size."""
    if n < 2:
        return False
    for p in _PRIME_BASES:
        if n % p == 0:
            return n == p
    odd = n - 1
    twos = 0
    while odd % 2 == 0:
        odd //= 2
        twos += 1
    for a in _PRIME_BASES:
        x = pow(a, odd, n)
        if x in (1, n - 1):
            continue
        for _ in range(twos - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return n < 2**64 or _aks_is_prime(n)


def _bounded_split(n, exponent, draws, rng):
    for _ in range(draws):
        a = rng.getrandbits(n.bit_length())
        if not 0 < a < n:
            continue
        divisor = gcd(a, n)
        if divisor > 1:
            return divisor
        hit = ladder_split(n, a, 2 * exponent)
        if hit is not None:
            return hit.equal_block
    return None


def verified_factor_tree(n, split):
    """Peel prime powers, apply split to odd mixed composites and verify the leaves."""
    if n < 2:
        raise ValueError("expected an integer >=2")
    pending = [(n, 1)]
    factors = []
    while pending:
        m, multiplicity = pending.pop()
        if m % 2 == 0:
            twos = (m & -m).bit_length() - 1
            factors.extend([2] * (twos * multiplicity))
            m >>= twos
        if m == 1:
            continue
        if is_prime(m):
            factors.extend([m] * multiplicity)
            continue
        power = perfect_power(m)
        if power is not None:
            root, degree = power
            pending.append((root, degree * multiplicity))
            continue
        divisor = split(m)
        if divisor is None:
            return None
        if not 1 < divisor < m or m % divisor:
            raise ArithmeticError("invalid split in factor tree")
        pending.extend(((divisor, multiplicity), (m // divisor, multiplicity)))
    factors.sort()
    if prod(factors) != n or not all(is_prime(p) for p in set(factors)):
        raise ArithmeticError("prime-factor verification failed")
    return factors


def _factor_tree(n, exponent, draws, rng):
    def split(m):
        return None if exponent is None else _bounded_split(m, exponent, draws, rng)
    return verified_factor_tree(n, split)


def factor_from_pooled_denominators(n, sample_denominator, inverse_overlap,
                                   failure_bits=8, rng=None):
    """Return sorted prime factors with multiplicity, or None on bounded failure.

    Set failure_bits=None for Las Vegas retries until complete, under the
    same original-modulus source promise. The fresh splitting randomness
    (rng.getrandbits) is independent of the supplied oracle randomness.
    """
    if not isinstance(n, int) or n < 2:
        raise ValueError("expected integer n >= 2")
    if not isinstance(inverse_overlap, int) or inverse_overlap < 1:
        raise ValueError("expected positive integer inverse overlap")
    if failure_bits is not None and (not isinstance(failure_bits, int) or failure_bits < 1):
        raise ValueError("expected positive integer failure exponent or None")
    rng = SystemRandom() if rng is None else rng
    draws = 4 * (n.bit_length().bit_length() + 2)
    factors = _factor_tree(n, None, draws, rng)
    rounds = 0
    while factors is None and (failure_bits is None or rounds < failure_bits):
        exponent = pooled_denominator_multiple(n, sample_denominator, inverse_overlap, 2)
        factors = _factor_tree(n, exponent, draws, rng)
        rounds += 1
    return factors


def check():
    from math import lcm
    from random import Random

    def trial_prime(n):
        return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))

    for n in range(5000):
        assert is_prime(n) == trial_prime(n)
    for n in (*range(2, 100), 127, 509, 983, 1009 * 1013):
        assert _aks_is_prime(n) == trial_prime(n)
    assert not is_prime(3825123056546413051)
    assert is_prime(2**64 - 59)
    assert not is_prime((2**61 - 1) ** 3)

    def no_source(_n):
        raise AssertionError("primes and pure prime powers need no source")

    prime = 2**61 - 1
    for n, factors in ((2, [2]), (509, [509]), (2**35, [2]*35),
                       (3**25, [3]*25), (2**8 * 13**7, [2]*8 + [13]*7),
                       (prime**3, [prime]*3)):
        assert factor_from_pooled_denominators(n, no_source, 1) == factors

    class ScriptedBits:
        def __init__(self, skip):
            self.skip = skip
            self.rng = Random(8321)

        def getrandbits(self, k):
            if self.skip:
                self.skip -= 1
                return 0
            return self.rng.getrandbits(k)

    n = 2**3 * 11**3 * 23**2 * 607**2
    expected = [2]*3 + [11]*3 + [23]*2 + [607]*2
    lam = lcm(2, 10 * 11**2, 22 * 23, 606 * 607)
    source_rng = Random(77621)
    source_moduli = []

    def source(m):
        # Known factors are used only to instantiate the independent ideal test oracle.
        assert m == n
        source_moduli.append(m)
        a = source_rng.randrange(1, m)
        while gcd(a, m) != 1:
            a = source_rng.randrange(1, m)
        order = lam
        for p in (2, 3, 5, 11, 23, 101, 607):
            while order % p == 0 and pow(a, order // p, m) == 1:
                order //= p
        j = source_rng.randrange(order)
        return order // gcd(j, order)

    draws = 4 * (n.bit_length().bit_length() + 2)
    batch = 2 * (n.bit_length().bit_length() + 2)
    for failure_bits in (8, None):
        source_moduli.clear()
        result = factor_from_pooled_denominators(n, source, 1, failure_bits, ScriptedBits(draws))
        assert result == expected and len(source_moduli) >= 2 * batch
    source_moduli.clear()
    assert factor_from_pooled_denominators(n, source, 1, 2, ScriptedBits(2 * draws)) is None
    assert len(source_moduli) == 2 * batch
    # A perfect power of a composite base must still split the base.
    n = (11 * 23) ** 3
    lam = lcm(10 * 11**2, 22 * 23**2)
    assert factor_from_pooled_denominators(n, source, 1, 8, Random(554)) == [11]*3 + [23]*3
    print("Verified deterministic primality, AKS, perfect powers, repeated factors, "
          "bounded failure and fresh original-modulus retries.")


if __name__ == "__main__":
    check()
