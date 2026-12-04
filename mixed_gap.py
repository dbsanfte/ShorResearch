"""Factor from the small remaining part of a difference of weighted divisors.

For N=pq, choose positive, coprime-to-N weights u,v with k=uv. Put X=up,
Y=vq, d=|X-Y|, S=X+Y. If M divides d and gcd(M,kN)=1, x=X mod M is
an invertible square root of kN modulo M. Since M² divides (X-x)(Y-x),

    S = (kN+x²)/x mod M²,       S-2√(kN) = d²/(S+2√(kN)).

If d/M <= (kN)^(1/4), S is already the first representative of its class
above or equal to 2√(kN). Each representative can be checked by integer
square root of S²-4kN and gcd with N. Only N is needed to run both searches.
An optional K tests all 1<=k<=K at once, covering every corresponding pair
u,v. A divisor discovered by gcd with an auxiliary prime or k is also valid.

mixed_gap_split uses the first L=4 primes by default. For each it takes
the least prime power >= 2^(b/(4L)), b=N.bit_length(), and checks every
subset product. Per k the number of square-root classes checked, summed
over all subsets, is at most 5*3^L since odd prime powers have at most two
unit square roots and powers of two at most four. This is polynomial even
for L=O(log b), provided the supplied auxiliary primes and K are poly(b).

smooth_gap_split searches over exponents as well. Its default prime list
has L=bit_length(b) entries. Fix an integer H>=5 and set t=max(1,floor(
b/(HL))). For each auxiliary prime ell coprime to kN, let s_ell be the
least s>=1 with ell^s>=2^t. Enumerate M=prod ell^(j_ell*s_ell) <= kN,
with all j_ell nonnegative. Their sum is <= log2(kN)/t = O(HL) for a
polynomial K. Thus there are at most binomial(O(HL)+L,L) such moduli.
Each modulus has at most 4*2^L roots. For fixed H, L=O(log b), and
auxiliary primes and candidate counts polynomial in b, all loops,
including root lifting and CRT, take polynomial bit time. The
exponent of the polynomial depends on H and the constant in O(log b).

Let A be the largest divisor of d>0 supported on the selected primes
coprime to kN. Round each valuation in A down to a multiple of s_ell.
One enumerated M has A/M <= 2^(b/H): if t=1 all steps are one; otherwise
ell^(s_ell-1)<2^t for each ell. Also M<=d<=kN. In particular, if
d/A <= N^(1/4-1/H), then d/M <= 2^(1/H) N^(1/4), and the formula above
puts S within M² of 2√(kN). This proves the search succeeds on this class
of distinct semiprimes. The grid and weights are public. For general N
there is no guarantee that any tested gap has this small a remaining part.
"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt


@dataclass(frozen=True)
class MixedGapSplit:
    p: int
    q: int
    left_weight: int
    right_weight: int
    modulus: int
    residue: int
    weighted_sum: int
    sums_tested: int


def _prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def _first_primes(count):
    primes = []
    p = 2
    while len(primes) < count:
        if _prime(p):
            primes.append(p)
        p += 1
    return tuple(primes)


def _least_power(prime, target, degree=1):
    exponent = 1
    power = prime
    while power**degree < target:
        power *= prime
        exponent += 1
    return exponent


def _subsets(primes, bits, limit, slack):
    blocks = [(p, _least_power(p, 1 << bits, 4*len(primes))) for p in primes]
    for size in range(len(blocks)+1):
        yield from combinations(blocks, size)


def _grid(primes, bits, limit, slack):
    t = max(1, bits//(slack*max(1, len(primes))))
    steps = [(p, _least_power(p, 1 << t)) for p in primes]

    def visit(start, remaining, factors):
        yield factors
        for i in range(start, len(steps)):
            prime, step = steps[i]
            scale = prime**step
            budget = remaining//scale
            exponent = step
            while budget:
                yield from visit(i+1, budget, factors+((prime, exponent),))
                exponent += step
                budget //= scale

    yield from visit(0, limit, ())


def _roots(value, p, exponent):
    roots, modulus = (0,), 1
    for _ in range(exponent):
        new_modulus = modulus*p
        roots = tuple(y for x in roots for y in range(x, new_modulus, modulus)
                      if (y*y-value) % new_modulus == 0)
        modulus = new_modulus
        if not roots:
            break
    return roots


def _crt_roots(factors, roots_at):
    roots, modulus = [0], 1
    for prime, exponent in factors:
        power = prime**exponent
        other = roots_at(prime, exponent)
        if not other:
            return 1, ()
        inv = pow(modulus, -1, power)
        roots = [x+modulus*((y-x)*inv % power) for x in roots for y in other]
        modulus *= power
    return modulus, sorted(roots)


def _scan(n, primes, max_multiplier, representatives, slack, moduli):
    if not isinstance(n, int) or n < 3 or n % 2 == 0:
        raise ValueError("expected an odd integer at least 3")
    if not all(isinstance(v, int) and v >= 1 for v in (max_multiplier, representatives)):
        raise ValueError("expected positive integer search budgets")
    primes = tuple(primes)
    if len(set(primes)) != len(primes) or not all(isinstance(p, int) and _prime(p) for p in primes):
        raise ValueError("expected distinct auxiliary primes")
    tested = 0
    for k in range(1, max_multiplier+1):
        for aux in (k, *primes):
            p = gcd(aux, n)
            if 1 < p < n:
                return MixedGapSplit(p, n//p, 1, 1, 1, 0, p+n//p, tested)
        if gcd(n, k) != 1:
            continue
        usable = tuple(p for p in primes if (k*n) % p)
        start = isqrt(4*k*n-1)+1
        roots_at = lru_cache(maxsize=None)(lambda p, e: _roots(k*n, p, e))
        for factors in moduli(usable, n.bit_length(), k*n, slack):
            m, roots = _crt_roots(factors, roots_at)
            for x in roots:
                residue = (k*n+x*x)*pow(x, -1, m*m) % (m*m)
                first = start+(residue-start) % (m*m)
                for j in range(representatives):
                    total = first+j*m*m
                    tested += 1
                    delta = total*total-4*k*n
                    gap = isqrt(delta)
                    if gap*gap != delta or (total+gap) % 2:
                        continue
                    left, right = (total+gap)//2, (total-gap)//2
                    if left % m != x or right % m != x:
                        continue
                    p = gcd(left, n)
                    if 1 < p < n:
                        q = n//p
                        return MixedGapSplit(p, q, left//p, right//q, m, x, total, tested)
    return None


def mixed_gap_split(n, primes=(2, 3, 5, 7), max_multiplier=1, representatives=2):
    """Scan subsets of one public prime power per auxiliary prime."""
    return _scan(n, primes, max_multiplier, representatives, None, _subsets)


def smooth_gap_split(n, primes=None, max_multiplier=1, representatives=2, inverse_slack=8):
    """Scan the quantized prime-power grid with slack exponent 1/inverse_slack."""
    if not isinstance(inverse_slack, int) or inverse_slack < 5:
        raise ValueError("expected inverse_slack >= 5")
    if primes is None:
        if not isinstance(n, int):
            raise ValueError("expected an integer")
        primes = _first_primes(n.bit_length().bit_length())
    return _scan(n, primes, max_multiplier, representatives, inverse_slack, _grid)


def check():
    from conditional_factoring import is_prime
    from dyadic_factor import dyadic_split
    from math import prod

    for value in (1, 5, 17, 41, 77):
        for factors in ((), ((2, 4),), ((3, 3),), ((2, 3), (3, 2), (5, 1))):
            m = prod(p**e for p, e in factors)
            _, got = _crt_roots(factors, lambda p, e: _roots(value, p, e))
            assert list(got) == [x for x in range(m) if (x*x-value) % m == 0]
    grid = [prod(p**e for p, e in f) for f in _grid((2, 3, 5), 12, 200, 8)]
    assert sorted(grid) == [d for d in range(1, 201) if
                            all(d % p for p in range(7, d+1) if _prime(p))]
    n = 1285665004557235206989642686081
    split = mixed_gap_split(n)
    assert split == MixedGapSplit(1141899912011009, 1125899906843009, 1, 1,
                                  1296000, 155009, 2267799818854018, 97)
    assert split.p*split.q == n and is_prime(split.p) and is_prime(split.q)
    assert dyadic_split(n) is None
    quantized = smooth_gap_split(n, primes=(2, 3, 5), inverse_slack=5)
    assert (quantized.p, quantized.q, quantized.modulus, quantized.sums_tested) == (
        split.p, split.q, 648000, 33)
    assert mixed_gap_split(6121603, primes=(), max_multiplier=6, representatives=1) == (
        MixedGapSplit(6067, 1009, 1, 6, 1, 0, 12121, 6))
    assert smooth_gap_split(101*151, primes=(2, 3, 5)).p in (101, 151)
    assert mixed_gap_split(101) is None and smooth_gap_split(103) is None
    print(n, split)


if __name__ == "__main__":
    check()
