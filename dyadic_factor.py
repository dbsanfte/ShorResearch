"""Factor balanced odd semiprimes with a 2-adic relation between their factors.

Only N is required. Write b=N.bit_length(), and default the public search
budgets K and B to b. Select the smallest e>=1 with B*4^e >= ceil(sqrt(N)).
For every odd k with 1<=|k|<=K this finds a split if N=pq, the larger factor
is at most twice the smaller, and p=kq (mod 2^e) in either ordering. Any
stronger congruence also suffices. In particular k=1 allows *arbitrary*
common low bits of p and q; the actual residue and its bit length need
not be supplied. The budgets may instead be any fixed polynomials in b.

Put M=2^e. The odd residue x=p mod M satisfies x²=kN mod M. There are
at most four possible x. Starting with 1 mod 2, lift only candidates x or
x+2^j whose square equals kN modulo 2^(j+1). For the correct x,

    M² | (p-x)(kq-x) = kN - x S + x²,    S=p+kq.

Thus S=(kN+x²)/x mod M², with an ordinary modular inverse because x is
odd. The value of this expression modulo M² is independent of the chosen
lift of x. Both p,q are at most 2 ceil(sqrt(N)). Search this bounded
interval for S with the correct residue; when S²-4kN is a square, its
two signed quadratic roots are p and kq. Verify the decomposition and
the original congruence in integers. This works unchanged for negative k.

In fact the same searches cover u*p=v*q modulo M, where u,v are signed odd
integers coprime to N, with |u*v|<=K. Apply the argument to X=u*p, Y=v*q,
k=u*v, after changing both signs if necessary when k>0. Then XY=kN and
|X+Y|<=2(1+|k|)ceil(sqrt(N)). The gcd of X with N separates p and q
under this coprimality assumption when p and q are distinct primes.

The implementation starts at a larger public e for which the interval
contains at most one candidate S per residue, then descends to the cutoff
above. The total candidate count across exponents is O(b + (1+|k|) B)
per k, by the geometric series for 4^-e. Forward root lifting takes O(b)
steps per k. The bit cost is O(K b+K² B) times a polynomial in the bit
lengths of N,K,B (including inverses, square roots and verifications).
This conclusion is about the promised subfamily. For independent primes
p,q in [X,2X], any such hit requires one of O(K log(2K)) residue classes modulo
a fixed power of two of size >=sqrt(X/B), chosen using the lower edge X.
Counting integers in the progression and restricting to primes bounds
its probability by O(K log(2K) log X (sqrt(B/X)+1/X)); bounded variation of the
bit length changes only constants for the default budgets.
"""

from dataclasses import dataclass
from math import gcd, isqrt


@dataclass(frozen=True)
class DyadicSplit:
    p: int
    q: int
    left_coefficient: int
    right_coefficient: int
    multiplier: int
    exponent: int
    residue: int
    weighted_sum: int
    sums_tested: int


def _roots_by_exponent(value, maximum):
    """Odd square roots modulo 2^e at each e=1,...,maximum."""
    levels = [(), (1,)]
    modulus = 2
    for _ in range(1, maximum):
        lifted = tuple(v for root in levels[-1] for v in (root, root+modulus)
                       if (v*v-value) % (2*modulus) == 0)
        levels.append(lifted)
        modulus *= 2
    return levels


def _least_exponent(bound, budget):
    exponent = 1
    while budget * (1 << (2*exponent)) < bound:
        exponent += 1
    return exponent


def _try_sum(n, k, exponent, x, weighted_sum, tested):
    discriminant = weighted_sum**2 - 4*k*n
    if discriminant < 0:
        return None
    difference = isqrt(discriminant)
    if difference*difference != discriminant or (weighted_sum+difference) % 2:
        return None
    first = (weighted_sum+difference)//2
    second = (weighted_sum-difference)//2
    modulus = 1 << exponent
    if first % modulus != x or second % modulus != x:
        return None
    for left, right in ((first, second), (second, first)):
        p = gcd(left, n)
        if not 1 < p < n:
            continue
        q = n//p
        if right % q:
            continue
        u, v = left//p, right//q
        common = gcd(u, v)
        u, v = u//common, v//common
        if (abs(v), v < 0) < (abs(u), u < 0):
            p, q, u, v = q, p, v, u
        if u < 0:
            u, v = -u, -v
        return DyadicSplit(p, q, u, v, u*v, exponent, u*p % modulus, u*p+v*q, tested)
    return None


def dyadic_split(n, max_multiplier=None, search_budget=None):
    """Return a verified split witness or None for this bounded search on odd n."""
    if not isinstance(n, int) or n < 3 or n % 2 == 0:
        raise ValueError("expected an odd integer >=3")
    kmax = n.bit_length() if max_multiplier is None else max_multiplier
    budget = n.bit_length() if search_budget is None else search_budget
    if not all(isinstance(i, int) and i >= 1 for i in (kmax, budget)):
        raise ValueError("expected positive integer search budgets")
    root_bound = isqrt(n-1)+1
    minimum = _least_exponent(root_bound, budget)
    tested = 0
    searches = []
    for magnitude in range(1, kmax+1, 2):
        for k in (magnitude, -magnitude):
            if minimum >= 3 and (k*n) % 8 != 1:
                continue
            bound = 2*(1+magnitude)*root_bound
            lower = 0 if k > 0 else -bound
            maximum = _least_exponent(bound-lower+1, 1)
            roots = _roots_by_exponent(k*n, maximum)
            searches.append((k, lower, bound, roots))
    largest = max((len(roots)-1 for _, _, _, roots in searches), default=0)
    for exponent in range(largest, minimum-1, -1):
        square = 1 << (2*exponent)
        for k, lower, bound, roots in searches:
            if exponent >= len(roots):
                continue
            for x in roots[exponent]:
                residue = (k*n+x*x)*pow(x, -1, square) % square
                first = lower+(residue-lower) % square
                for weighted_sum in range(first, bound+1, square):
                    tested += 1
                    split = _try_sum(n, k, exponent, x, weighted_sum, tested)
                    if split is not None:
                        return split
    return None


def check():
    from conditional_factoring import is_prime

    for exponent in range(1, 8):
        modulus = 1 << exponent
        for value in range(1, modulus, 2):
            exact = {x for x in range(modulus) if x*x % modulus == value}
            assert set(_roots_by_exponent(value, exponent)[-1]) == exact
            assert len(exact) <= 4
    assert dyadic_split(103) is None
    for n, expected_k in ((2028246884434938728649155048741, 5),
                          (2028241443864804381130961461277, -3),
                          (2028257764565342761201893984929, 1),
                          (2028245312609202941284495862983, 15)):
        split = dyadic_split(n)
        assert split.p*split.q == n and split.multiplier == expected_k
        assert is_prime(split.p) and is_prime(split.q)
        u, v = split.left_coefficient, split.right_coefficient
        assert u*v == expected_k and u*split.p+v*split.q == split.weighted_sum
        assert (u*split.p-v*split.q) % (1 << split.exponent) == 0
        print(n, split)


if __name__ == "__main__":
    check()
