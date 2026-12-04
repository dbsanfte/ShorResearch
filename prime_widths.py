"""Select cyclic projections using N alone. The success bound depends on support.

Let N=pq with p<q prime, and suppose s interior coefficients of (1+X)^N
are nonzero mod p. Let S be their indices. For an offset c which is a unit,
the original exponents surviving mod p are still exactly S, as each original
coefficient is multiplied by c^(N-k).

Try the first 1+(s+1)*N.bit_length() primes as widths. If p is reached,
the folded polynomial modulo p has only its constant bin populated, while
modulo q the interior indices q*j, 1<=j<p, hit every nonzero bin modulo p
exactly once. The top coefficients then differ in vanishing.

Otherwise all tried widths are <p. Some prime width m in the list does
not divide (q-1)*product(k+1 for k in S), since this positive integer is
less than N^(s+1). At that width none of S folds to m-1. Over F_q,
Frobenius gives interior indices q*j with coefficients choose(p,j)*c^(p-j)
as elements of F_q. The top bin has all j equal to one residue mod m and
contains at least one j. Its value on nonzero c is a power of c times a
nonzero polynomial T(c^m), of degree at most floor((p-2)/m). Since m is
coprime to q-1, c^m is uniform on F_q^* for a uniform unit c mod N.
The top bin survives with probability at least 1-floor((p-2)/m)/(q-1).

Consequently one independent uniform unit per width succeeds with probability
at least 1/2 under the stated budget. The widths and time are polynomial in
s and log N. On unrestricted inputs s can be exponential in the bit length.

There is also a deterministic schedule when q - p <= H. Write h = q - p.
In characteristic p, (c+X)^N = (c+X^(p*p))(c+X^p)^h at scalar offsets.
After endpoints are removed, at most 2h interior positions survive. If h>=p,
the width budget below already includes p.

At a good width m<p selected by the preceding counting argument, set Z=X^q
in the cyclic ring over F_q, D=c^m-(-1)^m, and
P=sum((-1)^i c^(m-1-i) Z^i, i=0..m-1). Then (c+Z)P=D. Multiplying the
q-side top coefficient by D^h gives the top coefficient of
(c+Z^q)P^h - X^N D^h, a polynomial in c of degree <= mh. This identity
holds for every scalar c, including zeros of D. The c^N term has no top
coefficient. The earlier root count supplies more than half the q-side
units as witnesses, and at most one unit is a root of D. Thus the cleared
polynomial is nonzero and takes a nonzero value on some q-side unit.
Among offsets 1 through mh+1 it must take a nonzero value: if mh+1 >= q-1
these offsets already cover all units. Otherwise use the degree bound.
"""

from itertools import count
from math import gcd, isqrt
from random import Random, SystemRandom

from binomial_projection import folded_defect


def prime_widths(limit):
    """Yield the first limit prime widths without using the factors of N."""
    emitted = 0
    for width in count(2):
        if emitted == limit:
            break
        if all(width % d for d in range(2, isqrt(width) + 1)):
            yield width
            emitted += 1


def search_leading_degree(n, prime_budget, rng=None):
    if n < 2 or prime_budget < 0:
        raise ValueError("require modulus >= 2 and a nonnegative width budget")
    rng = SystemRandom() if rng is None else rng
    for width in prime_widths(prime_budget):
        while True:
            offset = rng.randrange(1, n)
            if gcd(offset, n) == 1:
                break
        lead = folded_defect(n, width, offset)[-1]
        divisor = gcd(lead, n)
        if 1 < divisor < n:
            return width, offset, lead, divisor
    return None


def search_small_offsets(n, gap_bound):
    """Search one deterministic stage, guaranteed on n=p*q when q-p<=gap_bound.

    Each tuple reports width, offset, leading coefficient and its gcd with n.
    With no gap estimate, run stages at bounds 1, 2, 4, ... .
    """
    if n < 2 or gap_bound < 1:
        raise ValueError("require modulus >= 2 and a positive gap bound")
    width_budget = (2 * gap_bound + 1) * n.bit_length() + 1
    for width in prime_widths(width_budget):
        for offset in range(1, width * gap_bound + 2):
            lead = folded_defect(n, width, offset)[-1]
            divisor = gcd(n, lead)
            if 1 < divisor < n:
                return width, offset, lead, divisor
    return None


def find_small_offset_witness(n):
    """Find a top-coefficient split on a semiprime using only n.

    Runtime is polynomial in the prime gap and the bit length. At the final
    stage the widths include every prime up to sqrt(n), including a smaller
    prime factor of every semiprime. For primes and other inputs the scan
    may exhaust all stages without a witness.
    """
    if n < 2:
        raise ValueError("require modulus >= 2")
    bound = 1
    while True:
        witness = search_small_offsets(n, bound)
        if witness is not None or bound >= isqrt(n):
            return witness
        bound *= 2


def check():
    p, q, width = 101, 103, 5
    n = p * q
    # Only the class modulo q determines whether the top bin vanishes
    # there. Give each nonzero class one unit representative modulo N.
    hits = 0
    for cq in range(1, q):
        c = cq if cq % p else cq + q
        lead = folded_defect(n, width, c)[-1]
        assert lead % p == 0
        hits += lead % q != 0
    assert hits == 101 and hits >= q - 1 - (p - 2) // width
    print(f"N={n}: width {width} separates the leading degrees in {hits}/{q-1} unit classes modulo {q}.")
    # The top coefficient at this width is a function of degree 98 over F_103.
    # Multiplying by (c^5+1)^2 gives the following degree-eight polynomial.
    for c in range(q):
        top = folded_defect(n, width, c)[-1] % q
        cleared = (c**5 + 1)**2 * top
        assert cleared % q == (c**8 - 4*c**6 - 4*c**3 + c) % q
    sample = search_leading_degree(n, 1 + 5 * n.bit_length(), Random(2026))
    assert sample and 1 < sample[-1] < n and n % sample[-1] == 0
    print(f"Sampled (width, offset, top coefficient, gcd): {sample}")
    primes = list(prime_widths(24))
    pairs = [(p, q) for i, p in enumerate(primes) for q in primes[i + 1:]]
    for p, q in pairs:
        hit = search_small_offsets(p * q, q - p)
        assert hit and hit[-1] in (p, q)
    print(f"Verified deterministic projection witnesses for all {len(pairs)} prime pairs.")
    n = 5316911983139663523897030370113093617
    # This input already succeeds at the first stage of the doubling schedule.
    hit = find_small_offset_witness(n)
    assert hit and n % hit[-1] == 0 and 1 < hit[-1] < n
    print(f"{n.bit_length()}-bit deterministic projection witness: {hit}")


if __name__ == "__main__":
    check()
