"""Dyadic marginal signs of the half-wave sampling law in four_phase_fourier.py.

Fix a unit a modulo N and a power of two Q. The ideal order-finding
distribution p_F is obtained from Q^-1/2 sum_x |x>|a^x mod N>. Let p_bit
be the bin marginal of the *joint* half-wave law. A pair (t,k) has weight
Q^-3 sum_v (sum_{x: a^x=v} h(kx+t))^2, where h equals 1 on the first half
of Z/Q and -1 on the second half. For L a power of two dividing Q define

    D_L(s) = L Pr_{p_bit}[k = s mod L].

Expanding the ideal squared amplitudes produces one term per pair (x,y)
with equal modular labels, weighted by exp(-2πik(x-y)/Q)/Q². Summing over
k = s mod L cancels all differences except x-y = jQ/L. There are
Q(1-|j|/L) pairs at each such difference, and their modular labels agree
exactly when a^(|j|Q/L)=1 mod N. Combining opposite signs gives the ideal
marginal with the cosine cos(2πjs/L) at each positive j.

The half-wave transfer in four_phase_fourier.py mixes ideal bins dk with
weight |h_hat(d)|². Every surviving d is odd, so multiplication by d maps
the chosen residue class bijectively onto ds mod L. The weighted cosine
is the circular autocorrelation Q^-1 sum_u h(u) h(u+Qjs/L). A shift by
distance e<=Q/2 changes the sign at exactly 2e points. Consequently the
weighted cosine equals tau(js/L), where tau(z)=1-4 dist(z,Z). This proves

    D_L(s) = 1 + 2 sum_{j=1}^{L-1} (1-j/L) [a^(jQ/L)=1 mod N] tau(js/L).

Write r=ord_N(a)=2^v d with d odd and assume Q>=2r. For every dyadic L up
to the first one greater than d, 2^v divides Q/L, so the surviving j are
exactly the multiples of d. All preceding marginals are uniform. At that
first L, only j=d survives and D_L(0)>1, including the case d=1. Thus the
first positive sign queried at s=0 identifies L. At this scale

    D_L(s)-1 = 2(1-d/L) tau(sd/L).

For L=2^m and d>1 the m-bit expansion of d starts and ends in 1. When
s=2^j, the first two fractional bits of sd/L are successive bits of d,
starting at its leading bit for j=0. A positive sign means they agree and
a negative sign means they differ, using j=0,...,m-3. The next comparison
would be tied at 1/4 or 3/4; the final bit is already known. If L=2 then
d=1. Thus O(log Q) exact queries for the sign relative to the uniform
baseline recover d. Multiplying by two until the first modular return
recovers r. For instance, for a=2 mod 47 the first informative L is 32.
The signs for s=1,2,4 are (-,-,+), giving the bits 1,0,1,1,1 and d=23.

This reduction specifies a classical target: determine those marginal
signs from a,N,Q efficiently. At the informative scale the probability
being compared is at most 2/L and its gap from 1/L can be much smaller.
The exact checks below enumerate small registers; the identity itself
does not provide a polynomial-time sign oracle.

From exact comparisons to the requested projection. Take Q=2^(b+1) for
b=bit_length(N), so Q>=2r for every choice of unit. For odd N draw a
uniform unit a. Given the exact above-baseline bit comparisons, recover
r and run the squaring ladder at exponent 2r. This is a multiple of
every local order. At each odd prime p|N the 2-adic valuation of the order
of a mod p has maximum point probability <=1/2: in the cyclic 2-Sylow
group of size 2^s, exactly 1 element has order 1 and 2^(j-1) have
order 2^j for 1<=j<=s. At different primes these valuations are independent.
If two valuations differ, the ladder sees a partial collision and
projection_from_block yields a verified degree split. Its success rate
is therefore at least 1/2 on every odd input with two distinct prime
divisors, including inputs with repeated prime factors. This proof uses
facts about reductions modulo p only; extra odd factors in r from lifting
to prime powers do not affect it. Even inputs with an odd prime factor
have the immediate width-one offset -1. The general construction bounds
the width by a polynomial in b and the offset's bit length by b.
"""

from fractions import Fraction
from math import gcd

from sparse_vote_projection import folded_degree_witness, ladder_split, projection_from_block


def scaled_marginal(n, a, q, width, residue):
    """Evaluate D_L(s) from the triangular autocorrelation using integers."""
    if n < 2 or gcd(a, n) != 1:
        raise ValueError("expected a unit modulo n >= 2")
    if q < 2 or q & (q-1) or width < 1 or q % width:
        raise ValueError("expected a power-of-two grid and a positive divisor width")
    numerator = width * width
    for j in range(1, width):
        if pow(a, j * (q // width), n) == 1:
            e = j * residue % width
            tau_numerator = width - 4 * min(e, width - e)
            numerator += 2 * (width - j) * tau_numerator
    return Fraction(numerator, width * width)


def recover_odd_part(q, marginal_sign):
    """Recover the odd part using only queries for sign(D_L(s)-1)."""
    if q < 2 or q & (q-1):
        raise ValueError("expected a power-of-two grid >= 2")
    for m in range(1, q.bit_length()):
        width = 1 << m
        if marginal_sign(width, 0) > 0:
            break
    else:
        raise ValueError("no informative dyadic scale")
    if m == 1:
        return 1
    word = 1
    for j in range(m - 2):
        sign = marginal_sign(width, 1 << j)
        if sign == 0:
            raise ValueError("tied comparison at a scale that should be informative")
        bit = (word & 1) if sign > 0 else 1 - (word & 1)
        word = 2 * word + bit
    return 2 * word + 1


def projection_from_sign_comparisons(n, base, above_baseline):
    """Convert a bit-law comparison oracle into one verifiable projection trial.

    above_baseline(n, base, Q, L, s) reports whether Pr[K=s mod L] > 1/L.
    For the success guarantee on odd inputs, sample base uniformly among units.
    """
    if n < 2:
        raise ValueError("expected n >= 2")
    if n % 2 == 0:
        return folded_degree_witness(n, 1, -1)
    if gcd(base, n) != 1:
        raise ValueError("the base must be a unit")
    q = 1 << (n.bit_length() + 1)
    odd = recover_odd_part(q, lambda width, s: 1 if above_baseline(n, base, q, width, s) else -1)
    candidate = odd
    while candidate < n and pow(base, candidate, n) != 1:
        candidate *= 2
    if candidate >= n:
        raise ValueError("comparisons supplied an invalid odd part")
    hit = ladder_split(n, base, 2*candidate)
    return projection_from_block(n, hit.equal_block) if hit else None


def direct_bin_masses(n, a, q):
    """Enumerate the joint law independently of the marginal identity."""
    labels = [pow(a, x, n) for x in range(q)]
    totals = [0] * q
    for t in range(q // 2):
        for k in range(q):
            counts = {}
            for x, label in enumerate(labels):
                sign = 1 if (k*x+t) % q < q//2 else -1
                counts[label] = counts.get(label, 0) + sign
            # Shifting t by Q/2 negates each count and preserves its square.
            totals[k] += 2 * sum(value * value for value in counts.values())
    assert sum(totals) == q**3
    return [Fraction(value, q**3) for value in totals]


def check():
    for n, a, q, expected_order in [(15, 2, 32, 4), (7, 3, 16, 6),
                                    (11, 2, 32, 10), (47, 2, 64, 23)]:
        masses = direct_bin_masses(n, a, q)
        for m in range(q.bit_length()):
            width = 1 << m
            for s in range(width):
                assert width * sum(masses[s::width]) == scaled_marginal(n, a, q, width, s)

        def sign_from_bins(width, s):
            value = width * sum(masses[s::width]) - 1
            return (value > 0) - (value < 0)

        odd_part = recover_odd_part(q, sign_from_bins)
        order = odd_part
        while order <= n and pow(a, order, n) != 1:
            order *= 2
        assert order == expected_order
        print(f"N={n}  a={a}  Q={q}  odd part={odd_part}  order={order}")

    def direct_comparison(n, a, q, width, s):
        return scaled_marginal(n, a, q, width, s) > 1

    result = projection_from_sign_comparisons(77, 2, direct_comparison)
    assert result is not None and (result.width, result.offset, result.lower_degree_block) == (1, 6, 7)
    for n in (15, 21, 45, 77):
        units = [a for a in range(1, n) if gcd(a, n) == 1]
        successes = sum(projection_from_sign_comparisons(n, a, direct_comparison) is not None
                        for a in units)
        assert 2*successes >= len(units)
        print(f"N={n}  verified projections on {successes}/{len(units)} unit bases")


if __name__ == "__main__":
    check()
