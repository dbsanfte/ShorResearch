"""Recover factors from detectable joint-block correlations, or certify fair marginals.

Choose a uniform unit u of an odd N and set a=u^(2^b), b=bit_length(N).
For every possible upper-block endpoint, inspect one maximal joint readout
of JointShorBlocks. Any shorter anchored low block or upper block at that
endpoint is a projection of the maximal one. For short endpoints inspect
the complete suffix. If no order witness appears, all of these individual
two-block laws are certified within 1/H of two independent uniform blocks.
This is a statement about the laws of the individual requests made on a
fresh measurement, not independence across overlapping requests on one word.

Every order witness E for a gives u^(2^b E)=1. On an odd N with at least
two distinct primes the probability that its squaring ladder splits N is
at least 1/2 conditional on the existence of a witness: the deterministic
search depends only on a, which depends only on the odd part of u. The
independent uniform 2-primary components of u at two distinct primes
have order valuations whose respective point probabilities are at most
1/2 (enumerate a cyclic 2-group). Unequal valuations separate the two
primes on the ladder, including when N has repeated factors.

In particular, if for a fraction eta of uniform units u at least one
allowed readout has TV >1/H from fair, one trial splits with probability
at least eta/2. Uniform draws from 1,...,N-1 can return a factor directly.
For R,M,H polynomial in b the cost per trial is polynomial in b. There
is no universal lower bound on eta here.

Indeed with fixed polynomial caps the witness branch itself is rare for
independent uniform distinct primes p,q in [X,2X]. All witnesses divide
or are covered by one entry in a polynomial list of candidate multiples
for ord(u). Up to powers of two of O(log X) bits, the entries are small
indices or |m*2^t-j| with |m|<R and 0<j<O(R*M*H²), t=O(log X).
Include the small full-grid branch with indices up to O(R²*M*H²).
Omit zero. Each positive candidate is <=X^O(1). For a fixed candidate
e the probability u^e=1 at one random prime is O(log(X)*tau(e)/X):
expand gcd(e,p-1) by divisors h|e with h<=2X and count <=X/h+2
possible primes, then divide by p-1 and by the number of primes. The
two-prime probability is X^(-2+o(1)) by the elementary divisor bound.
The union over polynomially many candidates keeps this exponent. The
separate chance of drawing a nonunit is O(1/X).
"""

from math import gcd
from random import SystemRandom

from joint_fourier_blocks import JointShorBlocks
from sparse_vote_projection import ladder_split


def first_order_witness(n, a, low_cap, upper_cap, inverse_error=8):
    """An order multiple or None certifying all allowed pairs are close to fair."""
    if (not all(isinstance(v,int) for v in (n,a,low_cap,upper_cap,inverse_error))
            or n < 2 or gcd(n,a) != 1 or inverse_error < 1
            or any(v < 1 or v & (v-1) for v in (low_cap,upper_cap))):
        raise ValueError("expected a unit, dyadic block capacities and positive inverse error")
    q = 1 << (n*n-1).bit_length()
    for i in range(q.bit_length()):
        size = 1 << i
        low, upper = (1, size) if size < low_cap*upper_cap else (low_cap, upper_cap)
        result = JointShorBlocks(n, a, q, size, low, upper, inverse_error)
        if result.order_multiple is not None:
            return result.order_multiple
    return None


def split_trial(n, low_cap=4, upper_cap=4, inverse_error=2, rng=None):
    """One classical trial. Return a verified proper divisor or None."""
    if n < 2:
        raise ValueError("expected n>=2")
    if n % 2 == 0:
        return 2 if n > 2 else None
    rng = SystemRandom() if rng is None else rng
    u = rng.randrange(1,n)
    d = gcd(u,n)
    if d > 1:
        return d
    twos = 1 << n.bit_length()
    e = first_order_witness(n, pow(u,twos,n), low_cap, upper_cap, inverse_error)
    if e is None:
        return None
    hit = ladder_split(n,u,twos*e)
    return hit.equal_block if hit is not None else None


if __name__ == "__main__":
    from random import Random

    class FixedUnit:
        def __init__(self, u):
            self.u = u

        def randrange(self, start, end):
            assert start <= self.u < end
            return self.u

    for n in (15,21,35,45,77,143):
        witnessed = split = 0
        for u in range(1,n):
            d = split_trial(n,2,2,1,FixedUnit(u))
            if d is not None:
                assert 1 < d < n and n%d == 0
            if gcd(u,n) == 1:
                a = pow(u,1 << n.bit_length(),n)
                if first_order_witness(n,a,2,2,1) is not None:
                    witnessed += 1
                    split += int(d is not None)
        assert witnessed and 2*split >= witnessed
    n = 2013265921*1811939329
    rng = Random(20261204)
    divisors = [split_trial(n,2,2,1,rng) for _ in range(12)]
    assert any(d in (2013265921,1811939329) for d in divisors)
    print("Verified the conditional split bound on six complete unit groups and a 62-bit split.")
