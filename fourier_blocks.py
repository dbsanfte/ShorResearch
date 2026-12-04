"""Classical sampling of a contiguous block of order-finding Fourier bits.

With register size Q, write L=2^(s+k), M=2^k. The requested block is
floor((Y mod L)*M/L): k consecutive bits beginning at bit s (LSB is 0).
ShorBlock implements the ordinary work-register measurement. For the
uniform-multiplier parity signal use ParityHistogram(...,block_bins=M).
Both accept binary indices, require a unit base a, and use no factorization
or order oracle. For accuracy 1/H their preprocessing is bounded by
sqrt(M)*poly(H,log N,log Q) expected bit operations and storage. Each
subsequent independent draw costs poly(H,log N,log Q) in expectation.

Projection to the low L bins changes the generator to g=a^(Q/L). In a
parity gcd class, round and truncate the additive-frequency coefficients
as in parity_histogram.py. The S retained labels are units modulo the
class modulus. Write r for the order of g there, and W=sum |c_v|².
Class frequencies fall into cycles of length r under multiplication by g.
At latent phase j/r, the averaged weight is the sum over cycles of
|sum_v c_v exp(2*pi*i*j*position(v)/r)|²/(r*W). This follows by
diagonalizing each cycle. Cauchy-Schwarz bounds each phase weight by S/r.
Ordinary Shor is the single-label case, with exactly uniform phase j/r.
On either readout grid, conditional on the same latent phase theta, Y has
the usual squared finite geometric-sum (Fejer) distribution.

Use a power-of-two proxy D>=512*S*M*H², capped at L. A short-order BSGS
search computes r if r<D. If found, use the exact latent period and the
original L-grid smearing. If L<=D, directly sample on L. In the remaining
case r>=D and L>D, use the D-grid measurement at THE SAME GENERATOR g.
For u=1/(32*S*M*H), at most M*(2*u*r+1) phase points are within u
turns of one of the M bucket boundaries. Their probability is at most
S*M*(2*u+1/r). On either grid of size J>=D the chance that a measured
phase differs circularly from theta by more than u is <=2/(J*u):
at distance h grid bins the geometric-sum law is <=1/(4*h²), with at
most two bins in each unit-distance shell and J*u>=16. Coupling the two
readouts through theta bounds their bucket TV distance by

    S*M*(2*u+1/r) + 4/(D*u) < 0.315/H.

The remaining numerical and truncation budget uses internal accuracy
1/(2H). In the large-order ordinary case the proxy readout is exactly
uniform, since there are no repeated orbit elements among its D times.
An absent block boundary (M=1) always gives output zero.

Typical balanced semiprimes admit a stronger conclusion. Let p,q be
uniform distinct primes in [X,2X], N=pq, a a uniform unit, and b the bit
length of N. Use the standard dyadic Q in [N²,2N²). For every fixed c>0
there exists A so that, for sufficiently large X, except on a fraction
at most b^(-c) of input triples, EVERY single contiguous block with
M<=N/b^A has TV at most b^(-c) from fair bits, for both readouts.
Thus nearly b bits of one roughly 2b-bit measurement can be simulated
by fair bits at any one chosen position. The assertion concerns marginal
distributions, not independent blocks combined into a full measurement.

Here is the count; all polylogarithms below are in X. Set o_p, o_q to the
odd parts of p-1,q-1, and d=lcm(o_p,o_q). The unit group has a cyclic
quotient of order d (select each prime-power part from a component with
maximal valuation). For every L, g=a^(Q/L) is uniform on this quotient
because Q/L is a power of two. With H a fixed power of b all retained
labels are units for large X. For a fixed pair v,w a collision g^j v=w
requires satisfying one power equation in the quotient, of probability
at most gcd(j,d)/d. For j<=U, the sum of these gcds is at most U*tau(d):
bound each gcd by the sum of the common divisors, then count multiples.
If no pair collides at 1<=j<min(L,D), the truncated proxy has uniform
work-register Fourier bins (all its positive lag coefficients vanish).
In particular the block is within 1/H of fair. The ordinary measurement
uses only the self-pair. Up to a constant, the largest D for a target M
is S*M*H². A union bound over S² pairs and O(b) values of L therefore
costs O(b*S³*M*H²*tau(d)/d); it covers all smaller block widths at once.

For T a power of b, outside O(b^4/T+b³/X) of prime pairs, d>=N/(4T³)
and tau(d)<=T. Indeed the count of primes in [X,2X] is of order X/b.
For each prime, the probability its p-1 has 2-part exceeding T is
O(b/T+b/X), by one arithmetic progression. For the gcd of p-1,q-1 to
exceed T they must share a divisor t>T. Sum (X/t+2)² over T<t<=2X
and divide by the squared prime count to get O(b²/T+b³/X). Finally
E tau(p-1)=O(b²) by summing X/t+2 over t<=2X and dividing by the prime
count. Independence before conditioning on distinctness gives
E[tau(p-1)*tau(q-1)]=O(b^4), and tau(d) is at most this product.
Apply Markov. Choose H>=2*b^c, T much larger than b^(c+4), and A
large enough for the preceding union bound (S=O(H²)). One may use
ceil(log2(4X²)) throughout to make all thresholds fixed across the box.
"""

from math import gcd
from random import SystemRandom

from parity_histogram import ParityHistogram, _Component, _block_search_grid


class ShorBlock:
    """Sample k consecutive bits beginning at bit s, using L=2^(s+k), M=2^k."""

    def __init__(self, n, a, q, bins, block_bins, inverse_error=8, rng=None):
        if (not all(isinstance(v, int) for v in (n, a, q, bins, block_bins, inverse_error))
                or n < 2 or gcd(n, a) != 1 or q < 1 or q & (q-1)
                or bins < 1 or q % bins or block_bins < 1 or bins % block_bins
                or inverse_error < 1):
            raise ValueError("expected a unit, dyadic M|L|Q and positive inverse error")
        self.outcomes = block_bins
        self.component = None
        if block_bins > 1:
            g = pow(a, q//bins, n)
            grid = _block_search_grid(bins, block_bins, 1, inverse_error)
            self.component = _Component(n, g, bins, {1: (1, 0)}, 2*inverse_error,
                                        SystemRandom() if rng is None else rng, grid)

    def sample(self):
        if self.component is None:
            return 0
        return self.component.sample()*self.outcomes//self.component.bins


if __name__ == "__main__":
    from math import pi, sin
    from random import Random

    rng = Random(123)

    # Check the complete original ordinary law using the squared geometric
    # sum on each orbit fiber, independent of the proxy implementation.
    modulus, base, size, block = 10007, 25, 16384, 8
    r = next(j for j in range(1, modulus) if pow(base, j, modulus) == 1)
    full, extra = divmod(size, r)
    binsums = [0.0]*block
    for y in range(size):
        phase = pi*((r*y) % size)/size
        def squared(length):
            return (sin(phase*length)/sin(phase))**2 if phase else length**2
        binsums[y*block//size] += ((r-extra)*squared(full)+extra*squared(full+1))/size**2
    assert abs(sum(binsums)-1) < 1e-9
    state = ShorBlock(modulus, base, size, size, block, 1, rng)
    assert state.component.bins < size and r >= state.component.bins
    assert sum(abs(v-1/block) for v in binsums)/2 < .001

    # Two retained labels give a nonuniform coarse histogram. The only
    # positive lag below L is one; its exact correlation is -i/2.
    size, block = 16384, 2
    spectrum = {1: (1,0), 3: (0,1)}
    proxy = _block_search_grid(size, block, len(spectrum), 1)
    cls = _Component(65537, 3, size, spectrum, 4, rng, proxy)
    assert cls.bins == proxy < size and cls.terms == {1: (0,-1)}
    original = sum((1-(1-1/size)*sin(2*pi*y/size))/size for y in range(size//2))
    approximate = sum(float(cls.density(y))/proxy for y in range(proxy//2))
    assert original < .20 and abs(original-approximate) < .001

    # A long measurement of a short non-dyadic orbit uses the original grid.
    small = ShorBlock(7, 2, 2**30, 2**30, 4, 2, rng)
    assert small.component.width == 3 and small.component.bins == 2**30
    assert all(0 <= small.sample() < 4 for _ in range(50))
    for block in (1,2,4,8):
        a = ShorBlock(15, 2, 64, 8, block, 3, rng)
        p = ParityHistogram(15, 2, 64, 8, 3, rng, block_bins=block)
        assert all(0 <= a.sample() < block and 0 <= p.sample() < block for _ in range(16))
    print("Verified projected ordinary law, nonuniform parity proxy, and short-order sampling.")
