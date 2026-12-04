"""Classical simulation of selected bits of Shor's ordinary Fourier readout.

The input is a unit a modulo N. The quantum experiment would start with
sum_x |x,a^x>/sqrt(Q), Q=2^m, discard the work register and measure the
inverse QFT. The reader can request any k distinct bit positions of the
SAME outcome, choosing each from the preceding answers. For TV error delta
the classical algorithm costs poly(m,log N,1/delta)*(O(log(m/delta)))^O(k)
in expected bit time (plus the cost of running the reader). Thus it works
in polynomial time for k=O(log b/log log b) with b=bit_length(N), m=O(b)
and inverse-polynomial delta. Arbitrary positions may be far apart.

The exact characteristic function is especially simple. For 0<=d<Q,

 C(d) = E exp(2 pi i d Y/Q)
      = ((Q-d)[a^d=1 mod N] + d[a^(Q-d)=1 mod N])/Q.

Indeed the Fourier sum pairs inputs shifted by d with or without wrapping.
Thus a classical machine can evaluate C at any one d by modular powering.
Each bit j of Y is a half-interval predicate on M=2^(j+1). A product of
such predicates has expectation equal to a sum of products of their Fourier
coefficients times C(sum h_j Q/M_j). A direct expansion can be exponential.

First remove the small-odd-order case with a bounded search. Otherwise
smooth each bit independently with the discrete Fejer probability kernel
|sum_(v<L) exp(2 pi i v h/M)|²/(ML). Keep the exact bit if M<=2L. This is
equivalent to perturbing Y independently before reading each bit (drawing
the perturbations just once, even for an adaptive reader). Write S=sqrt(L).
For M>2L the chance that the perturbation has circular magnitude >=ceil(M/S)
is <=1/S: at distance d>=1 the mass is <=M/(4Ld²), then sum both tails.

The marginal Y mod M is the phase-estimation law with grid M and order
r'=r/gcd(r,Q/M), by the displayed formula. In particular r' is at least
the odd part of r. For any arc of W>=1 grid points, its mass is at most
8(W/M+1/r'). To see this, condition on one of the r' equally spaced phases.
Those within W of the arc have total weight <=3W/M+2/r'. Phases at distance
between tW and (t+1)W (t>=1) occupy at most two arcs of length W; each such
phase puts at most 1/(4 t² W) in the target, by the geometric series bound.
Sum over t. Thus when the odd part exceeds S, both bit boundaries together
have probability <=80/S within ceil(M/S) of a transition. A union bound over
all m bit positions couples the complete true and smoothed reads with failure
<=100m/S, regardless of the reader's adaptivity.

The nonzero Fourier coefficients before smoothing have magnitudes <=1/(2|h|)
at centered frequency h. Smoothing removes all |h|>=L when M>2L. Uniform
choices first of dyadic shell and then of an element within it give bounded
importance weights O(log L); bit_spectrum.py supplies certified fixed-point
approximations. Independently draw one frequency per queried bit, multiply
the weights, and query C at the sum. The real part estimates the joint
probability. The constant contribution is exactly 2^-k. Every nonconstant
term has nonzero total frequency: for the largest active bit, the harmonic
is odd, and every lower bit contributes an even multiple of its scale.
We add the constant exactly and omit all zero-frequency observations.

With B=(2+bit_length(L))^k, an observation's magnitude is <=B. Weight
precision 1/T biases a product by at most kB/T (telescoping exact and
rounded factors). Averaging n independent observations adds mean absolute
error <=B/sqrt(n). Estimate the two child masses along the realized path
and normalize their nonnegative parts. For child mass estimates with errors
e0,e1, the ideal parent probability times the conditional TV error is at
most 2|e0|+|e1|, including when the two estimates clip to zero. Coupling
down the tree sums these local errors over fewer than 2^k internal nodes.
Our constants reserve extra error for smoothing and the known-order branch.

On typical balanced semiprimes a much longer readout is exponentially close
to fair bits. Take p,q independently uniformly among distinct primes in
[X,2X], N=pq, and a a uniform unit. For the standard m=ceil(log2(N²))
qubits, except on a fraction <=X^(-1/20) of triples (p,q,a), EVERY reader
of at most floor(m/24) bits has transcript TV <=X^(-1/20) from the same
reader of a fair uniform word (for sufficiently large X). Readers can use
N,a and arbitrary computation to pick positions adaptively. The comparison
measures the additional information obtained from these Fourier bits. The same
coupling accumulates at most T times the TV over T freshly prepared copies,
even if choices are made using past copies. No claim about other readouts
or the difficulty of arbitrary classical factoring follows from this.

Proof. For every fixed 0<|e|<=exp(O(log X)), the chance a^e=1 mod p
averaged over p and a is <= O(log(X)*tau(|e|)/X)=X^(-1+o(1)). Indeed
the hit fraction at p is gcd(e,p-1)/(p-1). Expand gcd by divisors h of
e up to 2X and count at most X/h+2 candidates p in each progression.
Independence at both primes gives Pr[a^e=1 mod N]<=X^(-2+o(1)), allowing
a constant factor for conditioning on distinct primes. The divisor bound is
uniform in this range of e. This also bounds E[C(d)] for every fixed nonzero
d mod Q. If Q depends on N, use E[1_{grid=Q} C(d)] with the same upper
bound and sum over the O(1) standard grid sizes in the prime box.

Fix a pattern of k assigned bits and let g be its exact indicator. Its
absolute Fourier coefficients are independent of the assigned values. If the
complement has runs of consecutive free bits of lengths t_i beginning at
low-bit positions u_i, its normalized transform is, up to phases,

    |ghat(d)| = 2^-m prod_i |D_(2^t_i)(d / 2^(m-u_i))|,
    D_h(x) = sum_(j=0)^(h-1) exp(2 pi i j x).

For uniform d, start with the factor with largest denominator 2^M.
Condition on d mod 2^(M-t); all remaining factors are then fixed. The
conditional argument modulo one is (h+theta)/2^t with uniform integer
h in [0,2^t). The average absolute Dirichlet sum is <=3+t*ln 2 uniformly
in theta: after division by 2^t each term is <=1 and <=1/(2s) for circular
distance s>0 from h+theta to 0 modulo 2^t. At most two terms occur per
unit annulus. Summing reciprocals gives the claim. Iterate over the runs,
pad to k+1 runs with harmless bounds, and use concavity of log. This yields

    sum_d |ghat(d)| <= [3+ln(2)*(m-k)/(k+1)]^(k+1).

The expected absolute discrepancy of one exact pattern from 2^-k is
therefore <= X^(-2+o(1)) times this Fourier norm. Pool all choose(m,k)*2^k
patterns. Any adaptive tree can be padded to depth k, so its leaf TV is
bounded by their total absolute discrepancy. With k=floor(m/24) and
rho=1/24, the log of the combined norm/count bound divided by m is at
most H(rho)+rho*ln 2+rho*ln(3+ln(2)*(1-rho)/rho)+o(1), where H is
binary entropy in nats. This is 0.324645+o(1). Since m~4 ln(X)/ln(2),
the expected discrepancy is <=X^(-0.1265+o(1)). Markov gives the two
claimed exponents. For a different grid with m=O(log X), a sufficiently
small fixed positive fraction of m gives the same qualitative result.

One can also rule out a prescribed parity of arbitrarily many output bits
on typical triples. For a nonzero Walsh mask its sign has zero uniform mean
and Fourier norm E_d prod_j |1 +/- exp(2 pi i d/2^j)|, j=1,...,m. Average
two adjacent factors at a time, conditioning on the lower frequency digits.
For some real x the four possible angles of the first factor are x+h*pi/4,
h=0,...,3, when it is written as twice an absolute sine or cosine; the
second factor uses the doubled angles. Combining the h=0,2 terms and the
h=1,3 terms makes the conditional average

   (|cos x|+|sin x|) f(2x) + (|cos(x+pi/4)|+|sin(x+pi/4)|) f(2x+pi/2)

where f is absolute sine or absolute cosine. Cauchy-Schwarz bounds this
by sqrt(2+|sin(2x)|+|cos(2x)|) <= sqrt(2+sqrt(2)), strictly below 2.
Every unpaired factor costs at most sqrt(2). The expected absolute parity
bias is thus <=X^(-2+log2(2+sqrt(2))+o(1)), exponentially small in m.
This applies to a prescribed mask even when it uses every bit. By Walsh
inversion it extends to any fixed k linear parity checks jointly if
2^k is small compared with X^(2-log2(2+sqrt(2))). Compare against the
same linear checks of a uniform word, also for dependent checks. Masks
must be fixed for the bit scale or selected from a polynomial-size public
list of matrices; the typical bound for arbitrary adaptive *positions*
above did not require that restriction.

An exceptional family shows why the bit simulator cannot always output fair
coins. Let the order be 2s with s=2^t-1. For every ideal phase j/(2s),
the binary digits in positions 2 and t+2 from the most significant end
coincide: after one doubling the phase is j/s, unchanged mod one by 2^t.
For j nonzero modulo s its shifts are at distance >=1/(2s) from every
bit cut. For j=0 mod s the finite-grid measurement is exact. A Fourier
bin within Q/(4s*2^t) of the ideal center therefore gives the same two
bits. The geometric-series tail bounds the mismatch by O(s*2^t/Q).
The difference between the two first harmonics is exactly 2s. A modular
power check verifies this relation directly from the bit positions and
base; it does not infer an order by observing only one two-bit sample.
"""

from fractions import Fraction
from itertools import product
from math import gcd, prod
from random import SystemRandom

from bit_spectrum import HalfSpectrum
from known_phase import bounded_odd_order, sample_known_order


def characteristic(n, a, q, d):
    """Characteristic function of the inverse-QFT sample at a single shift."""
    d %= q
    if not d:
        return Fraction(1)
    return Fraction((q-d)*(pow(a, d, n) == 1) + d*(pow(a, q-d, n) == 1), q)


def _observation(n, a, q, draws):
    shift = 0
    real, imag = 1, 0
    for stride, h, re, im in draws:
        if not (re or im):
            return 0
        real, imag = real*re-imag*im, real*im+imag*re
        shift += stride*h
    if shift % q == 0 or not real:
        return 0
    return real*characteristic(n, a, q, shift)


def _mass(n, a, q, specs, answers, tolerance, rng):
    """Smoothed transcript mass. Use the cheaper of exact support and sampling."""
    base = Fraction(1, 1 << len(answers))
    budget = (prod(spec.bound for spec in specs)*tolerance)**2
    # Even Fourier harmonics vanish. Include Nyquist only for modulus 2.
    sizes = [1+2*((s.radius+1)//2)-int(s.modulus == 2) for s in specs]
    if prod(sizes) <= budget:
        columns = []
        for spec, bit in zip(specs, answers):
            column = []
            for h in (0, *range(1, spec.radius+1, 2), *range(-1, -spec.radius-1, -2)):
                if h == -spec.modulus//2:
                    continue
                re, im = spec.weight(h, bit)
                inverse_prob = len(spec.shells)*spec.shells[abs(h).bit_length()][2]
                column.append((q//spec.modulus, h, re/inverse_prob, im/inverse_prob))
            columns.append(column)
        return base + sum(_observation(n, a, q, terms) for terms in product(*columns))
    total = 0
    for _ in range(budget):
        draws = ((q//spec.modulus, *spec.draw(rng, bit)) for spec, bit in zip(specs, answers))
        total += _observation(n, a, q, draws)
    return base + Fraction(total, budget)


def sample_fourier_bits(n, a, bits, depth, choose_bit, precision_bits=4, rng=None):
    """Return an adaptive tuple of up to depth bits, within TV 2^-precision_bits.

    choose_bit(previous_answers) returns a fresh zero-based bit index or None.
    The modulus and unit are the only order-related inputs. Worst-case budgets
    for high depth or precision can be large even inside the asymptotic bound.
    """
    if n < 2 or gcd(n, a) != 1 or not 0 <= depth <= bits or precision_bits < 1:
        raise ValueError("expected a unit, valid depth and positive precision")
    if not depth:
        return ()
    rng = SystemRandom() if rng is None else rng
    q = 1 << bits
    radius = (1024*bits) << precision_bits
    cutoff = radius**2
    # Searching the full segment is cheap if the grid itself is polynomial.
    small_grid = q <= 2*cutoff
    order = bounded_odd_order(n, a, q if small_grid else radius)
    if order:
        sample = sample_known_order(order, bits, precision_bits+1, rng)
    elif small_grid or depth == 1:
        # For order >=Q all nonconstant characteristics vanish. For a single
        # bit use reflection symmetry on M: its excess over 1/2 is half the
        # difference of the masses at 0 and M/2. If M<=r' it vanishes;
        # otherwise both masses are <=2/r' by counting at most ceil(M/r')
        # equal-label exponents per input. Here r'>=odd part>radius.
        sample = rng.getrandbits(bits)
    else:
        sample = None
    tolerance = 32 << (precision_bits+depth)
    bound = (2+cutoff.bit_length())**depth
    scale = depth*bound*tolerance
    specs, answers, seen = [], (), set()
    for _ in range(depth):
        pos = choose_bit(answers)
        if pos is None:
            break
        if not isinstance(pos, int) or pos in seen or not 0 <= pos < bits:
            raise ValueError("reader must request distinct in-range positions")
        seen.add(pos)
        if sample is not None:
            answer = (sample >> pos) & 1
        else:
            specs.append(HalfSpectrum(2 << pos, cutoff, scale))
            masses = [max(0, _mass(n, a, q, specs, answers+(v,), tolerance, rng)) for v in (0,1)]
            chance = Fraction(masses[1], sum(masses)) if sum(masses) else Fraction(1,2)
            answer = int(rng.randrange(chance.denominator) < chance.numerator)
        answers += (answer,)
    return answers


def multiple_from_readout(n, a, bits, depth, choose_bit, advantage_bits=4, rng=None):
    """Find a verified positive order multiple from a reader distinguishable from fair.

    If the reader's ideal TV from independent fair bits is >=epsilon=2^-advantage_bits,
    this succeeds with probability >=1/2. It may find a multiple on other inputs, or
    return None. A standard squaring ladder then splits a base whose orders modulo
    distinct prime factors have different 2-adic valuations.

    The smoothed reader still has TV >=epsilon/2 unless the bounded search already
    returned the order. Each leaf's absolute difference from its fair mass is at
    most B times the conditional probability that a random spectral shift supplies a
    witness, since each Fourier sample has magnitude bounded by B and only such
    shifts have a nonzero off-diagonal characteristic. The zero mode has exactly
    the fair probability. A fair branch reaches every leaf with probability >=2^-depth.
    Summing absolute differences gives a per-trial success probability at least
    epsilon/(B*2^depth). The extra first-harmonic probes are deterministic shortcuts.
    """
    if n < 2 or gcd(n,a) != 1 or not 1 <= depth <= bits or advantage_bits < 1:
        raise ValueError("expected a unit, positive readout depth and precision")
    rng = SystemRandom() if rng is None else rng
    q = 1 << bits
    radius = (1024*bits) << advantage_bits
    order = bounded_odd_order(n, a, radius)
    if order is not None:
        return order
    cutoff = radius**2
    bound = (2+cutoff.bit_length())**depth
    cache = {}
    for trial in range(bound << (depth+advantage_bits)):
        answers, strides = (), []
        shift = 0
        for _ in range(depth):
            pos = choose_bit(answers)
            if pos is None:
                break
            if not isinstance(pos, int) or not 0 <= pos < bits:
                raise ValueError("invalid bit position")
            stride = q//(2 << pos)
            if stride in strides:
                raise ValueError("reader repeated a bit")
            if pos not in cache:
                cache[pos] = HalfSpectrum(2 << pos, cutoff, 1)
            shift += stride*cache[pos].draw_frequency(rng)
            strides.append(stride)
            answers += (rng.getrandbits(1),)
        frequencies = [shift]
        if trial == 0:
            frequencies.extend(strides)
            for i, s in enumerate(strides):
                for t in strides[:i]:
                    frequencies.extend((s+t, s-t))
        for d in frequencies:
            d %= q
            if d:
                for e in (d, q-d):
                    if pow(a, e, n) == 1:
                        return e
    return None


def check():
    from cmath import exp
    from math import log, sqrt, tau
    from random import Random

    def direct(n, a, q):
        labels = [pow(a, x, n) for x in range(q)]
        result = []
        for y in range(q):
            sums = {}
            for x, name in enumerate(labels):
                sums[name] = sums.get(name, 0) + exp(-1j*tau*((x*y) % q)/q)
            result.append(sum(abs(z)**2 for z in sums.values()) / q**2)
        return result

    shifts = patterns = 0
    for n, a, m in ((15, 2, 4), (21, 2, 5), (23, 2, 6), (101, 2, 5)):
        q = 1 << m
        law = direct(n, a, q)
        for d in range(q):
            observed = sum(p*exp(1j*tau*((d*y) % q)/q) for y, p in enumerate(law))
            assert abs(observed-float(characteristic(n, a, q, d))) < 1e-12
            shifts += 1
        positions = (m-1, 0, 2)
        for cutoff in (2, 4, q):
            specs = [HalfSpectrum(2 << j, cutoff, 1 << 34) for j in positions]
            bit_zero = []
            for spec in specs:
                M = spec.modulus
                if spec.exact_series:
                    bit_zero.append([int(y<M//2) for y in range(M)])
                    continue
                kernel = [abs(sum(exp(1j*tau*((v*t) % M)/M) for v in range(cutoff)))**2
                          / (M*cutoff) for t in range(M)]
                bit_zero.append([sum(kernel[(y-z) % M] for z in range(M//2)) for y in range(M)])
            for word in product((0, 1), repeat=len(positions)):
                wanted = 0
                for y, p in enumerate(law):
                    left = [array[y % len(array)] for array in bit_zero]
                    wanted += p*prod(1-v if b else v for b, v in zip(word, left))
                actual = _mass(n, a, q, specs, word, 16, Random(0))
                assert abs(float(actual)-wanted) < 1e-8
                patterns += 1

    # Exercise the public reader, including adaptive positions. With a 2-power
    # order the last two output bits (highest positions) contain the phase and
    # every lower position is zero. For order >Q all 2^m bins are equiprobable.
    rng = Random(2008)
    reader = lambda t: 0 if not t else (3 if not t[0] else 2)
    words = {sample_fourier_bits(15, 2, 4, 2, reader, rng=rng) for _ in range(32)}
    assert words == {(0,0), (0,1)}
    words = {sample_fourier_bits(101, 2, 3, 2, lambda t: (0,2)[len(t)], rng=rng)
             for _ in range(64)}
    assert len(words) == 4
    # Audit the uniform conditional Dirichlet bound on all exact cylinders
    # through six bits. Assigning different values changes only a phase.
    masks = 0
    for m in range(1,7):
        q = 1 << m
        for mask in range(q):
            k = mask.bit_count()
            values = [x for x in range(q) if not x & mask]
            norm = sum(abs(sum(exp(-1j*tau*((d*x) % q)/q) for x in values))
                       for d in range(q)) / q
            assert norm <= (3+log(2)*(m-k)/(k+1))**(k+1) + 1e-10
            walsh = [1-2*((x & mask).bit_count() % 2) for x in range(q)]
            norm = sum(abs(sum(s*exp(-1j*tau*((d*x) % q)/q) for x,s in enumerate(walsh)))
                       for d in range(q)) / q
            assert norm <= (2+sqrt(2))**((m//2)/2) * sqrt(2)**(m%2) + 1e-10
            masks += 1
    # The odd part exceeds the bounded search. These answers use the spectral
    # branch on the actual 57-bit readout grid, even for an adaptive reader.
    n, a, m = 25165779, 65536, 57
    assert bounded_odd_order(n, a, (1024*m) << 1) is None
    reader = lambda t: 2 if not t else (5 if t[0] else 3)
    assert len(sample_fourier_bits(n, a, m, 2, reader, 1, rng)) == 2

    # More possible harmonics than draws forces the Monte Carlo branch. For
    # this particular base the order exceeds Q, so every nonzero shift vanishes.
    specs = [HalfSpectrum(2 << j, 120, 1 << 30) for j in (8,7)]
    noisy = _mass(1019, 2, 512, specs, (1,0), 1, rng)
    assert noisy == Fraction(1,4) and all(pow(2, e, 1019) != 1 for e in range(1,512))

    # A constructed pair of primes with different 2-parts and common odd order
    # 2^19-1. Only N, the base and two bit positions go into the extraction.
    from sparse_vote_projection import ladder_split
    n, a = 18960730620197339135011, 3258041198701676414689
    m = (n*n).bit_length()
    assert bounded_odd_order(n, a, 2048*m) is None
    reader = lambda t: (m-2, m-21)[len(t)]
    exponent = multiple_from_readout(n, a, m, 2, reader, 1, rng)
    assert exponent and pow(a, exponent, n) == 1
    hit = ladder_split(n, a, 2*exponent)
    assert hit and 1 < hit.equal_block < n and n % hit.equal_block == 0
    print(f"Verified {shifts} exact shift expectations, {patterns} scattered-bit "
          f"probabilities, {masks} Fourier norm bounds and adaptive samplers. "
          f"The period test from two bit positions exposed factor {hit.equal_block} of {n}.")


if __name__ == "__main__":
    check()
