"""Classical Fourier-bin sampling at known phase or bounded odd order.

Set Q=2^bits. Given theta=s/r, the inverse QFT bin k has probability
|sum_{x<Q} exp(2 pi i x(theta-k/Q))/Q|². Factoring the sum over the
binary digits of x gives one cosine-squared factor for every output bit.
If t is the j already-sampled LOW bits, its next bit is zero with probability

    (1+cos(2 pi (Q*s-r*t) 2^(bits-j-1)/(r Q)))/2.

This factor depends only on the preceding low bits; choosing one flips the
cosine's sign. Hence these are normalized transition probabilities for the
entire Fourier law. For known order, the equally weighted mixture over
s=0,...,r−1 is exactly Shor's work-traced distribution by orthogonality.

Precision is uniform in s and in every branch. The fixed-point _Grid at
n=rQ returns each cosine within 32n/R using the scale R>1024 n³ V,
V=bits*2^precision_bits. Clamping to [-1,1] can only improve accuracy.
The sum of all bit-transition errors is therefore below 2^(−precision_bits)/2.
Using a fixed random word for the latent phase contributes at most another
2^(−precision_bits)/2 in total variation. All runtime, storage and random
bit counts for a draw are polynomial in bits, log r and precision_bits.

For 0<=h<Q, the exact conditional characteristic function E[exp(2 pi i hK/Q)]
is (1-h/Q) exp(2 pi i h*s/r)+(h/Q) exp(2 pi i (h-Q)*s/r).
This follows by expanding the squared amplitude: x-y=h mod Q leaves
Q−h pairs with difference h and h with difference h−Q. Averaging over s
replaces the two exponentials by [r divides h] and [r divides h−Q].

Arbitrary positive grid Q. sample_phase_grid(s,r,Q,p) has TV error
<2^-p and worst-case cost polynomial in log Q, the input bit lengths
and p. For dyadic Q it uses the preceding bit sampler. Otherwise reduce
theta mod 1 and let c be a nearest bin. Write m=rQ and d=Qs-rk. The
probability at k is (sin(pi*Q*d/m)/(Q*sin(pi*d/m)))², with aligned
phases handled exactly. The numerator squared is independent of k.
The normalized amplitude has modulus <=1 by its geometric sum.
For d nonzero mod m the denominator sine has magnitude >=2/m. With
both sines evaluated to component error <=1/T, T=64*m*Q*2^p, its
approximation has magnitude >=1/m. Thus the amplitude error is at
most 2m/T and the squared-magnitude error at most 5m/T. The guard
bits are included even for phases extremely close to a bin.

Give the center envelope weight 1 and every bin at circular distance
h>=1 from c weight 1/lo², where lo is the largest dyadic <=h. This
dominates its exact probability: its distance to Q*theta is >=h-1/2,
so the sine bound gives <=1/[4(h-1/2)²]<=1/h². Each noncentral shell
contributes at most 2/lo, giving total envelope mass <5. Shell masses
are integer multiples of a common dyadic unit. The antipode occurs
only once on even grids. Clip the approximate masses to this envelope.
Their L1 error is <=5Qm/T<2^-p/8, also an upper bound for TV after
normalization. The acceptance probability is >=1/6. Limit rejection
to A=8(p+4) rounds, losing at most (5/6)^A<2^-p/8. Each of at most
3A exact integer-uniform draws uses at most p+5+bit_length(3A) binary
rejection attempts; their total cap-failure probability is <2^-p/16.
On a cap failure return c. The full approximation stays within 2^-p.
"""

from math import gcd, isqrt
from random import SystemRandom

from interval_fourier_search import _BitLimit, _Grid, _below, _shells


def _zero_weight(grid, scaled_phase, order, prefix, shift):
    # The numerator returned here is on the probability grid of size 2R.
    index = 4 * ((scaled_phase-order*prefix) << shift)
    cosine = grid.at(index)[0]
    return grid.r + min(grid.r, max(-grid.r, cosine))


def sample_phase(numerator, denominator, bits, precision_bits=32, rng=None):
    """Sample one inverse-QFT bin at the supplied rational eigenphase."""
    if denominator < 1 or bits < 0 or precision_bits < 1:
        raise ValueError("expected a positive denominator and precision, and nonnegative bits")
    q = 1 << bits
    scaled_phase = (numerator % denominator)*q
    if bits == 0 or scaled_phase % denominator == 0:
        return scaled_phase // denominator
    grid = _Grid(denominator*q, bits << precision_bits, 1)
    if rng is None:
        rng = SystemRandom()
    prefix = 0
    for j in range(bits):
        weight = _zero_weight(grid, scaled_phase, denominator, prefix, bits-1-j)
        if rng.getrandbits(grid.r.bit_length()) >= weight:
            prefix |= 1 << j
    return prefix


def _grid_mass_ratio(grid, numerator_sine_sq, scaled, denominator, q, k, shell_lo):
    """Exact integer acceptance ratio for the numerically evaluated squared sine quotient."""
    sine = grid.at(2*(scaled-denominator*k))[1]
    bottom = (q*sine)**2
    top = numerator_sine_sq*max(1,shell_lo**2)
    return min(top,bottom),bottom


def sample_phase_grid(numerator, denominator, q, precision_bits=32, rng=None):
    """Sample the q-bin Fejér law of numerator/denominator on any positive integer grid."""
    if (not all(isinstance(x,int) for x in (numerator,denominator,q,precision_bits))
            or denominator<1 or q<1 or precision_bits<1):
        raise ValueError("expected integer phase, positive denominator, grid and precision")
    numerator %= denominator
    common = gcd(numerator,denominator)
    numerator //= common
    denominator //= common
    if not q & (q-1):
        return sample_phase(numerator,denominator,q.bit_length()-1,precision_bits,rng)
    scaled = numerator*q
    if scaled%denominator==0:
        return scaled//denominator
    rng = rng if rng is not None else SystemRandom()
    center = ((2*scaled+denominator)//(2*denominator)) % q
    m = denominator*q
    grid = _Grid(m,(64*m*q) << precision_bits,1)
    numerator_sine_sq = grid.at(2*q*scaled)[1]**2
    shells = _shells(q)
    unit = shells[-1][0]**2
    masses = [count*unit//max(1,lo**2) for lo,hi,count in shells]
    total = sum(masses)
    rounds = 8*(precision_bits+4)
    attempts = precision_bits+5+(3*rounds).bit_length()
    try:
        for _ in range(rounds):
            choice = _below(total,rng,attempts)
            for (lo,hi,count),mass in zip(shells,masses):
                if choice < mass:
                    break
                choice -= mass
            pos = _below(count,rng,attempts)
            positive = hi-lo+1
            offset = lo+pos if pos<positive else -(lo+pos-positive)
            k = (center+offset)%q
            top,bottom = _grid_mass_ratio(grid,numerator_sine_sq,scaled,denominator,q,k,lo)
            if _below(bottom,rng,attempts)<top:
                return k
    except _BitLimit:
        pass
    return center


def sample_known_order(order, bits, precision_bits=32, rng=None):
    """Sample the work-traced Shor law within TV distance 2^(-precision_bits)."""
    if order < 1 or bits < 0 or precision_bits < 1:
        raise ValueError("expected a positive order and precision, and nonnegative bits")
    if rng is None:
        rng = SystemRandom()
    # Each latent numerator has probability within 1/2^width of 1/order.
    width = (order-1).bit_length() + precision_bits + 1
    numerator = (rng.getrandbits(width)*order) >> width
    return sample_phase(numerator, order, bits, precision_bits, rng)


def bounded_odd_order(n, a, threshold):
    """Return the full modular order if its odd part is <=threshold, else None.

    A baby-step/giant-step search on a^(2^bit_length(n)) uses O(sqrt(T))
    modular multiplications and stored residues for T=min(threshold,n-1).
    Baby repeats first identify orders below the block width. Otherwise
    disjoint blocks (i-1)w < i*w-j <= i*w are checked in increasing order,
    each with at most one candidate. Recover the two-part by squaring a^d.
    """
    if n < 2 or gcd(a, n) != 1 or threshold < 0:
        raise ValueError("expected a unit modulo n>=2 and a nonnegative threshold")
    limit = min(threshold, n-1)
    if limit == 0:
        return None
    width = 1 + isqrt(limit-1)
    g = pow(a, 1 << n.bit_length(), n)
    babies = {1: 0}
    power = 1
    for j in range(1, width):
        power = power*g % n
        if power == 1:
            odd = j
            break
        babies[power] = j
    else:
        step = power*g % n
        giant = 1
        for i in range(1, (limit+width-1)//width+1):
            giant = giant*step % n
            if giant in babies:
                odd = i*width-babies[giant]
                if odd <= limit:
                    break
        else:
            return None
    order = odd
    residue = pow(a, odd, n)
    while residue != 1:
        residue = residue*residue % n
        order *= 2
    return order


if __name__ == "__main__":
    from cmath import exp
    from fractions import Fraction
    from math import tau
    from random import Random

    cases = 0
    for n in range(2, 60):
        for a in range(1, n):
            if gcd(a, n) != 1:
                continue
            r = 1
            residue = a
            while residue != 1:
                residue = residue*a % n
                r += 1
            odd = r//(r & -r)
            for bound in (0, 1, max(0, odd-1), odd, odd+1, n+7):
                assert bounded_odd_order(n, a, bound) == (r if odd <= bound else None)
                cases += 1
    count = 0
    for r, bits in ((1, 0), (1, 3), (4, 5), (6, 4), (9, 3), (7, 5)):
        q = 1 << bits
        average = [0.0]*q
        grid = _Grid(r*q, max(1, bits) << 24, 1) if r*q > 1 else None
        for s in range(r):
            probs = [1.0]
            for j in range(bits):
                zeros = [_zero_weight(grid, q*s, r, t, bits-1-j)/(2*grid.r)
                         for t in range(1 << j)]
                probs = [p*z for p, z in zip(probs, zeros)] + [
                    p*(1-z) for p, z in zip(probs, zeros)]
            for h in range(q):
                char = sum(p*exp(1j*tau*(h*k % q)/q) for k, p in enumerate(probs))
                expected = ((q-h)*exp(1j*tau*(h*s % r)/r)
                            + h*exp(1j*tau*((h-q)*s % r)/r))/q
                assert abs(char-expected) < 2**-24
                count += 1
            average = [p+v/r for p, v in zip(average, probs)]
        for h in range(q):
            char = sum(p*exp(1j*tau*(h*k % q)/q) for k, p in enumerate(average))
            expected = ((q-h)*(h % r == 0) + h*((h-q) % r == 0))/q
            assert abs(char-expected) < 2**-24
            count += 1
    rng = Random(27)
    assert sample_phase(-1, 4, 5, rng=rng) == 24
    assert sample_phase(1, 7, 0, rng=rng) == 0
    assert all(sample_known_order(4, 5, rng=rng) % 8 == 0 for _ in range(64))
    assert sample_phase_grid(-234,381,1,rng=rng)==0
    assert sample_phase_grid(-1,6,6,rng=rng)==5
    x,y = Random(87),Random(87)
    assert [sample_phase_grid(2,7,16,19,x) for _ in range(25)] == [
        sample_phase(2,7,4,19,y) for _ in range(25)]

    checked = 0
    for q in (3,5,6,7,9,10,15,21):
        for numerator,denominator in ((-1,11),(7,13),(2*q-1,2*q),(1,10**12+39)):
            scaled = (numerator%denominator)*q
            center = ((2*scaled+denominator)//(2*denominator))%q
            m = denominator*q
            grid = _Grid(m,(64*m*q)<<17,1)
            sq = grid.at(2*q*scaled)[1]**2
            energy = Fraction()
            for k in range(q):
                h = min((center-k)%q,(k-center)%q)
                lo = 1 << (h.bit_length()-1) if h else 0
                top,bottom = _grid_mass_ratio(grid,sq,scaled,denominator,q,k,lo)
                p = Fraction(top,bottom*max(1,lo**2))
                angle = tau*(scaled-denominator*k)/m
                direct = abs(sum(exp(1j*angle*j) for j in range(q))/q)**2
                assert abs(p-direct) < 2**-17/q
                energy += p
                checked += 1
            assert abs(energy-1)<Fraction(1,1<<17)

    # The true distance to an interior bin is below 2^-250 grid steps.
    q = (1<<191)+1
    center = q//3
    assert sample_phase_grid((center<<250)+1,q<<250,q,30,rng)==center
    q,s,r = 11,5,17
    samples = [0]*q
    for _ in range(2200):
        samples[sample_phase_grid(s,r,q,12,rng)] += 1
    reference = [abs(sum(exp(1j*tau*x*(s/r-k/q)) for x in range(q))/q)**2
                 for k in range(q)]
    assert sum(abs(c/2200-p) for c,p in zip(samples,reference))/2 < .055
    print(f"Verified {cases} order thresholds, {count} characteristic values, "
          f"{checked} non-dyadic masses and 2200 arbitrary-grid draws.")
