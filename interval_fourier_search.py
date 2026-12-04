"""Find heavy Fourier coefficients of a bounded real chosen-point oracle on Z/n.

For |f|<=B and 0<tau<=B, normalize g=f/B and put a=tau/B, S=1+bit_length(n//2).
The normalized coefficient is ghat(k)=sum_x g(x)e(-kx/n)/n, e(t)=exp(2 pi i t).
For a frequency interval I=[l,u), its energy is

    sum_{k in I} |ghat(k)|^2 = E_{x,h uniform} g(x)g(x+h) Re D_I(h),
    D_I(h) = sum_{k in I} e(kh/n).

This is Fourier orthogonality applied to the cyclic autocorrelation. Put h=0
in one shell; the others have 2^j <= d=min(h,n-h) < 2^(j+1). Choose one
of the S nonempty shells uniformly, then h uniformly in that shell and x
uniformly modulo n. A shell of size m gives the importance multiplier
W_I(h)=(S*m/n) Re D_I(h). At h=0, |W|=S*|I|/n. Else the geometric sum
gives |D_I(h)|<=1/sin(pi*d/n)<=n/(2d), while m<=2*2^j. Hence |W|<=S.
This bounds each unbiased energy observation by S regardless of interval size.

Bisect the frequency intervals and retain children with estimated energy
at least 3a^2/4. With energy error <=a^2/4 every heavy mode survives and
each survivor has energy >=a^2/2. Disjointness and Parseval bound the
number retained by C=ceil(2/a^2) at every depth, including singletons
carried forward. Abort with None if the cap is exceeded. At depth d draw
a new independent batch; all candidate intervals at that depth can share
it. Conditional on all earlier batches there are at most 2C candidates.
For t samples the chance of sampling error >a^2/5 in any particular
estimate is <=2 exp(-t a^4/(50 S^2)) by Hoeffding. There are no more
than 2C ceil(log_2 n) interval tests before termination. The sample size
below pays this union bound and another bound for capped random-bit rejection.

Numerical error. Integer and rational oracle outputs are accepted directly;
a returned float represents its exact dyadic value. The oracle defines one
fixed signal, even at repeated positions. Round g to multiples of 1/V, with
V a power of two >=1024 S/a^2. The two rounded samples change an observation
by <=S/V. The trigonometric weight is rounded to the same grid with error
<=1/V. To see this, let R>=1024 S n^3 V be the internal integer scale.
_primitive evaluates w=e^(pi i/(2n)) with guard bits by Machin's formula
and the sine/cosine series; its initial complex error is <=2/R. Each subsequent
complex multiplication has rounding error <=2/R. A product of j copies
therefore has error <=(1+2/R)^(2j-1)-1, counting leaves and internal
nodes in the expanded binary product tree. For j<4n this is <=32n/R.
The real Dirichlet kernel is sin(pi |I| h/n) cos(pi(l+u-1)h/n)/sin(pi h/n).
The true denominator is >=2/n for h!=0; its approximation is >=1/n. If
each trig value is accurate to eta=32n/R, the quotient error is <=4n^2 eta.
Multiplying by S*m/n and rounding changes the weight by <1/V. The combined
arithmetic error <=(S+1)/V is less than a^2/20. Sums and threshold
comparisons use integers. A real oracle evaluated to known pointwise error
epsilon instead targets a fixed approximation; each true Fourier coefficient
then changes by <=epsilon, which can be allowed for in the threshold.

For small n the implementation computes all coefficients by Bluestein's
chirp identity and three packed integer convolutions. It only takes this
path when n is at most the polynomial sample budget. Each normalized complex
coefficient, up to an irrelevant unit phase, is accurate to <=2/V: there
are two unit chirps per summand, each accurate to eta, and one rounded
signal value. Thresholding its magnitude squared at 3a^2/4 therefore also
includes every true magnitude >=a and emits only magnitudes >=a/sqrt(2).
The sparse branch uses poly(log n, B/tau, failure_bits) operations,
random bits, and chosen evaluations. This is not a random-example-only
procedure: it requests g(x+h) as well as g(x). For general background
on significant Fourier coefficient search on finite groups, see Akavia,
https://people.csail.mit.edu/akavia/encyclopediaHFC.pdf .
"""

from fractions import Fraction
from math import ceil
from random import SystemRandom

from interval_projection import _multiply


def _nearest(numerator, denominator):
    return (2 * numerator + denominator) // (2 * denominator)


def _primitive(n, r):
    """Fixed-point sin and cos at pi/(2n), n>=2, within 1/r in each coordinate.

    At the finer scale p, each rounded arctan term has error <=1/(2p)
    and the first omitted term is <1/p. There are <d=p.bit_length()+1 terms.
    Machin's formula therefore gives absolute pi error <=20(d+1)/p.
    Rounding the reduced angle contributes <=1/(2p). Its magnitude is <=1.
    In each sine/cosine term recurrence the multiplier has magnitude <=1/2,
    so individual term rounding errors accumulate to <=1/p per term.
    The first omitted Taylor term after d iterations is <1/p by the factorial
    bound. Before the final rounding the coordinate error is <=24(d+2)/p,
    which is <1/(2r) for the specified guard scale.
    """
    p = 128 * r * (r.bit_length() + 16)**2
    d = p.bit_length() + 1

    def arctan(q):
        total, sign, power, index = 0, 1, q, 1
        while index * power <= p:
            total += sign * _nearest(p, index * power)
            sign, power, index = -sign, power * q * q, index + 2
        return total

    angle = _nearest(16 * arctan(5) - 4 * arctan(239), 2*n)
    re = even = p
    im = odd = angle
    for i in range(1, d + 1):
        even = _nearest(-even * angle**2, p*p * (2*i-1) * 2*i)
        odd = _nearest(-odd * angle**2, p*p * 2*i * (2*i+1))
        re += even
        im += odd
    return _nearest(re * r, p), _nearest(im * r, p)


class _Grid:
    """Fixed-point complex powers of exp(pi*i/(2*n))."""

    def __init__(self, n, scale, shells):
        self.n = n
        self.scale = scale
        self.r = 1 << (1024 * shells * n**3 * scale).bit_length()
        self.powers = [_primitive(n, self.r)]
        for _ in range(1, (4 * n - 1).bit_length()):
            self.powers.append(self.multiply(self.powers[-1], self.powers[-1]))
        self.cache = {0: (self.r, 0)}

    def multiply(self, z, w):
        x, y = z
        u, v = w
        return _nearest(x*u - y*v, self.r), _nearest(x*v + y*u, self.r)

    def at(self, index):
        index %= 4 * self.n
        if index not in self.cache:
            bits = index
            value = None
            while bits:
                lowest = bits & -bits
                power = self.powers[lowest.bit_length() - 1]
                value = power if value is None else self.multiply(value, power)
                bits -= lowest
            self.cache[index] = value
        return self.cache[index]

    def weight(self, lo, hi, h, shell_mass):
        """Return V times the importance multiplier, rounded to an integer."""
        scaled = self.scale * shell_mass
        if h == 0:
            return _nearest(scaled * (hi - lo), self.n)
        numerator = self.at(2 * (hi - lo) * h)[1] * self.at(2 * (lo + hi - 1) * h)[0]
        denominator = self.n * self.r * self.at(2 * h)[1]
        return _nearest(scaled * numerator, denominator)


def _shells(n):
    result = [(0, 0, 1)]
    low = 1
    while low <= n // 2:
        high = min(2 * low - 1, n // 2)
        size = 2 * (high - low + 1) - int(2 * high == n)
        result.append((low, high, size))
        low *= 2
    return result


class _BitLimit(Exception):
    pass


def _below(limit, rng, attempts):
    if limit == 1:
        return 0
    width = (limit - 1).bit_length()
    for _ in range(attempts):
        k = rng.getrandbits(width)
        if k < limit:
            return k
    raise _BitLimit


def _batch(n, shells, signal, samples, rng, attempts):
    totals = {}
    for _ in range(samples):
        low, high, size = shells[_below(len(shells), rng, attempts)]
        i = _below(size, rng, attempts)
        count = high - low + 1
        h = low + i if i < count else n - (low + i - count)
        x = _below(n, rng, attempts)
        totals[h] = totals.get(h, 0) + signal(x) * signal((x + h) % n)
    return totals


def _dense(n, signal, grid, ratio):
    """Bluestein with ordinary linear convolutions implemented by Kronecker packing."""
    v, r = grid.scale, grid.r
    sequence = []
    for x in range(n):
        re, im = grid.at(-2 * x * x)
        value = signal(x)
        sequence.append((value * re, value * im))
    chirp = [grid.at(2 * h * h) for h in range(1 - n, n)]
    modulus = 1 << (32 * n * v * (r + 1)**2).bit_length()

    def convolution(term):
        left = [term(re, im) % modulus for re, im in sequence]
        right = [term(re, im) % modulus for re, im in chirp]
        return _multiply(left, right, modulus)[n-1:2*n-1]

    rr = convolution(lambda re, im: re)
    ii = convolution(lambda re, im: im)
    both = convolution(lambda re, im: re + im)
    denominator = n * v * r * r
    cutoff = 3 * (ratio.numerator * denominator) ** 2
    multiplier = 4 * ratio.denominator**2
    output = []
    for k in range(n):
        re = (rr[k] - ii[k] + modulus//2) % modulus - modulus//2
        im = (both[k] - rr[k] - ii[k] + modulus//2) % modulus - modulus//2
        if multiplier * (re*re + im*im) >= cutoff:
            output.append(k)
    return output


def heavy_frequencies(n, oracle, bound, threshold, failure_bits=8, rng=None, dense_limit=32768):
    """List all modes with magnitude >=threshold; None denotes a detectable abort.

    On success of the probabilistic guarantee every listed magnitude is
    >=threshold/sqrt(2). Failure probability is at most 2^(-failure_bits).
    oracle(t) supplies a fixed real value in [-bound,bound]. Set dense_limit=0
    to always use the interval estimator. rng, if supplied, supports getrandbits.
    """
    bound, threshold = Fraction(bound), Fraction(threshold)
    if n < 1 or bound <= 0 or threshold <= 0 or dense_limit < 0:
        raise ValueError("expected a positive length, bound, threshold, and nonnegative dense limit")
    if not isinstance(failure_bits, int) or failure_bits < 1:
        raise ValueError("expected positive integer failure_bits")
    if threshold > bound:
        return []
    ratio = threshold / bound
    shells = _shells(n)
    count = len(shells)
    scale = 1 << ceil(1024 * count / ratio**2).bit_length()
    seen = {}

    def signal(t):
        if t not in seen:
            value = Fraction(oracle(t)) / bound
            if abs(value) > 1:
                raise ValueError("oracle value exceeds its supplied bound")
            seen[t] = round(scale * value)
        return seen[t]

    if n == 1:
        value = abs(Fraction(oracle(0)))
        if value > bound:
            raise ValueError("oracle value exceeds its supplied bound")
        return [0] if value >= threshold else []
    cap = ceil(2 / ratio**2)
    depth = (n - 1).bit_length()
    confidence = failure_bits + 2 + (4 * cap * depth).bit_length()
    samples = ceil(50 * count**2 * confidence / ratio**4)
    grid = _Grid(n, scale, count)
    if n <= min(dense_limit, samples):
        return _dense(n, signal, grid, ratio)

    rng = SystemRandom() if rng is None else rng
    attempts = failure_bits + 2 + (3 * depth * samples).bit_length()
    cutoff = 3 * ratio.numerator**2 * samples * scale**3
    multiplier = 4 * ratio.denominator**2
    active = [(0, n)]
    try:
        while any(hi - lo > 1 for lo, hi in active):
            totals = _batch(n, shells, signal, samples, rng, attempts)
            occupied = [(h, total, count * shells[min(h, n-h).bit_length()][2])
                        for h, total in totals.items() if total]
            next_level = []
            for lo, hi in active:
                if hi - lo == 1:
                    next_level.append((lo, hi))
                    continue
                mid = (lo + hi) // 2
                for start, stop in ((lo, mid), (mid, hi)):
                    value = sum(total * grid.weight(start, stop, h, mass)
                                for h, total, mass in occupied)
                    if multiplier * value >= cutoff:
                        next_level.append((start, stop))
            if len(next_level) > cap:
                return None
            active = next_level
    except _BitLimit:
        return None
    return [lo for lo, _ in active]


def check():
    from cmath import exp
    from math import pi
    from random import Random

    rng = Random(78333)
    energy_checks = 0
    for n in (6, 9, 12, 13, 16):
        values = ([int(x % 3 == 0) for x in range(n)] if n == 12 else
                  [rng.choice((-1, 1)) for _ in range(n)])
        spectrum = [sum(values[x] * exp(-2j*pi*k*x/n) for x in range(n)) / n
                    for k in range(n)]
        shells = _shells(n)
        scale = 1 << 25
        grid = _Grid(n, scale, len(shells))
        autocorrelation = [sum(values[x] * values[(x+h) % n] for x in range(n))
                           for h in range(n)]
        for lo in range(n):
            for hi in range(lo + 1, n + 1):
                estimated = Fraction()
                for h, corr in enumerate(autocorrelation):
                    mass = len(shells) * shells[min(h, n-h).bit_length()][2]
                    estimated += Fraction(corr * grid.weight(lo, hi, h, mass),
                                          n * mass * scale)
                if n == 12:
                    exact = Fraction(sum(lo <= k < hi for k in (0, 4, 8)), 9)
                    assert abs(estimated - exact) <= Fraction(1, scale)
                else:
                    expected = sum(abs(z)**2 for z in spectrum[lo:hi])
                    assert abs(float(estimated) - expected) <= 1 / scale
                energy_checks += 1
        output = heavy_frequencies(n, values.__getitem__, 1, Fraction(1, 4))
        assert {k for k,z in enumerate(spectrum) if abs(z) >= 0.25} <= set(output)
        assert all(abs(spectrum[k]) >= 0.25 / 2**0.5 - 1e-12 for k in output)
    # An exactly rational synthetic signal on an arbitrary odd composite.
    n = 101 * 103
    square_wave = lambda x: 1 if (3451 * x) % n < n//2 else -1
    dense = heavy_frequencies(n, square_wave, 1, Fraction(3, 5), failure_bits=6)
    assert set(dense) == {3451, n-3451}
    # Force the actual shell sampler on a non-power-of-two domain.
    sparse = heavy_frequencies(10, lambda t: 1 if t % 2 == 0 else -1,
                               1, 1, failure_bits=3, rng=rng, dense_limit=0)
    assert sparse == [5]
    print(f"Verified {energy_checks} complete interval energies, dense modes {dense}, "
          f"and sampled interval search {sparse}.")


if __name__ == "__main__":
    check()
