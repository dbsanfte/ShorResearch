"""A bounded complex Fourier sample of a half-interval indicator on Z/M.

M is a power of two, M>=2. Let b_0 be the indicator of 0<=x<M/2 and
b_1=1-b_0. Use normalized coefficients with the minus sign, so synthesis
uses exp(2πihx/M). When M<=2L retain the exact finite Fourier series.
Otherwise keep |h|<L with Fejér multiplier 1-|h|/L. This synthesizes the
convolution of b with the nonnegative kernel |sum_{j<L} exp(2πijx/M)|²/L
under normalized counting measure. The synthesized function lies in [0,1].

Draw one shell uniformly, then one frequency uniformly from that shell.
The shells are {0} and 2^j <= |h| < 2^(j+1), restricted to retained
frequencies with a single representative of the Nyquist mode. If a shell
has size m and there are S shells, the reciprocal proposal probability is
S*m. For h!=0 the geometric sum for the lower half gives zero for even h
and (1-i cot(πh/M))/M for odd h. Its magnitude is at most 1/(2|h|)
by sin(π|h|/M)>=2|h|/M. A nonzero shell has m<=2*2^j. Consequently the
exact importance weight has magnitude <=S<=1+bit_length(L). The upper
half negates all nonzero coefficients and also has constant coefficient 1/2.

The returned rational complex weight differs in Euclidean norm from the
exact coefficient/proposal ratio by <=1/scale. In _Grid the internal scale
R exceeds 1024 S M³ scale, and the sine and cosine errors are at most
η=32M/R (interval_fourier_search.py). For positive |h| the true sine is
>=2/M and its approximation >=1/M. The quotient error is at most
(M+M²/2)η <=M²η. After multiplying by S*m/M and the Fejér factor, the
error in the imaginary coordinate before final rounding is <=1/(32 scale).
The real coordinate before rounding is exact. Rounding each coordinate to
the nearest integer multiple of 1/scale leaves a complex error <1/scale.
Thus the reconstructed signal has pointwise absolute bias <=1/scale as well.
Setup and each draw take polynomial time in log M, log L, and log scale.
"""

from fractions import Fraction
from random import SystemRandom

from interval_fourier_search import _Grid, _nearest


class HalfSpectrum:
    """Importance sampler for one dyadic half bit; h is a signed frequency."""

    def __init__(self, modulus, cutoff, scale):
        if not all(isinstance(v, int) for v in (modulus, cutoff, scale)):
            raise ValueError("expected integer modulus, cutoff, and scale")
        if modulus < 2 or modulus & (modulus - 1) or cutoff < 1 or scale < 1:
            raise ValueError("expected a dyadic modulus >=2 and positive cutoff and scale")
        self.modulus = modulus
        self.cutoff = cutoff
        self.scale = scale
        self.exact_series = modulus <= 2*cutoff
        self.radius = modulus//2 if self.exact_series else cutoff-1
        self.shells = [(0, 0, 1)]
        low = 1
        while low <= self.radius:
            high = min(2*low-1, self.radius)
            size = 2*(high-low+1) - int(2*high == modulus)
            self.shells.append((low, high, size))
            low *= 2
        self.bound = len(self.shells)+1
        self.grid = _Grid(modulus, scale, len(self.shells)) if self.radius else None

    def weight(self, h, bit=0):
        """Return the rounded real and imaginary parts of coefficient/proposal."""
        if bit not in (0, 1) or abs(h) > self.radius or 2*h == -self.modulus:
            raise ValueError("expected a supported signed frequency and bit 0 or 1")
        shells = len(self.shells)
        if h == 0:
            return Fraction(_nearest(self.scale*shells, 2), self.scale), Fraction(0)
        if h % 2 == 0:
            return Fraction(0), Fraction(0)
        distance = abs(h)
        size = self.shells[distance.bit_length()][2]
        numerator = self.scale*shells*size
        denominator = self.modulus
        if not self.exact_series:
            numerator *= self.cutoff-distance
            denominator *= self.cutoff
        real = _nearest(numerator, denominator)
        cosine, sine = self.grid.at(2*distance)
        imag = _nearest(-numerator*cosine, denominator*sine)
        if h < 0:
            imag = -imag
        if bit:
            real, imag = -real, -imag
        return Fraction(real, self.scale), Fraction(imag, self.scale)

    def draw_frequency(self, rng=None):
        """Draw a signed frequency from the dyadic proposal."""
        if rng is None:
            rng = SystemRandom()
        low, high, size = self.shells[rng.randrange(len(self.shells))]
        slot = rng.randrange(size)
        width = high-low+1
        return low+slot if slot < width else -(low+slot-width)

    def draw(self, rng=None, bit=0):
        """Return (h, real_weight, imaginary_weight); rng supports randrange."""
        h = self.draw_frequency(rng)
        return (h, *self.weight(h, bit))


def check():
    from cmath import exp
    from math import pi

    class Slots:
        def __init__(self, shell, slot):
            self.choices = iter((shell, slot))

        def randrange(self, n):
            v = next(self.choices)
            assert 0 <= v < n
            return v

    weights_checked = 0
    for m in (2, 4, 8, 16, 32, 64):
        for l in (1, 2, 3, 5, 8, 13, m//2, m):
            sampler = HalfSpectrum(m, l, 1 << 20)
            for bit in (0, 1):
                half = range(bit*(m//2), (bit+1)*(m//2))
                spectrum = {}
                for j, (_, _, size) in enumerate(sampler.shells):
                    for slot in range(size):
                        h, re, im = sampler.draw(Slots(j, slot), bit)
                        assert h not in spectrum
                        coeff = sum(exp(-2j*pi*h*x/m) for x in half)/m
                        if not sampler.exact_series:
                            coeff *= 1-abs(h)/l
                        inv_prob = len(sampler.shells)*size
                        weight = complex(re, im)
                        assert abs(weight - inv_prob*coeff) < 1/sampler.scale
                        assert abs(weight) <= sampler.bound
                        spectrum[h] = weight/inv_prob
                        weights_checked += 1
                if sampler.exact_series:
                    assert len(spectrum) == m
                for x in range(m):
                    signal = sum(w*exp(2j*pi*h*x/m) for h,w in spectrum.items())
                    if sampler.exact_series:
                        expected = int(x in half)
                    else:
                        expected = sum(abs(sum(exp(2j*pi*j*(x-y)/m) for j in range(l)))**2
                                       for y in half)/(l*m)
                    assert abs(signal-expected) < 1/sampler.scale
    large = HalfSpectrum(1 << 192, 32, 1 << 40)
    assert large.weight(-1)[1] == -large.weight(1)[1] and large.weight(1)[1] < 0
    print(f"Verified {weights_checked} signed importance weights and both half-bit reconstructions.")


if __name__ == "__main__":
    check()
