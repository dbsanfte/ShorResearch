"""Sample low bits of the multiplier-averaged parity Fourier law.

ParityHistogram(N,a,Q,L,H) samples Y mod L from parity_orbit.py within
TV distance 1/H, without an order or Fourier-sampling oracle. N>=3 is
odd, a is a unit, L divides the dyadic Q, and H>=1 is an integer.
Independent draws can reuse the preprocessing. The law on L bins equals
the L-point parity ensemble at g=a^(Q/L): summing over the original bin
class leaves time pairs in the same class x0 mod Q/L, and multiplication
by a^x0 permutes the uniform multiplier u.

Work-register truncation. Write f(z)=(-1)^z on canonical residues and
t=(N-1)/2. Its coefficient at frequency t*v, for -N<v<=N odd, is
(1+i*cot(pi*v/(2N)))/N by the finite geometric series. Its magnitude is
at most 1/|v|. Keeping |v|<=128H² drops squared norm <=1/(64H²).
Normalizing the projection costs at most 1/(8H) in measurement TV
(pure-state trace distance, also after the controlled dilations/DFT).
Let S be the retained index count. Round each real and imaginary part
to integers on scale T=256HS. The sine denominator has magnitude >=1/N.
_Grid at scale 32NT gives component errors <=1/(32NT) before division
(see interval_fourier_search.py); the resulting cotangent/N error is
<=1/(8T). Thus the rounded vector differs by <=2*sqrt(S)/T in norm.
Normalizing it costs <=4*sqrt(S)/(T*sqrt(1-1/64)) in TV. Below c_v
denotes an integer complex pair; its common scale cancels.

Separate gcd(v,N)=d classes: dilation never mixes additive frequencies
in different classes. Sample class d with weight W=sum |c_v|², then work
with unit labels v/d modulo N/d. This also handles retained nonunits.
Set D=L unless the local order r=ord_(N/d)(g) is smaller, in which case
set D=r. Baby-step/giant-step tests r<L, then lists the triples
(v,w,j), 0<j<D, g^j v=w. Share a table of v*g^i across v and look up
w*g^(-M*h), M=ceil(sqrt(D)). Each ordered pair has at most one valid j.
For the last partially filled giant step the untrimmed interval extends
by <M<=D; hence at most two raw hits per ordered pair. Modulus 1 has
one label and order 1. The scaled D-bin probability is exactly

    D*p(y) = 1 + (2/W) Re sum_(v,w,j) (1-j/D)c_v conj(c_w)e(-jy/D).

The formula follows by setting j=x-x' in the squared amplitude and
averaging u. The sum of absolute off-constant coefficients is at most
2*(sum |c_v|)^2/W <= 2*S. A computable uniform rejection envelope uses
|Re c_v|+|Im c_v| as an upper bound for |c_v|.
Approximate each unit phase to within 2/T1 with T1=1024H(1+S).
After clipping the scaled density to its envelope, pointwise error is
<=4*S/T1. A nonnegative perturbed density whose unnormalized L1 error
is eta differs by <=eta in TV after normalization (triangle inequality).

Short order. Stationarity under translating u makes the r-cycle temporal
Fourier components orthogonal after averaging u: shifting time by one
permutes u, multiplying any cross moment j!=k by e((j-k)/r). Therefore
after sampling j on D=r the L-bin conditional law is exactly
K(y)=|sum_(x<L)e(x*(j/r-y/L))/L|². At distance h>=1 from the nearest
bin it is at most 1/[4(h-1/2)^2] <=1/h². Give the center envelope weight
1 and shell 2^s<=h<2^(s+1) point weight 4^(-s); total envelope mass <5.
Because L is dyadic, evaluate the normalized sum as a product of
(1+e(2^i*(j/r-y/L)))/2. Rounding phases to within 2/T2 with
T2=1024*H*L*(1+log2 L) changes the product by at most
(1+1/T2)^log2(L)-1 <=2*log2(L)/T2, and its squared magnitude by at
most 6*log2(L)/T2. The unnormalized L1 error after clipping is <1/(100H).
All subsequent probability arithmetic is rational. Adding the truncation,
rounding and rejection-law errors leaves total TV <1/H.

Preprocessing takes O(S*sqrt(min(L,N))+S²) expected hash-table/ring
operations up to factors polynomial in log(NQH). The same bound holds
for peak storage (the baby table is temporary). Indeed the local order
is <N/d whenever N/d>1, so that number can cap the initial search.
For distinct gcd classes sum their label counts to S. Expected sampling
cost is O(S²*log²(2S)) up to the same polynomial factors: the average
envelope, weighted by the class energies W, is O(log²(2S)), since the
full retained coefficient L1 norm is O(log(2S)) before common scaling
(sum 1/|v| plus O(S/T) rounding), and its energy is bounded below.
Integer sizes are polynomial in log(NQH), including O(log L)
fixed-point denominators multiplied together. Here S<=min(N,128H²+1).
This is a square-root algorithm in bucket count L. Full Shor precision
can require exponentially large L in the bit length of N.
"""

from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt
from random import SystemRandom

from interval_fourier_search import _Grid, _nearest


def _phase(grid, index, scale):
    """Fixed-point phase with a bounded cache for arbitrary query positions."""
    re, im = grid.at(index)
    reduced = index % (4*grid.n)
    if reduced:
        grid.cache.pop(reduced, None)
    return _nearest(re*scale, grid.r), _nearest(im*scale, grid.r)


def _order_below(modulus, base, limit):
    if modulus == 1:
        return 1
    width = 1+isqrt(limit-1)
    residue = 1
    table = {}
    for i in range(width):
        table[residue] = i
        residue = residue*base % modulus
        if residue == 1:
            return i+1 if i+1 < limit else None
    step = pow(residue, -1, modulus)
    target = step
    for start in range(width, limit, width):
        i = table.get(target)
        if i is not None and start+i < limit:
            return start+i
        target = target*step % modulus
    return None


def _lag_terms(modulus, base, width, coefficients):
    """Accumulate c_v*conj(c_w) at each positive lag j<width."""
    if width == 1:
        return {}
    block = 1+isqrt(width-1)
    baby = defaultdict(list)
    for v in coefficients:
        value = v
        for i in range(block):
            baby[value].append((v, i))
            value = value*base % modulus
    jump = pow(base, -block, modulus)
    terms = {}
    for w, (wr, wi) in coefficients.items():
        value = w
        for start in range(0, width, block):
            for v, i in baby.get(value, ()):
                lag = start+i
                if 0 < lag < width:
                    vr, vi = coefficients[v]
                    re, im = terms.get(lag, (0, 0))
                    terms[lag] = (re+vr*wr+vi*wi, im+vi*wr-vr*wi)
            value = value*jump % modulus
    return terms


class _Component:
    def __init__(self, modulus, base, bins, coefficients, accuracy, rng, search_grid=None,
                 *, known_order=None):
        self.rng = rng
        search_grid = bins if search_grid is None else min(bins, search_grid)
        period = (_order_below(modulus, base, min(search_grid, modulus))
                  if known_order is None else (known_order if known_order < bins else None))
        self.bins = bins if period is not None else search_grid
        self.width = period or self.bins
        self.weight = sum(re*re+im*im for re,im in coefficients.values())
        upper_l1 = sum(abs(re)+abs(im) for re,im in coefficients.values())
        self.envelope = 1+(2*upper_l1**2+self.weight-1)//self.weight
        self.terms = (_lag_terms(modulus, base, self.width, coefficients)
                      if len(coefficients) > 1 else {})
        self.scale = 1024*accuracy*(1+len(coefficients))
        self.grid = _Grid(self.width, self.scale, 1)
        if self.width < self.bins:
            bins = self.bins
            self.kernel_scale = 1024*accuracy*bins*bins.bit_length()
            self.kernel_grid = _Grid(self.width*bins, self.kernel_scale, 1)
            # Store shell masses in integer units of 1/2^(2*max_shell).
            half = bins//2
            top = (half.bit_length()-1)*2
            self.shells = [(0, 1, 1 << top)]
            lo = 1
            while lo <= half:
                hi = min(2*lo-1, half)
                count = 2*(hi-lo+1)-int(hi == half)
                self.shells.append((lo, count, (1 << top)*count//(lo*lo)))
                lo *= 2
            self.shell_mass = sum(mass for _,_,mass in self.shells)

    def density(self, y):
        """Approximate width*p(y) as a clipped nonnegative rational."""
        denom = self.weight*self.width*self.scale
        score = denom
        for lag,(re,im) in self.terms.items():
            x,z = _phase(self.grid, -4*lag*y, self.scale)
            score += 2*(self.width-lag)*(re*x-im*z)
        return Fraction(min(self.envelope*denom, max(0, score)), denom)

    def _fejer_mass(self, j, y):
        delta = j*self.bins-y*self.width
        real, imag, denominator = 1, 0, 1
        scale = self.kernel_scale
        for i in range(self.bins.bit_length()-1):
            x,z = _phase(self.kernel_grid, 4*(delta << i), scale)
            real, imag = real*(scale+x)-imag*z, imag*(scale+x)+real*z
            denominator *= 2*scale
        return Fraction(real*real+imag*imag, denominator*denominator)

    def _smear(self, j):
        center = (2*self.bins*j+self.width)//(2*self.width)
        while True:
            choice = self.rng.randrange(self.shell_mass)
            for lo,count,mass in self.shells:
                if choice < mass:
                    break
                choice -= mass
            if lo:
                pos = self.rng.randrange(count)
                positive = min(2*lo-1, self.bins//2)-lo+1
                offset = lo+pos if pos < positive else -(lo+pos-positive)
            else:
                offset = 0
            y = (center+offset) % self.bins
            accept = min(1, self._fejer_mass(j,y)*max(1,lo*lo))
            if self.rng.randrange(accept.denominator) < accept.numerator:
                return y

    def sample(self):
        while True:
            j = self.rng.randrange(self.width)
            if not self.terms:
                return self._smear(j) if self.width < self.bins else j
            probability = self.density(j)/self.envelope
            if self.rng.randrange(probability.denominator) < probability.numerator:
                return self._smear(j) if self.width < self.bins else j


def _block_search_grid(bins, outcomes, count, inverse_error):
    """A dyadic proxy with the boundary error proved in fourier_blocks.py."""
    threshold = 512*count*outcomes*inverse_error**2
    return min(bins, 1 << (threshold-1).bit_length())


class ParityHistogram:
    """Draw Y mod bins, or its highest log2(block_bins) bits if specified."""

    def __init__(self, n, a, q, bins, inverse_error=8, rng=None, *, block_bins=None):
        if (not all(isinstance(v,int) for v in (n,a,q,bins,inverse_error))
                or n < 3 or n%2 == 0 or gcd(a,n) != 1
                or q < 1 or q & (q-1) or bins < 1 or q%bins or inverse_error < 1):
            raise ValueError("expected odd N, a unit, dyadic Q, L dividing Q and integer H>=1")
        self.outcomes = bins if block_bins is None else block_bins
        if not isinstance(self.outcomes, int) or self.outcomes < 1 or bins % self.outcomes:
            raise ValueError("block_bins must be a positive divisor of bins")
        requested_error = inverse_error
        if self.outcomes < bins:
            inverse_error *= 2
        self.rng = rng if rng is not None else SystemRandom()
        bound = min(n, 128*inverse_error**2)
        low = max(-n+1, -bound)
        indices = range(low if low%2 else low+1, bound+1, 2)
        scale = 256*inverse_error*len(indices)
        grid = _Grid(n, 32*n*scale, 1)
        groups = defaultdict(dict)
        for v in indices:
            divisor = gcd(v,n)
            real = _nearest(scale, n)
            cos, sin = grid.at(v)
            imag = _nearest(scale*cos, n*sin) if v != n else 0
            if real or imag:
                groups[n//divisor][(v//divisor) % (n//divisor)] = (real, imag)
        g = pow(a, q//bins, n)
        self.components = [
            _Component(m, g % m, bins, terms, inverse_error, self.rng,
                       _block_search_grid(bins, self.outcomes, len(terms), requested_error))
            for m, terms in groups.items()
        ]
        self.weight = sum(part.weight for part in self.components)

    def sample(self):
        choice = self.rng.randrange(self.weight)
        for part in self.components:
            if choice < part.weight:
                return part.sample()*self.outcomes//part.bins
            choice -= part.weight
        raise ArithmeticError("empty spectral mixture")


if __name__ == "__main__":
    from cmath import exp
    from math import tau
    from random import Random

    def direct(n, a, q, bins):
        roots = [exp(-1j*tau*y/q) for y in range(q)]
        orbit = [pow(a,x,n) for x in range(q)]
        result = [0.]*bins
        for u in range(n):
            signal = [1-2*((u*z % n) & 1) for z in orbit]
            for y in range(q):
                amplitude = sum(sign*roots[x*y % q] for x,sign in enumerate(signal))/q
                result[y % bins] += abs(amplitude)**2/n
        return result

    def reference_law(hist, bins):
        output = [0.]*bins
        for part in hist.components:
            masses = [float(part.density(j)) for j in range(part.width)]
            norm = sum(masses)
            for j,mass in enumerate(masses):
                weight = (part.weight/hist.weight)*mass/norm
                if part.width == bins:
                    output[j] += weight
                else:
                    kernel = [float(part._fejer_mass(j,y)) for y in range(bins)]
                    total = sum(kernel)
                    for y,value in enumerate(kernel):
                        output[y] += weight*value/total
        return output

    rng = Random(1409)
    cases = ((3,2,4,1), (15,2,8,8), (15,2,32,8), (25,2,16,8),
             (35,2,32,16), (37,2,16,8), (521,3,8,8))
    for n,a,q,bins in cases:
        hist = ParityHistogram(n,a,q,bins,1,rng)
        actual = reference_law(hist,bins)
        expected = direct(n,a,q,bins)
        assert abs(sum(actual)-1) < 1e-9
        assert sum(abs(x-y) for x,y in zip(actual,expected))/2 < .02

    # Compare the actual random draws with an independently evaluated
    # distribution, including nonaligned short order (3) at length 8.
    n,a,q,bins = 7,2,8,8
    hist = ParityHistogram(n,a,q,bins,2,rng)
    assert any(part.width==3 for part in hist.components)
    probs = direct(n,a,q,bins)
    observed = [0]*bins
    for _ in range(1200):
        observed[hist.sample()] += 1
    assert sum(abs(x/1200-y) for x,y in zip(observed,probs))/2 < .08

    # Check meet-in-the-middle local periods and every lag against direct
    # enumeration, including a partial final giant step.
    checks = 0
    for modulus in range(3,40,2):
        for base in range(1,modulus):
            if gcd(base,modulus) != 1:
                continue
            for limit in (1,4,7,13,16):
                actual = next((i for i in range(1,limit)
                               if pow(base,i,modulus)==1), None)
                assert _order_below(modulus,base,limit) == actual
                width = actual or limit
                coeff = {v:(v,1-v) for v in (1,2,4) if v<modulus}
                target = {}
                for j in range(1,width):
                    re = im = 0
                    for v,(x,y) in coeff.items():
                        w = v*pow(base,j,modulus) % modulus
                        if w in coeff:
                            u,z = coeff[w]
                            re += x*u+y*z
                            im += y*u-x*z
                    if re or im:
                        target[j] = re,im
                observed_lags = _lag_terms(modulus,base,width,coeff)
                assert {j:t for j,t in observed_lags.items() if t!=(0,0)} == target
                checks += 1
    print(f"Checked {checks} period/lag tables, {len(cases)} complete histograms "
          "and 1200 nonaligned short-order samples.")
