"""Jointly sample the low bits and a separated upper block of one Shor bin.

Let R*M divide L, L divide Q, and all four be powers of two. The output
is (Y mod R, floor((Y mod L)*M/L)) from the ordinary work-register law,
within total variation 1/H. R and M are the numbers of possible outcomes
of the two blocks. Put J=L/R and g=a^(Q/L) mod N. Projection to Y mod L
is the ordinary L-grid measurement for g (fourier_blocks.py).

Exact conditioning. Write y=w+Rt and the time index as x=iJ+j. Its work
amplitude is J^-1 sum_(j<J) e(-j*(t/J+w/L)) U_g^j V_w, with e(z)=exp(2πiz),
U_g|z>=|gz>, and V_w=R^-1 sum_(i<R) e(-iw/R)|g^(iJ)>.
Summing the squared norm over t leaves ||V_w||² by orthogonality.
Thus w has that probability, and t measures the normalized work vector
at phase shifted by -w/L. The desired upper block equals floor(t*M/J):
w/R<1 and J/M is an integer. When the R labels are distinct, w is
exactly uniform and the conditional vector has R equal-magnitude entries.
If labels repeat, their first return gives r'=ord(g^J)<R. Testing
r'*2^i, 0<=i<=log2 J, finds r=ord(g), since r/r'=gcd(r,J).
In this case use an unconditional uniform latent j/r and the full L-grid
Fejér law, taking both blocks from the same resulting bin.

Proxy. Let D be the least power of two >=1024*R*M*H². If J<=D, search
for r<L and sample the ordinary L-grid directly; for r>=L it is uniform.
Otherwise search for r<D. If found, again use the original L-grid. When
r>=D and the R labels are distinct, use the D-grid measurement of V_w
at g, omitting its shift. To bound this approximation, diagonalize the
g-orbit. Each latent point j/r for normalized V_w has probability <=R/r
by Cauchy-Schwarz. Put s=1/(32RMH). At most M*(2sr+1) latent points,
counted with multiplicity, are within s turns of an upper-block boundary.
The shift has magnitude <1/J<=s/2. Conditional on any latent point,
a B-grid Fejér measurement deviates by more than s/2 from its center
with probability <=4/(Bs), from summing the squared geometric-series
tail (B>=D). Coupling the J- and D-readouts through the same point
bounds their block TV by RM*(2s+1/r)+8/(Ds)<0.315/H.

The conditional scaled proxy density at z is exactly

    1 + 2 sum_(m,d) (1-|m|/R)(1-d/D) cos(2*pi*(mw/R-dz/D)).

Here 0<|m|<R, 0<d<D and g^d=g^(mJ). Expanding its squared amplitude,
a positive lag d matches initial labels i and i+m for R-|m| choices.
Because r>=D there is at most one d per m. Shared baby steps up to
ceil(sqrt(RD)) and giant steps for each target find the entire list
in O(sqrt(RD)+R) expected hash-table operations. Each hit supplies a
nonzero verified multiple |mJ-d| of r (since J>D); multiply by Q/L
to obtain one for the original a. If the list is empty, both proxy
blocks are independent fair bits. Consequently initialization either
produces an order multiple or certifies the joint law to be within
1/H of independent fair blocks. The sampler handles both outcomes.

Uniform rejection uses envelope 2R: the sum of absolute nonconstant
weights is at most 2(R-1). The fixed-point phase error on scale
1024RHD changes the scaled density by <1/(128HD), uniformly in w.
Clipping and normalization change sampling TV by at most that error.
The separate known-order Fejér branch inherits the <1/(100H) error
proved in parity_histogram.py. All choices deciding that branch precede
the sampling of w.

Preprocessing takes O(R*H*sqrt(M)+R) expected modular/hash operations,
and subsequent independent draws O(R²) expected arithmetic operations,
up to polynomial factors in log(NQH). Peak storage obeys the preprocessing
bound. This holds for all inputs and is independent of the gap between
the blocks. It does not give polynomial preprocessing for an arbitrarily
long requested block.
"""

from fractions import Fraction
from math import gcd, isqrt
from random import SystemRandom

from interval_fourier_search import _Grid
from parity_histogram import _Component, _order_below, _phase


def _cross_lags(n, g, stride, low_bins, grid):
    """List every g^d=g^(m*stride) with d in [1,grid), assuming ord(g)>=grid."""
    width = min(grid, 1+isqrt(low_bins*grid-1))
    value = 1
    baby = {}
    for i in range(width):
        baby[value] = i
        value = value*g % n
    jump = pow(value, -1, n)
    step = pow(g, stride, n)
    target = pow(step, 1-low_bins, n)
    hits = []
    for m in range(1-low_bins, low_bins):
        if m:
            value = target
            for start in range(0, grid, width):
                i = baby.get(value)
                if i is not None and 0 < start+i < grid:
                    hits.append((m, start+i))
                    break
                value = value*jump % n
        target = target*step % n
    return hits


class JointShorBlocks:
    """sample() returns (low residue, upper block) from a single simulated readout."""

    def __init__(self, n, a, q, bins, low_bins, upper_bins, inverse_error=8, rng=None):
        values = (n,a,q,bins,low_bins,upper_bins,inverse_error)
        if (not all(isinstance(v,int) for v in values) or n < 2 or gcd(a,n) != 1
                or q < 1 or q & (q-1) or bins < 1 or q%bins or low_bins < 1
                or upper_bins < 1 or bins%(low_bins*upper_bins) or inverse_error < 1):
            raise ValueError("expected a unit, dyadic R*M|L|Q and positive inverse error")
        self.rng = rng if rng is not None else SystemRandom()
        self.bins = bins
        self.low = low_bins
        self.upper = upper_bins
        self.order_multiple = None
        self.full = None
        self.hits = []
        self.grid = 1 << (1024*low_bins*upper_bins*inverse_error**2-1).bit_length()
        stride = bins//low_bins
        g = pow(a, q//bins, n)
        period = None
        if stride <= self.grid:
            period = _order_below(n, g, min(n,bins))
        else:
            step = pow(g, stride, n)
            value = step
            for i in range(1, low_bins):
                if value == 1:
                    period = i
                    while pow(g, period, n) != 1:
                        period *= 2
                    break
                value = value*step % n
            if period is None and upper_bins > 1:
                period = _order_below(n, g, min(n,self.grid))
                if period is None:
                    self.hits = _cross_lags(n, g, stride, self.low, self.grid)
        if period is not None:
            self.order_multiple = period*(q//bins)
            self.full = _Component(n,g,bins,{1:(1,0)},inverse_error,self.rng,
                                   known_order=period)
        elif self.hits:
            m,d = self.hits[0]
            self.order_multiple = abs(m*stride-d)*(q//bins)
            self.scale = 1024*self.low*inverse_error*self.grid
            self.phase_grid = _Grid(self.low*self.grid, self.scale, 1)
        if self.order_multiple is not None and pow(a,self.order_multiple,n) != 1:
            raise ArithmeticError("unverified order multiple")

    def _proxy_density(self, w, z):
        denominator = self.low*self.grid*self.scale
        score = denominator
        for m,d in self.hits:
            angle = 4*(m*w*self.grid-d*z*self.low)
            cosine,_ = _phase(self.phase_grid, angle, self.scale)
            score += 2*(self.low-abs(m))*(self.grid-d)*cosine
        return Fraction(min(2*self.low*denominator,max(0,score)),denominator)

    def sample(self):
        if self.full is not None:
            y = self.full.sample()
            return y%self.low, y*self.upper//self.bins
        w = self.rng.randrange(self.low)
        if not self.hits:
            return w, self.rng.randrange(self.upper)
        while True:
            z = self.rng.randrange(self.grid)
            accept = self._proxy_density(w,z)/(2*self.low)
            if self.rng.randrange(accept.denominator) < accept.numerator:
                return w, z*self.upper//self.grid


if __name__ == "__main__":
    from cmath import exp
    from math import cos, pi, sin, tau
    from random import Random

    def ordinary_law(size, order):
        common, extra = divmod(size, order)
        for y in range(size):
            angle = pi*((order*y) % size)/size
            def square(count):
                return (sin(count*angle)/sin(angle))**2 if angle else count*count
            yield ((order-extra)*square(common)+extra*square(common+1))/size**2

    def direct_conditioning(n, g, bins, low):
        stride = bins//low
        output = [0.]*bins
        for w in range(low):
            vector = {}
            for i in range(low):
                label = pow(g,i*stride,n)
                vector[label] = vector.get(label,0)+exp(-1j*tau*i*w/low)/low
            for t in range(stride):
                fibers = {}
                for j in range(stride):
                    phase = exp(-1j*tau*j*(t/stride+w/bins))/stride
                    for z,c in vector.items():
                        label = z*pow(g,j,n) % n
                        fibers[label] = fibers.get(label,0)+c*phase
                output[w+low*t] = sum(abs(c)**2 for c in fibers.values())
        return output

    rng = Random(2412)
    for n,g,bins,low in ((15,2,16,4),(7,2,16,4),(35,3,32,4),(11,2,16,2)):
        order = next(i for i in range(1,n) if pow(g,i,n)==1)
        raw = list(ordinary_law(bins,order))
        conditioned = direct_conditioning(n,g,bins,low)
        assert max(abs(x-y) for x,y in zip(raw,conditioned)) < 1e-11

    # Order 3*2^16: the low-label repeat gives 3, while a direct search
    # for the full order would exceed the proxy threshold by a wide margin.
    order = 3*2**16
    low,upper,stride = 4,2,2**16
    bins = low*stride
    obj = JointShorBlocks(order**2, order+1, bins,bins,low,upper,1,rng)
    assert obj.full.width == order and obj.order_multiple == order
    assert all(0<=w<low and 0<=u<upper for w,u in (obj.sample() for _ in range(20)))

    # Long order with measurable cross-block correlation; g=(r+1) mod
    # r² has order r, so g^stride=g here. Check every true joint mass.
    stride, low, upper = 32768,4,2
    order, bins = stride-1, stride*low
    obj = JointShorBlocks(order**2, order+1, bins,bins,low,upper,1,rng)
    assert obj.full is None and obj.hits == [(1,1),(2,2),(3,3)]
    assert obj.order_multiple == order
    target = [[0.]*upper for _ in range(low)]
    for y,p in enumerate(ordinary_law(bins,order)):
        target[y%low][y*upper//bins] += p
    proxy = [[0.]*upper for _ in range(low)]
    for w in range(low):
        for z in range(obj.grid):
            density = 1+2*sum((1-abs(m)/low)*(1-d/obj.grid)
                              *cos(tau*(m*w/low-d*z/obj.grid)) for m,d in obj.hits)
            proxy[w][z*upper//obj.grid] += density/(low*obj.grid)
            if z in (0,1,17,obj.grid//2):
                assert abs(obj._proxy_density(w,z)-density) < .002
    tv = sum(abs(x-y) for row,other in zip(target,proxy) for x,y in zip(row,other))/2
    independent_tv = sum(abs(x-1/(low*upper)) for row in target for x in row)/2
    assert tv < .002 and independent_tv > .12
    samples = [[0]*upper for _ in range(low)]
    for _ in range(1400):
        w,u = obj.sample()
        samples[w][u] += 1
    assert sum(abs(observed/1400-p) for row,other in zip(samples,target)
               for observed,p in zip(row,other))/2 < .075

    # A second long order has no return or cross-block collision below
    # the proxy threshold. The independent-fair certificate is active.
    order = 11*stride
    independent = JointShorBlocks(order**2,order+1,bins,bins,low,upper,1,rng)
    assert independent.full is None and not independent.hits
    assert independent.order_multiple is None

    # A standard Shor register and a constructed semiprime: both local
    # odd orders equal 2^20-1 and the two local even parts differ.
    n, a = 43980395905051, 5528179586803
    q = 1 << (n*n-1).bit_length()
    stride, low, upper = 2**20, 4, 2
    bins, order = stride*low, stride-1
    actual = JointShorBlocks(n,a,q,bins,low,upper,8,rng)
    assert actual.hits == [(1,1),(2,2),(3,3)]
    assert pow(a,actual.order_multiple,n) == 1
    from sparse_vote_projection import ladder_split
    factor = ladder_split(n,a,actual.order_multiple).equal_block
    assert 1 < factor < n and n%factor == 0

    # Sum each Fourier cosine along a bin progression using a geometric
    # series. This gives the exact-law comparison without a 2^91-bin FFT.
    from math import pi, sin
    def sum_cosines(modulus, phase, step, count):
        step = (step+modulus//2)%modulus-modulus//2
        if not step:
            return count*cos(tau*(phase%modulus)/modulus)
        sine_ratio = sin(pi*((count*step)%(2*modulus))/modulus)/sin(pi*step/modulus)
        center_phase = (2*phase+(count-1)*step)%(2*modulus)
        return sine_ratio*cos(pi*center_phase/modulus)

    target, proxy = [], []
    for w in range(low):
        for u in range(upper):
            count = stride//upper
            start = w+u*(bins//upper)
            terms = ((1-d/bins)*sum_cosines(bins,d*start,d*low,count)
                     for d in range(order,bins,order))
            target.append((count+2*sum(terms))/bins)
            count = actual.grid//upper
            total = low*actual.grid
            terms = ((1-abs(m)/low)*(1-d/actual.grid)*sum_cosines(
                total,m*w*actual.grid-d*u*count*low,-d*low,count)
                for m,d in actual.hits)
            proxy.append((count+2*sum(terms))/total)
    tv_standard = sum(abs(x-y) for x,y in zip(target,proxy))/2
    tv_fair = sum(abs(x-1/(low*upper)) for x in target)/2
    assert tv_standard+1/(128*8*actual.grid) < .000002 and tv_fair > .21
    print("Verified four exact conditional laws, low-period lifting, the fair certificate "
          f"and 1400 correlated draws. Full vs proxy TV {tv:.6f}, "
          f"full vs independent TV {independent_tv:.6f}. "
          f"91-bit register: proxy {tv_standard:.8f}, fair {tv_fair:.8f}, divisor {factor}.")
