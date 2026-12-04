"""Joint simulation and an order certificate for arbitrary disjoint Shor bit blocks.

MultiBlockShor(N,a,Q,blocks,H) takes (start,width) pairs, counting bits
from the LSB. It returns tuples in the given order. All blocks refer to
one ordinary Fourier sample. Its joint TV error is <=1/H on every input.
Adjacent requested blocks are merged internally. For t remaining blocks
with M_i=2^width_i, set B to the first dyadic >=1024*t²*H². The work is
O(sqrt(K)+sum_i sqrt(min(N,B*M_i))) modular operations up to polynomial
factors in t,log(NQH), with O(sqrt(K)) hash entries. K is given below;
sqrt(K) <= (2B)^(t/2)*sqrt(product M_i). Subsequent samples take
expected polynomial time in t,log(NQH), independent of K. This bound
can be large for many isolated bits. The importance-sampling algorithm in
scattered_fourier.py provides a different tradeoff.

Write L_i=2^start_i*M_i, c_i=Q/L_i. Conditional on the usual uniform
latent theta=j/r (r=ord_N(a)), Y mod L_i has Fejér law on L_i bins,
centered at c_i*theta. Indeed, summing the squared Q-grid Fourier sum
over a residue class retains only time differences divisible by Q/L_i,
and gives the squared L_i-term geometric sum at that transformed phase.
The block is the top log2(M_i) bits of this residue.

Keep a single exact bottom residue Y mod R, R=max L_i among blocks
with 2^start_i<=B; omit this coordinate if there are no such blocks.
It contains all these bottom blocks. For each remaining (upper) block
use D_i=B*M_i proxy bins, strictly fewer than L_i. If ord(a^c_i)<D_i,
baby-step/giant-step finds the exact local order. Its ratio into r is a
power of two dividing c_i, so testing successive doubles recovers r and
the whole ordinary Shor sample can be drawn directly.

Otherwise use a proxy which, conditional on theta, measures *independent*
Fejér coordinates at c_i*theta on grids D_i. Include the exact bottom
coordinate with D=R and c=Q/R. A coupling shares the true Y mod R with
the proxy and draws the other coordinates independently given theta.
For upper block i its transformed phase is uniform on r_i>=D_i points.
It is within s=1/(32tHM_i) of any of the M_i boundaries with probability
<=M_i*(2s+1/r_i). Away from those boundaries both outputs agree if their
circular errors are <=s. On either grid V>=D_i, that tail is <=2/(Vs)
by the geometric-series bound (fourier_blocks.py). Summing over blocks
costs <=t*(1/(16tH)+1/(B)+128tH/B)<0.19/H. With a uniform continuous
latent theta the same argument holds without the 1/r_i term. Its true
Q-grid output is uniform by Fourier orthogonality.

The proxy probabilities depend only on the bounded moments

    [r divides e],    e=sum_i c_i*h_i,    |h_i|<D_i,

because the squared Fejér kernels are trigonometric polynomials of those
degrees. This includes every zero integer e, even when its frequencies
cancel across blocks. Consecutive strides c and u*c can be merged into
one axis when u<=2D-1 for the smaller stride: shifted integer intervals
of length 2D-1 then meet or abut, so their sumset is an exact interval.
Set K=product_i(2*D_i-1) after merging, including the possible bottom
axis. Use a mixed-radix split to cover these exponents by sums
x+y with O(sqrt(K)) baby and giant entries. One digit can be padded at
the end to balance the lists. Hash a^x; within each bucket retain the
first x0 and accumulate gcd G of all differences x-x0. For every giant
y where a^(-y) hits a baby bucket, include x0+y in the same gcd.
Every gcd term is an actual return, including any introduced by padding.
For any returning e=x+y in the required box, both x-x0 and x0+y were
included; hence G divides e. Conversely r divides G. Thus the indicators
[r|e] and [G|e] agree on the entire box. G=0 means only e=0 returns.
Testing a^G=1 verifies any positive reported multiple; its bits are
O(log(tQ)) since D_i<=L_i and each padded dimension adds at most one
extra digit width.

For positive G use the synthetic period G: draw j uniformly mod G and
apply a single full-Q Fejér measurement. Its proxy equals the true proxy
exactly by the moment identity. Since r|G, G/gcd(G,c_i) is a multiple of
r_i, so the same coupling applies. Two approximation errors plus the
<1/(100H) fixed-point smearing error from parity_histogram.py give the
claimed TV. If G=0, use a uniform word; the continuous comparison proves
the same bound. Therefore initialization returns a verified order multiple
or certifies that independent fair bits simulate this joint readout.
"""

from math import gcd, isqrt, prod
from random import SystemRandom

from parity_histogram import _Component, _order_below


def _entries(axes, offset):
    """Enumerate offset + sum coeff_i*x_i for 0<=x_i<size_i."""
    counters = [0]*len(axes)
    value = offset
    while True:
        yield value
        for i,(size, coeff) in enumerate(axes):
            counters[i] += 1
            value += coeff
            if counters[i] < size:
                break
            value -= size*coeff
            counters[i] = 0
        else:
            return


def _packed_axes(axes):
    packed = []
    for bound,stride in sorted(axes,key=lambda pair: pair[1]):
        if packed:
            old,step = packed[-1]
            ratio,remainder = divmod(stride,step)
            if remainder==0 and ratio<=2*old-1:
                packed[-1] = old+ratio*(bound-1),step
                continue
        packed.append((bound,stride))
    return packed


def _split(axes):
    """Split centered integer intervals, padding at most one crossing digit."""
    sizes = [(2*d-1,c) for d,c in axes]
    target = 1+isqrt(prod(size for size,_ in sizes)-1)
    left, right = [], []
    count = 1
    for size,c in sizes:
        if count >= target:
            right.append((size,c))
        elif count*size <= target:
            left.append((size,c))
            count *= size
        else:
            width = (target+count-1)//count
            left.append((width,c))
            right.append(((size+width-1)//width,width*c))
            count *= width
    offset = -sum((d-1)*c for d,c in axes)
    return left,right,offset


def bounded_return_gcd(n, a, axes):
    """Find G agreeing with ord(a) on all bounded return indicators of these axes."""
    left,right,offset = _split(_packed_axes(axes))
    first = {}
    multiple = 0
    for x in _entries(left,offset):
        key = pow(a,x,n)
        if key in first:
            multiple = gcd(multiple,x-first[key])
        else:
            first[key] = x
    for y in _entries(right,0):
        key = pow(a,-y,n)
        if key in first:
            multiple = gcd(multiple,first[key]+y)
    return multiple


def _merged_blocks(blocks):
    merged = []
    for start,width in sorted(blocks):
        if merged:
            old, length = merged[-1]
            if start < old+length:
                raise ValueError("requested blocks must be disjoint")
            if start == old+length:
                merged[-1] = old,length+width
                continue
        merged.append((start,width))
    return merged


class MultiBlockShor:
    """Sample multiple separated bit blocks; order_multiple is None for the fair certificate."""

    def __init__(self, n, a, q, blocks, inverse_error=8, rng=None):
        self.blocks = tuple(blocks)
        if (not all(isinstance(v,int) for v in (n,a,q,inverse_error)) or n<2
                or gcd(a,n)!=1 or q<1 or q&(q-1) or inverse_error<1):
            raise ValueError("expected a unit, dyadic Q and positive integer inverse error")
        for start,width in self.blocks:
            if (not isinstance(start,int) or not isinstance(width,int)
                    or start<0 or width<1 or start+width>q.bit_length()-1):
                raise ValueError("a block lies outside the register")
        merged = _merged_blocks(self.blocks)
        self.rng = rng if rng is not None else SystemRandom()
        self.q = q
        self.kernel = None
        self.order_multiple = None
        if not merged:
            return
        bound = 1 << (1024*len(merged)**2*inverse_error**2-1).bit_length()
        axes = []
        bottom = 1
        for start,width in merged:
            outcomes = 1 << width
            grid = outcomes << start
            if 1 << start <= bound:
                bottom = grid
                continue
            local_grid = bound*outcomes
            exponent = q//grid
            local = _order_below(n,pow(a,exponent,n),min(n,local_grid))
            if local is not None:
                period = local
                while pow(a,period,n) != 1:
                    period *= 2
                self.order_multiple = period
                break
            axes.append((local_grid,exponent))
        if self.order_multiple is None:
            if bottom>1:
                axes.append((bottom,q//bottom))
            self.order_multiple = bounded_return_gcd(n,a,axes) or None
        if self.order_multiple is not None:
            period = self.order_multiple
            if pow(a,period,n) != 1:
                raise ArithmeticError("unverified order multiple")
            if period < q:
                # (1+period) mod period² has exactly this order, so the
                # known-order, single-label component gives the synthetic law.
                self.kernel = _Component(period**2,period+1,q,{1:(1,0)},
                                         inverse_error,self.rng,known_order=period)

    def sample(self):
        y = self.rng.randrange(self.q) if self.kernel is None else self.kernel.sample()
        return tuple((y >> start) % (1 << width) for start,width in self.blocks)


if __name__ == "__main__":
    from collections import Counter
    from itertools import product
    from math import pi, sin
    from random import Random

    def full_marginal(order, q, blocks):
        whole,extra = divmod(q,order)
        out = Counter()
        for y in range(q):
            angle = pi*((y*order)%q)/q
            if angle:
                mass = ((order-extra)*sin(whole*angle)**2
                        +extra*sin((whole+1)*angle)**2)/(q*sin(angle))**2
            else:
                mass = ((order-extra)*whole**2+extra*(whole+1)**2)/q**2
            out[tuple((y>>s) % (1<<w) for s,w in blocks)] += mass
        return out

    axes_cases = (((2,1),(2,8)), ((3,1),(2,2),(3,16)), ((4,8),(3,8),(2,2)),
                  ((1,1),), ((2,64),(4,2),(2,128),(3,1)))
    checks = 0
    for axes in axes_cases:
        offsets = list(product(*(range(1-d,d) for d,c in axes)))
        exponents = {sum(h*c for h,(d,c) in zip(v,axes)) for v in offsets}
        packed = _packed_axes(axes)
        assert exponents == {sum(h*c for h,(d,c) in zip(v,packed))
                             for v in product(*(range(1-d,d) for d,c in packed))}
        for n in range(2,45):
            for a in range(1,n):
                if gcd(a,n)!=1:
                    continue
                g = bounded_return_gcd(n,a,axes)
                assert not g or pow(a,g,n)==1
                for e in exponents:
                    assert (e%g==0 if g else e==0) == (pow(a,e,n)==1)
                    checks += 1

    # Proper synthetic period differs from the true period by a factor of
    # three. Check both complete projected laws; the joint law is correlated.
    rng = Random(191)
    order, q = 43691, 1<<19
    blocks = ((17,2),(0,2))
    state = MultiBlockShor(order**2,order+1,q,blocks,1,rng)
    assert state.order_multiple==3*order
    actual = full_marginal(order,q,blocks)
    model = full_marginal(state.order_multiple,q,blocks)
    tv = sum(abs(p-model[k]) for k,p in actual.items())/2
    fair_tv = sum(abs(p-1/16) for p in actual.values())/2
    assert tv<.002 and fair_tv>.1

    # Three separated, nonmonotonically requested blocks, with two upper
    # marginals and one shared exact bottom residue.
    q, order, blocks = 1<<18, 131071, ((17,1),(0,1),(15,1))
    state = MultiBlockShor(order**2,order+1,q,blocks,1,rng)
    assert state.order_multiple==order
    actual = full_marginal(order,q,blocks)
    assert sum(abs(p-1/8) for p in actual.values())/2>.1
    observed = Counter(state.sample() for _ in range(1700))
    assert sum(abs(observed[k]/1700-p) for k,p in actual.items())/2<.075

    # No bounded return, plus an upper short-order lift into the original
    # register; adjacent requested blocks also preserve output order.
    large = 17*q+1
    fair = MultiBlockShor(large**2,large+1,q,blocks,1,rng)
    assert fair.order_multiple is None
    small = MultiBlockShor(7,2,1<<28,((21,2),(1,1),(0,1)),1,rng)
    assert small.order_multiple==3 and 0<=small.sample()[0]<4
    print(f"Checked {checks} bounded return indicators, three separated blocks, "
          f"1700 samples and a proper synthetic multiple. Two-block TV {tv:.7f}, "
          f"versus fair {fair_tv:.7f}.")
