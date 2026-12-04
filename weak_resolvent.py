"""Order recovery from an average-case predictor of the odd-cycle trace sign.

For the odd-order unit g let d=ord(g) and b(x)=(-1)^(x mod d). The
predictor returns a value in [-1,1] with mean f(x). On the public dyadic
grid selected below assume |E_(0<=x<Q) f(x)b(x)| >= gamma. Positive and
negative correlation both suffice; pointwise errors may be arbitrary.
Calls use independent randomness at newly queried points. All costs are
polynomial in log N, 1/gamma and the failure-bit count. The predictor is
an input, rather than a constructed evaluator of the trace.

Imagine sampling one independent bounded table entry for every x; the
cached queries of heavy_frequencies expose exactly this experiment lazily.
Hoeffding gives correlation loss <=gamma/2 except with probability
<=2 exp(-Q*gamma²/8). Use eta=gamma/2. For d>B=ceil(64/eta²), the d-grid
Fourier coefficients c_h of b, with h=(d-v)/2 and odd -d<v<=d, satisfy
|c_h|=1/[d |sin(pi*v/(2d))|]<=1/|v| by the geometric series. Omitting
|v|>B costs squared norm <=2/B on a period, <=4/B over x<Q because no
residue occurs more than ceil(Q/d) times. The remaining coefficient L1
is <=2(1+log B). Some h therefore has temporal correlation at frequency
h/d of at least alpha=eta/[4*(1+bit_length(B))].

On the Q-grid the exponential e(x*h/d) has Dirichlet coefficients. At
circular bin distance j>=1 from the nearest bin they are bounded by
1/[2(j-1/2)]. Outside a K-bin radius their squared sum is <=1/(2K-1).
With K=ceil(8/alpha²), Cauchy-Schwarz loses <alpha/2, and the retained
L1 is <=3+2*bit_length(K). A nearby ordinary Fourier bin is thus heavy
at the threshold below. Q>4(K+1)N² puts its normalized frequency within
1/(2d²) of h/d. Here h/d stays away from the grid seam even for negative
v (d>B and both h and d-h are at least 1). Continued fractions include
the denominator d/gcd(v,d), and multiplying by an integer <=B includes d.
Take the LEAST verified candidate across the lists. If the heavy search
fails, an answer can be absent or a verified multiple; with probability
>=1-2^-failure_bits it is the exact order after restoring powers of two.

Fast path for gamma>=7/8. Hoeffding gives raw table correlation >=3/4 in
absolute value except with probability <=2 exp(-Q/128). Its mean L1 error
from one of b or -b is <=1/4. For h=(d-1)/2 and d>=3, |c_h|>=2/pi.
At the nearest Q-bin the Dirichlet diagonal has magnitude >=2/pi. The
other d-grid terms cost <2d/Q: their coefficient L2 is <=1 and each
Dirichlet entry is <=d/(Q*j) at nonzero d-grid circular distance j.
Since Q>=32N the observed bin has magnitude >=4/pi²-1/16-1/4>1/16.
Here gcd(h,d)=1; the nearby bin already gives d without extra multipliers.

Primitive trace variant. For the primitive-only mean T_prim(e), Möbius
inversion of the full trace gives

    2 phi(d) T_prim(e) = sum_(h|d) mu(d/h)*h*(-1)^(e mod h).

The sum of absolute proper-divisor coefficients is
d*(product_(p|d)(1+1/p)-1). Set C=4*bit_length(N), and take M to be
the product of p^bit_length(N) for primes p<=C. The order of a^M has
only primes >C. Its product (1+1/p) is <=exp(1/4), so the primitive
mean has the full trace's sign, with magnitude >=(2-exp(1/4))/2>1/3.
An evaluator having absolute error <=1/3 on these rough orders suffices
for exact order recovery; strip the known small primes from d*M afterward.
The empty-product case d=1 is included. This is a reduction to the actual
primitive trace, not to a weighted projection from a sparse Gram matrix.
"""

from fractions import Fraction
from math import ceil, gcd, prod

from interval_fourier_search import heavy_frequencies
from odd_cycle_resolvent import order_from_trace
from robust_fourier import convergent_denominators
from sparse_phase_zero import _primes


def predictor_parameters(n, gamma, failure_bits):
    """Return (grid, max missing factor, heavy-Fourier threshold)."""
    gamma = Fraction(gamma)
    if n < 2 or not 0 < gamma <= 1 or failure_bits < 1:
        raise ValueError("expected N>=2, 0<correlation<=1 and positive failure bits")
    if gamma >= Fraction(7,8):
        limit = max(2*n*n+1, 32*n, 256*(failure_bits+3))
        return 1 << (limit-1).bit_length(), 1, Fraction(1,16)
    eta = gamma/2
    bound = ceil(64/eta**2)
    alpha = eta/(4*(1+bound.bit_length()))
    radius = ceil(8/alpha**2)
    threshold = alpha/(2*(3+2*radius.bit_length()))
    limit = max(4*(radius+1)*n*n+1, ceil(32*(failure_bits+3)/gamma**2))
    return 1 << (limit-1).bit_length(), bound, threshold


def _decode(n, g, grid, bins, bound):
    best = None
    for k in bins:
        for small in convergent_denominators(k,grid,n):
            for factor in range(1,min(bound,n//small)+1):
                candidate = factor*small
                if best is not None and candidate>=best:
                    break
                if pow(g,candidate,n)==1:
                    best=candidate
                    break
    return best


def order_from_weak_sign(n, a, predict, correlation, failure_bits=8, rng=None):
    """predict(n,odd_order_base,Q,x) supplies a bounded output at chosen x."""
    if not isinstance(n,int) or not isinstance(a,int) or n<2 or gcd(a,n)!=1:
        raise ValueError("expected a unit and integer N>=2")
    grid,bound,threshold = predictor_parameters(n,correlation,failure_bits)
    g = pow(a,1<<n.bit_length(),n)
    residue = 1
    for candidate in range(1,min(n,bound)+1):
        residue = residue*g%n
        if residue==1:
            odd = candidate
            break
    else:
        bins = heavy_frequencies(grid,lambda x: predict(n,g,grid,x),1,threshold,
                                 failure_bits+1,rng=rng)
        if bins is None:
            return None
        odd = _decode(n,g,grid,bins,bound)
        if odd is None:
            return None
    for _ in range(n.bit_length()+1):
        if pow(a,odd,n)==1:
            return odd
        odd *= 2
    raise ArithmeticError("verified odd-part multiple failed to lift")


def order_from_rough_primitive(n, a, primitive_trace):
    """primitive_trace(n,g,e) estimates the real primitive mean to absolute error <=1/3."""
    if not isinstance(n,int) or not isinstance(a,int) or n<2 or gcd(a,n)!=1:
        raise ValueError("expected a unit and integer N>=2")
    bits = n.bit_length()
    primes = _primes(4*bits)
    smooth = prod(p**bits for p in primes)
    d = order_from_trace(n,pow(a,smooth,n),primitive_trace)
    multiple = d*smooth
    for p in primes:
        while multiple%p==0 and pow(a,multiple//p,n)==1:
            multiple //= p
    if pow(a,multiple,n)!=1:
        raise ArithmeticError("primitive-trace estimate failed verification")
    return multiple


if __name__=="__main__":
    from cmath import exp
    from functools import lru_cache
    from math import tau
    from random import Random

    @lru_cache(None)
    def order(n,a):
        return next(k for k in range(1,n) if pow(a,k,n)==1)

    rng = Random(61197)
    calls = 0
    def noisy_negative(n,g,q,x):
        global calls
        calls += 1
        target = (-1)**(x%order(n,g))
        return target if rng.randrange(32)==0 else -target

    # Actual certified Fourier list search, one noisy response per point,
    # negative correlation, and restoration of a nontrivial power of two.
    assert order_from_weak_sign(29,2,noisy_negative,Fraction(7,8),3,rng)==28
    assert calls>0

    # Nonprimitive low harmonics can hide a factor in their phase
    # denominator. Test the CF correction at the full weak-predictor grid.
    for d,v in ((105,5),(945,21),(1155,-33)):
        n,g = d*d,1+d
        q,b,t = predictor_parameters(n,Fraction(1,4),3)
        h = (d-v)//2
        k = (2*q*h+d)//(2*d)
        assert _decode(n,g,q,[k],abs(v))==d
    # Independent finite-cycle coefficient checks for the truncation bound,
    # as well as the special real-observable variance in the companion proof.
    for d in range(3,80,2):
        for h in range(d):
            v = d-2*h
            coefficient = sum((-1)**x*exp(-1j*tau*h*x/d) for x in range(d))/d
            assert abs(coefficient)<=1/abs(v)+1e-12

    rough_orders = set()
    def primitive_trace(n,g,e):
        d = order(n,g)
        rough_orders.add(d)
        roots = [exp(1j*tau*k/d) for k in range(d) if gcd(k,d)==1]
        mean = sum((z**(-e)/(1+z)).real for z in roots)/len(roots)
        return mean + (-1)**e/3
    checked = 0
    for n in (*range(2,48),167,179):
        for a in range(1,min(n,19)):
            if gcd(n,a)==1:
                assert order_from_rough_primitive(n,a,primitive_trace)==order(n,a)
                checked += 1
    assert 83 in rough_orders and 89 in rough_orders
    print(f"Recovered order 28 from {calls} independently noisy negative predictions; "
          f"checked three nonprimitive CF decodings and {checked} rough-trace orders.")
