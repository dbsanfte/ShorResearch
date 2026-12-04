"""Exact sparse Laurent zero tests at a hidden-order complex phase.

Given a unit A modulo N and a rational Laurent polynomial F with s terms,
phase_zero decides F(ξ)=0, where ξ is ANY primitive root of order ord(A).
No order or factorization is required. Equal exponents are combined before
counting s. Mann's theorem says that in a minimal vanishing rational sum
of s roots of unity the ratios of terms' roots have orders dividing P_s,
the product of primes <=s. See https://doi.org/10.1112/S0025579300005210 .
A zero sum decomposes into disjoint minimal zero sums. Hence F vanishes
iff every bucket grouping its indices e by A^(e*P_s) vanishes.

Within one bucket o=ord(A^(e-f)) divides squarefree P_s. Test each known
prime factor of P_s by modular powering to find o. Over uniform primitive
conjugates of ξ, the mean of ξ^(e-f) is μ(o)/φ(o), the normalized Ramanujan
sum (reduction of units modulo ord(A) onto units modulo o is surjective).
The Galois average of the absolute square of each bucket is thus an exact
nonnegative rational: sum c_e*c_f*μ(o)/φ(o). It vanishes iff that bucket
vanishes. This uses O(s²) pairs with poly(s,log N,exponent and coefficient
bit lengths) work each. Rational denominators divide φ(P_s) times the
square of a common coefficient denominator. Known-order sparse cyclotomic
identity testing is also established: https://math.colorado.edu/~grant/abstracts/chang.html .

Any shared bucket for DISTINCT exponents gives the verifiable positive
multiple |e-f|*o of ord(A). We take the gcd of such multiples. On an
adaptive path with no such collision, every normalized nonzero polynomial
has the generic answer false. An informative first zero therefore gives
an explicit multiple of the order. Products of listed filters vanish iff
one factor does, so their zero test never expands the product.

For Shor's uniform eigenphase j/r, r=ord(a), draw J uniformly in
{1,...,L} for a dyadic L>=N*inverse_error and set A=a^J. The order of
exp(2πi J/r) equals ord(A). If L mod r = t, J mod r differs from uniform
by TV=t(r-t)/(rL)<=r/(4L). One draw answers arbitrarily many adaptive
Boolean zero tests on that same latent phase with the SAME transcript TV
bound, provided query choices use the past answers and independent coins.
The integer J and order certificates are additional classical information.
Any returned multiple for A, multiplied by J, is verified against a;
factoring from it still requires a suitable base and a successful split.

With independent cutoff B, discarding cross-bucket pairs approximates the
actual whole-orbit mean |F|² to absolute error <=||F||_1²/B. Indeed if
o does not divide P_B then μ(o)=0 or o has a prime >B and φ(o)>=B.
For a product of filters, sample signed monomial pairs from each listed
factor proportional to |c|, sum their exponent differences and multiply
the signs. The truncated Ramanujan value gives a bounded estimator of
the orbit-averaged squared magnitude divided by the product of ||F_i||_1²,
with bias <=1/B. This also avoids expansion. It estimates joint mass;
it provides no relative-error guarantee for rare events or evaluation
at a specified individual conjugate.
"""

from bisect import bisect_right
from collections import defaultdict
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate
from math import gcd, isqrt, lcm, prod
from random import SystemRandom


def _unit(n, a):
    if not isinstance(n,int) or n < 2 or not isinstance(a,int) or gcd(n,a) != 1:
        raise ValueError("expected modulus >=2 and a unit")


def _terms(data):
    items = data.items() if isinstance(data, Mapping) else data
    combined = defaultdict(Fraction)
    for e, c in items:
        if not isinstance(e,int) or not isinstance(c,(int,Fraction)):
            raise TypeError("expected integer exponents and rational coefficients")
        combined[e] += c
    return [(e,c) for e,c in sorted(combined.items()) if c]


def _primes(bound):
    sieve = bytearray([1])*(bound+1)
    for i in range(2,isqrt(bound)+1):
        if sieve[i]:
            sieve[i*i::i] = bytes((bound-i*i)//i+1)
    return [i for i in range(2,bound+1) if sieve[i]]


class _Ramanujan:
    def __init__(self, n, cutoff):
        self.n = n
        self.primes = _primes(cutoff)
        self.primorial = prod(self.primes)

    def small(self, value):
        """The supplied unit has order dividing self.primorial."""
        order, phi, mu = 1, 1, 1
        for p in self.primes:
            if pow(value, self.primorial//p, self.n) != 1:
                order *= p
                phi *= p-1
                mu = -mu
        return order, Fraction(mu,phi)

    def truncated(self, value):
        if pow(value, self.primorial, self.n) != 1:
            return Fraction(0)
        return self.small(value)[1]


def _bucket_energy(n, a, terms, cutoff):
    kernel = _Ramanujan(n, cutoff)
    buckets = defaultdict(list)
    for e,c in terms:
        key = pow(a, e*kernel.primorial, n)
        buckets[key].append((e,c))
    energy = sum((c*c for _,c in terms), Fraction(0))
    multiple = 0
    small = lru_cache(maxsize=None)(kernel.small)
    for bucket in buckets.values():
        for i,(e,c) in enumerate(bucket):
            for j in range(i):
                f,d = bucket[j]
                diff = e-f
                order, mean = small(pow(a, diff, n))
                energy += 2*c*d*mean
                multiple = gcd(multiple, diff*order)
    if multiple and pow(a,multiple,n) != 1:
        raise ArithmeticError("unverified order multiple")
    return energy, multiple or None


@dataclass(frozen=True)
class ZeroTest:
    vanishes: bool
    order_multiple: int | None


def phase_zero(n, a, polynomial):
    """Test a mapping or sequence of (exponent, coefficient) pairs."""
    _unit(n,a)
    terms = _terms(polynomial)
    energy, multiple = _bucket_energy(n, a, terms, len(terms))
    return ZeroTest(energy == 0, multiple)


def orbit_energy(n, a, polynomial, cutoff):
    """Approximate E_primitive |F|² with absolute error <=||F||_1²/cutoff."""
    _unit(n,a)
    if not isinstance(cutoff,int) or cutoff < 1:
        raise ValueError("expected positive integer cutoff")
    return _bucket_energy(n, a, _terms(polynomial), cutoff)[0]


class SampledPhase:
    def __init__(self, n, a, index):
        _unit(n,a)
        if not isinstance(index,int) or index < 1:
            raise ValueError("expected positive phase index")
        self.n, self.base, self.index = n, a, index
        self.unit = pow(a,index,n)

    @classmethod
    def draw(cls, n, a, inverse_error=16, rng=None):
        _unit(n,a)
        if not isinstance(inverse_error,int) or inverse_error < 1:
            raise ValueError("expected positive inverse error")
        length = 1 << (n*inverse_error-1).bit_length()
        rng = SystemRandom() if rng is None else rng
        return cls(n, a, 1+rng.randrange(length))

    def test(self, polynomial):
        answer = phase_zero(self.n, self.unit, polynomial)
        if answer.order_multiple is None:
            return answer
        multiple = self.index*answer.order_multiple
        if pow(self.base, multiple, self.n) != 1:
            raise ArithmeticError("unverified base-order multiple")
        return ZeroTest(answer.vanishes,multiple)

    def product_zero(self, factors):
        """Test a listed product, including the empty product 1."""
        multiple = 0
        for factor in factors:
            answer = self.test(factor)
            if answer.order_multiple:
                multiple = gcd(multiple,answer.order_multiple)
            if answer.vanishes:
                return ZeroTest(True,multiple or None)
        return ZeroTest(False,multiple or None)


def factored_orbit_energy(n, a, factors, inverse_error=8, failure_bits=8, rng=None):
    """Estimate normalized orbit energy within 1/H except with probability 2^-f.

    For an identically zero factor the normalized filter is defined to be zero.
    """
    _unit(n,a)
    if not all(isinstance(v,int) and v >= 1 for v in (inverse_error,failure_bits)):
        raise ValueError("expected positive precision and failure exponent")
    samplers = []
    for factor in factors:
        terms = _terms(factor)
        if not terms:
            return Fraction(0)
        common = lcm(*(c.denominator for _,c in terms))
        cumulative = list(accumulate(abs(c.numerator)*(common//c.denominator) for _,c in terms))
        samplers.append(([(e,1 if c>0 else -1) for e,c in terms], cumulative))
    if not samplers:
        return Fraction(1)
    rng = SystemRandom() if rng is None else rng
    h = inverse_error
    kernel = _Ramanujan(n, 2*h)
    mean = lru_cache(maxsize=None)(kernel.truncated)
    trials = 8*h*h*(failure_bits+1)
    total = Fraction(0)
    for _ in range(trials):
        difference, sign = 0, 1
        for entries, cdf in samplers:
            e, left = entries[bisect_right(cdf,rng.randrange(cdf[-1]))]
            f, right = entries[bisect_right(cdf,rng.randrange(cdf[-1]))]
            difference += e-f
            sign *= left*right
        total += sign*mean(pow(a,abs(difference),n))
    return min(Fraction(1), max(Fraction(0), total/trials))


def _check():
    """Compare against independent exact dense cyclotomic polynomial division."""
    from collections import Counter
    from random import Random

    def divide(dividend, divisor):
        remainder = list(dividend)
        quotient = [0]*max(0, len(dividend)-len(divisor)+1)
        for i in reversed(range(len(quotient))):
            quotient[i] = remainder[i+len(divisor)-1]
            for j,c in enumerate(divisor):
                remainder[i+j] -= quotient[i]*c
        return quotient, remainder[:len(divisor)-1]

    @lru_cache(maxsize=None)
    def cyclotomic(r):
        poly = [-1] + [0]*(r-1) + [1]
        for d in range(1,r):
            if r%d == 0:
                poly, remainder = divide(poly, cyclotomic(d))
                assert not any(remainder)
        return tuple(poly)

    def direct_zero(r, terms):
        dense = [Fraction(0)]*r
        for e,c in terms:
            dense[e%r] += c
        return not any(divide(dense, cyclotomic(r))[1])

    def direct_energy(r, terms):
        # Trace of multiplication by X^d in the power basis of Q[X]/Phi_r.
        # Its eigenvalues run over every primitive conjugate raised to d.
        phi = cyclotomic(r)
        degree = len(phi)-1
        @lru_cache(maxsize=None)
        def trace(d):
            return Fraction(sum(divide([0]*(i+d)+[1],phi)[1][i]
                                if i+d >= degree else int(d==0)
                                for i in range(degree)), degree)
        return sum(c*v*trace((e-f)%r) for e,c in terms for f,v in terms)

    rng = Random(7135701)
    checks = 0
    for n in range(2,32):
        for a in range(1,n):
            if gcd(n,a) != 1:
                continue
            r = next(k for k in range(1,n) if pow(a,k,n)==1)
            for trial in range(7):
                terms = [(rng.randint(-40,50), Fraction(rng.randint(-4,4),rng.randint(1,4)))
                         for _ in range(rng.randrange(8))]
                if trial%3 == 0:
                    # Exact shift-difference guarantees a zero at order r.
                    terms += [(e+r,-c) for e,c in terms]
                answer = phase_zero(n,a,terms)
                assert answer.vanishes == direct_zero(r,terms)
                if answer.order_multiple:
                    assert answer.order_multiple%r == 0
                if answer.vanishes and _terms(terms):
                    assert answer.order_multiple
                checks += 1

    a = next(i for i in range(2,67) if pow(i,33,67)==1
             and pow(i,11,67)!=1 and pow(i,3,67)!=1)
    separated = [(shift+i, Fraction(shift+2,3)) for shift in (0,1) for i in (0,11,22)]
    assert phase_zero(67,a,separated) == ZeroTest(True,33)
    assert not phase_zero(67,a,separated+[(1,1)]).vanishes
    assert phase_zero(67,a,[(e-10**80,c) for e,c in separated]) == ZeroTest(True,33)
    assert phase_zero(15,2,[(0,4),(0,-4)]) == ZeroTest(True,None)
    sampled = SampledPhase(15,2,3)
    assert sampled.test({0:1,2:1}) == ZeroTest(True,12)
    assert gcd(pow(2,6,15)-1,15)==3
    assert sampled.product_zero([{0:1},{0:1,2:1}]) == ZeroTest(True,12)
    assert sampled.product_zero([]) == ZeroTest(False,None)

    def adaptive_transcript(j):
        phase = SampledPhase(7,3,j)
        first = phase.test({0:-1,3:1}).vanishes
        second = phase.test({0:-1,1 if first else 2:1}).vanishes
        return first,second
    def law(length):
        return {key: Fraction(v,length) for key,v in
                Counter(adaptive_transcript(j) for j in range(1,length+1)).items()}
    ideal, draw = law(6),law(16)
    tv = sum(abs(ideal[k]-draw.get(k,0)) for k in ideal)/2
    assert tv == Fraction(1,16) and tv <= Fraction(6,4*16)
    assert 1 <= SampledPhase.draw(7,3,2,rng).index <= 16

    terms = [(-2,Fraction(2,3)),(0,-1),(1,Fraction(-1,2)),(6,2)]
    exact = direct_energy(33,terms)
    for cutoff in (1,2,3,6,8,11,32,33,45):
        estimate = orbit_energy(67,a,terms,cutoff)
        assert abs(estimate-exact) <= sum(abs(c) for _,c in terms)**2/cutoff
        if cutoff >= 11:
            assert estimate == exact
    factors = [terms, [(0,1),(3,-2)], [(0,1),(1,1)]]
    expanded = [(0,Fraction(1))]
    norm = Fraction(1)
    for filt in factors:
        expanded = _terms((e+f,c*v) for e,c in expanded for f,v in filt)
        norm *= sum(abs(v) for _,v in filt)
    exact = direct_energy(33,expanded)/norm**2
    estimate = factored_orbit_energy(67,a,factors,8,10,rng)
    assert abs(estimate-exact) <= Fraction(1,8)
    assert factored_orbit_energy(7,3,[]) == 1
    assert factored_orbit_energy(7,3,[[]]) == 0
    assert factored_orbit_energy(7,1,[{0:1,2**i:1} for i in range(32)],1,2,rng) == 1
    print(f"{checks} exact cyclotomic comparisons passed; order-33 buckets and "
          f"order-4 split verified; adaptive transcript TV={tv}; signed product "
          f"estimate {float(estimate):.5f}, exact normalized energy {float(exact):.5f}")


if __name__ == "__main__":
    _check()
