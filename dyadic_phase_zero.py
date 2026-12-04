"""Sparse exact zero tests on one consistently oriented hidden eigenphase.

A term (e,u,c) stands for c*ξ^e*exp(2πiu/2^k), with rational c. Given a
unit A, ξ is sampled uniformly among primitive complex roots of ord(A).
Once initialized, the oracle keeps this same latent ξ across adaptive calls,
including calls with varying k. DyadicPhase.draw samples the Shor phase law
with TV <=1/(4H), as proved for SampledPhase.draw in sparse_phase_zero.py.

For s listed terms put H=2^k*P_s, P_s the squarefree primorial. In every
minimal zero relation, Mann's theorem bounds orders of ratios of the complete
terms' roots by P_s. Raising those ratios to H removes the public dyadic
weights. Thus vanishing is equivalent to vanishing separately in the buckets
indexed by A^(He). Until a bucket contains two distinct e's, the unknown
phases factor out and all decisions are independent of the embedding.

The first such collision supplies M=H*|e-f|, a verified positive multiple
of r=ord(A). Fix M permanently. For each prime l dividing the current H,
strip its full power from M to get M'. The order of A^M' is exactly l^t
for t=v_l(r), determined by repeated lth powering. In the primary
decomposition A=prod A_l, sample an embedding A_l -> exp(2πi u_l/l^t),
using an independent uniform unit u_l mod l^t once per l. These choices
give a uniform primitive embedding of A by the Chinese remainder theorem.
For every difference d in a bucket, ord(A^d)|H, so all components of A^d
outside these primes are 1. Its exact rational angle is sum_l d*u_l/l^t.
This calculation uses the known exponent d directly. Within each bucket
all relative angles, including the public weights, have denominators
dividing H. The exact zero test uses their rational normalized Ramanujan
averages as in sparse_phase_zero.py. The averaging here conjugates the
already selected root values and public weights together, preserving zeros.

Time per call is polynomial in k, s, log N, bit lengths of current terms,
and log M after the first collision. No full order is used. Polynomially
many adaptive tests of polynomial size therefore cost polynomial time. Any
returned certificate is verified against the original base. The initial
generic path remains independent of the unknown orientation until it finds
a verified order multiple. Source for Mann's theorem:
https://doi.org/10.1112/S0025579300005210 .
"""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import prod
from random import SystemRandom

from sparse_phase_zero import SampledPhase, ZeroTest, _primes


def _ramanujan(order, primes):
    mu, phi = 1, 1
    for prime in primes:
        if order % prime == 0:
            if order % (prime*prime) == 0:
                return Fraction(0)
            mu = -mu
            phi *= prime-1
    return Fraction(mu, phi)


class DyadicPhase:
    def __init__(self, sampled_phase, rng=None):
        self.phase = sampled_phase
        self.rng = SystemRandom() if rng is None else rng
        self._multiple = None
        self._components = {}

    @classmethod
    def draw(cls, n, a, inverse_error=16, rng=None):
        return cls(SampledPhase.draw(n, a, inverse_error, rng), rng)

    def _component_angle(self, prime):
        if prime in self._components:
            return self._components[prime]
        remaining = self._multiple
        while remaining % prime == 0:
            remaining //= prime
        power = pow(self.phase.unit, remaining, self.phase.n)
        size = 1
        while power != 1:
            power = pow(power, prime, self.phase.n)
            size *= prime
        angle = Fraction(0)
        if size > 1:
            # Enumerate the units by a uniform block and nonzero residue.
            block, residue = divmod(self.rng.randrange(size - size//prime), prime-1)
            angle = Fraction(block*prime+residue+1, size)
        self._components[prime] = angle
        return angle

    def test(self, dyadic_bits, terms):
        if not isinstance(dyadic_bits,int) or dyadic_bits < 0:
            raise ValueError("dyadic_bits must be nonnegative")
        denominator = 1 << dyadic_bits
        coefficients = defaultdict(Fraction)
        for e,u,c in terms:
            if not isinstance(e,int) or not isinstance(u,int) or not isinstance(c,(int,Fraction)):
                raise TypeError("expected two integer exponents and a rational coefficient")
            coefficients[e,u%denominator] += c
        terms = [(e,u,c) for (e,u),c in coefficients.items() if c]
        primes = _primes(len(terms))
        cutoff = denominator*prod(primes)
        if dyadic_bits and not primes:
            primes = [2]
        buckets = defaultdict(list)
        for e,u,c in terms:
            key = pow(self.phase.unit,e*cutoff,self.phase.n)
            buckets[key].append((e,u,c))

        if self._multiple is None:
            for bucket in buckets.values():
                difference = next((e-bucket[0][0] for e,_,_ in bucket if e != bucket[0][0]), 0)
                if difference:
                    self._multiple = cutoff*abs(difference)
                    if pow(self.phase.unit,self._multiple,self.phase.n) != 1:
                        raise ArithmeticError("unverified collision")
                    break
        angle = Fraction(0)
        if self._multiple is not None:
            angle = sum((self._component_angle(p) for p in primes), Fraction(0))
        trace = lru_cache(maxsize=None)(lambda order: _ramanujan(order,primes))
        vanishes = True
        for bucket in buckets.values():
            anchor = bucket[0][0]
            entries = [((e-anchor)*angle + Fraction(u,denominator), c) for e,u,c in bucket]
            energy = sum(c*c for _,c in entries)
            for i,(x,c) in enumerate(entries):
                for j in range(i):
                    y,d = entries[j]
                    energy += 2*c*d*trace((x-y).denominator)
            if energy:
                vanishes = False
                break
        certificate = None
        if self._multiple is not None:
            certificate = self._multiple*self.phase.index
            if pow(self.phase.base,certificate,self.phase.n) != 1:
                raise ArithmeticError("unverified base-order multiple")
        return ZeroTest(vanishes,certificate)


def _check():
    from math import lcm
    from random import Random

    class FixedUnit:
        def __init__(self, digit):
            self.digit = digit

        def randrange(self, bound):
            assert self.digit < bound
            return self.digit

    for digit in range(4):
        phase = DyadicPhase(SampledPhase(17,2,1), FixedUnit(digit))
        # The public coefficients cancel before a hidden exponent collision.
        assert phase.test(512,[(123,4,1),(123,4+(1<<511),1)]) == ZeroTest(True,None)
        phase_index = 2*digit+1
        for i in (5,3,7,1,9,15):
            result = phase.test(3,[(1,0,1),(0,i,-1)])
            assert result.vanishes == (i%8 == phase_index)
            assert result.order_multiple % 8 == 0
        assert phase.test(512,[(1,0,1),(0,phase_index<<509,-1)]).vanishes

    # A separate dense cyclotomic reference checks mixed prime orders.
    def remainder(poly, divisor):
        out = poly[:]
        q = [0]*max(0,len(poly)-len(divisor)+1)
        for i in reversed(range(len(q))):
            q[i] = out[i+len(divisor)-1]
            for j,v in enumerate(divisor):
                out[i+j] -= v*q[i]
        return q,out[:len(divisor)-1]

    @lru_cache(maxsize=None)
    def cyclotomic(n):
        poly = [-1]+[0]*(n-1)+[1]
        for d in range(1,n):
            if n%d == 0:
                poly, rem = remainder(poly,cyclotomic(d))
                assert not any(rem)
        return poly

    rng = Random(154911)
    checks = 0
    for modulus, base, order in ((7,3,6),(13,2,12),(31,3,30),(67,4,33)):
        assert pow(base,order,modulus)==1 and all(pow(base,i,modulus)!=1 for i in range(1,order))
        phase = DyadicPhase(SampledPhase(modulus,base,1),rng)
        assert phase.test(0,[(0,0,1),(order,0,-1)]).vanishes
        full_angle = sum((phase._component_angle(p) for p in _primes(order) if order%p==0),
                         Fraction(0))
        assert full_angle.denominator == order
        for _ in range(120):
            k = rng.randrange(4)
            D = lcm(order,1<<k)
            terms = [(rng.randint(-20,20),rng.randint(-8,8),rng.randint(-2,2))
                     for _ in range(rng.randrange(2,8))]
            if checks%3==0:
                terms += [(e+order,u,-c) for e,u,c in terms]
            dense = [0]*D
            for e,u,c in terms:
                exponent = (e*full_angle + Fraction(u,1<<k))*D
                assert exponent.denominator==1
                dense[int(exponent)%D] += c
            expected = not any(remainder(dense,cyclotomic(D))[1])
            assert phase.test(k,terms).vanishes == expected
            checks += 1
    print(f"All four order-8 orientations, 512-bit dyadic weights and {checks} dense "
          "cyclotomic comparisons passed.")


if __name__ == "__main__":
    _check()
