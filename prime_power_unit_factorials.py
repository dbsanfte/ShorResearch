"""Binomial coefficients modulo a supplied prime power, using short polynomials.

For known prime p, precision e>=1 and m=p^e, put

    F(t) = prod_{1<=i<p} (pt+i)  (mod m).

The coefficient at degree j is divisible by p^j, so all degrees >=e
vanish in the full polynomial ring (Z/m)[t]. For p<=e construct F from
its linear factors. For p>e its values at 0,...,e-1 determine it by
Newton interpolation since all j! for j<e are units. Block factorial
products give each value in softly O(sqrt(p)) modular operations with
fast polynomial arithmetic. For e=1, Wilson gives the constant directly.

Cache B_s(t)=prod_{0<=i<s}F(t+i) for s a power of two. The next entry
is B_s(t)*B_s(t+s). Both shifting and multiplication preserve divisibility
of coefficient j by p^j. Therefore discarding degrees >=e is sound even
when a later step substitutes t+s. The set bits of T partition [0,T)
into dyadic intervals: evaluate a cached polynomial at each interval's
start and multiply to find the product of the first T entire p-blocks.

The product of units in one complete period mod m is -1 for odd p or
m=4, and 1 otherwise (pair each unit with its inverse). This reduces
each unit prefix to its remainder mod m. The last partial p-block is
handled by a second square-root-size block product. The p-free part
of n! is the product of these unit prefixes at n, floor(n/p), and so on.
Legendre's formula gives the missing p-power before division by the two
unit factorials. No nonunit is inverted.

For a call on n>=1 use D=1+floor(log_p n). Setup costs O(e*sqrt(p))
modular operations up to logarithmic factors and poly(e) interpolation
work when p>e. At most O(log m) cached doublings cost O(e^2) modular
operations each. The three unit factorials together use O(D) prefixes,
each with O(e log m) arithmetic plus softly O(sqrt(p)) for its tail.
For p<=e initialization instead costs O(pe); for e=1 setup is constant.
The square-root bound describes the fast-polynomial arithmetic model.
The standard-Python fallback and optional FLINT backend are documented
in block_factorial.py. These bounds depend on the numerical p.
"""

from math import isqrt

from block_factorial import block_products


def _range_product(start, length, modulus):
    if length == 0:
        return 1
    width = 1+isqrt(length-1)
    value = 1
    for block in block_products(start, length, width, modulus):
        value = value*block % modulus
    return value


def _multiply(left, right, limit, modulus):
    length = min(limit, len(left)+len(right)-1)
    result = [0]*length
    for i, x in enumerate(left):
        for j in range(min(len(right), length-i)):
            result[i+j] += x*right[j]
    return [v % modulus for v in result]


def _shift(coefficients, amount, modulus):
    """Compose with t+amount by polynomial Horner evaluation."""
    result = [coefficients[-1]]
    for v in reversed(coefficients[:-1]):
        result = [(v+amount*result[0]) % modulus] + [
            (result[i-1]+amount*result[i]) % modulus for i in range(1, len(result))
        ] + [result[-1]]
    return result


def _evaluate(coefficients, point, modulus):
    value = 0
    for v in reversed(coefficients):
        value = (value*point+v) % modulus
    return value


def _unit_block_polynomial(p, e, modulus):
    if e == 1:
        return [modulus-1]
    if p <= e:
        result = [1]
        for i in range(1, p):
            result = _multiply(result, [i, p], e, modulus)
        return result

    differences = [_range_product(p*t, p-1, modulus) for t in range(e)]
    coefficients = [0]*e
    basis, factorial = [1], 1
    for j in range(e):
        scale = differences[0]*pow(factorial, -1, modulus) % modulus
        for i, v in enumerate(basis):
            coefficients[i] = (coefficients[i]+scale*v) % modulus
        if j+1 < e:
            basis = _multiply(basis, [-j, 1], e, modulus)
            factorial = factorial*(j+1) % modulus
            differences = [(b-a) % modulus for a, b in zip(differences, differences[1:])]
    return coefficients


class PrimePowerFactorials:
    """Evaluate binomial(n,k) modulo p**e. The caller supplies a known prime p."""

    def __init__(self, p, e):
        if not isinstance(p, int) or p < 2 or not isinstance(e, int) or e < 1:
            raise ValueError("expected a known prime >=2 and positive integer precision")
        self.p, self.e = p, e
        self.modulus = p**e
        self._blocks = [_unit_block_polynomial(p, e, self.modulus)]
        self._negative_period = p != 2 or e == 2

    def _full_blocks(self, count):
        start = 0
        value = 1
        for bit in range(count.bit_length()):
            length = 1 << bit
            if bit == len(self._blocks):
                half = self._blocks[-1]
                other = _shift(half, length//2, self.modulus)
                self._blocks.append(_multiply(half, other, self.e, self.modulus))
            if count & length:
                value = value*_evaluate(self._blocks[bit], start, self.modulus) % self.modulus
                start += length
        return value

    def _unit_prefix(self, n):
        periods, remainder = divmod(n, self.modulus)
        count, tail = divmod(remainder, self.p)
        value = self._full_blocks(count)
        start = count*self.p
        if tail <= (self.p-1)//2:
            partial = _range_product(start, tail, self.modulus)
        else:
            missing = _range_product(start+tail, self.p-1-tail, self.modulus)
            block = _evaluate(self._blocks[0], count, self.modulus)
            partial = block*pow(missing, -1, self.modulus) % self.modulus
        if self._negative_period and periods % 2:
            value = -value
        return value*partial % self.modulus

    def _unit_factorial(self, n):
        value = 1
        while n:
            value = value*self._unit_prefix(n) % self.modulus
            n //= self.p
        return value

    def binomial(self, n, k):
        """Return C(n,k) mod p**e, or zero for k>n, with n,k nonnegative."""
        if not isinstance(n, int) or not isinstance(k, int) or n < 0 or k < 0:
            raise ValueError("expected nonnegative integers")
        if k > n:
            return 0
        if k == 0 or k == n:
            return 1
        a, b, c = n, k, n-k
        valuation = 0
        while a:
            a, b, c = a//self.p, b//self.p, c//self.p
            valuation += a-b-c
            if valuation >= self.e:
                return 0
        numerator = self._unit_factorial(n)
        denominator = self._unit_factorial(k)*self._unit_factorial(n-k) % self.modulus
        return self.p**valuation*numerator*pow(denominator, -1, self.modulus) % self.modulus


def check():
    from math import comb, prod
    from random import Random

    rng = Random(125341)
    checks = 0
    for p, e in ((2, 1), (2, 2), (2, 3), (2, 9), (3, 1), (3, 2), (3, 3),
                 (3, 7), (5, 4), (5, 5), (7, 3), (11, 8), (101, 4), (1009, 3)):
        calc = PrimePowerFactorials(p, e)
        modulus = p**e
        for t in (0, 1, 5, p+2):
            expected = prod(p*t+i for i in range(1, p)) % modulus
            assert _evaluate(calc._blocks[0], t, modulus) == expected
        for n in range(56):
            for k in range(n+2):
                assert calc.binomial(n,k) == comb(n,k) % modulus
                checks += 1
        for _ in range(20):
            n = rng.randrange(100, 5000)
            k = rng.randrange(n+1)
            assert calc.binomial(n,k) == comb(n,k) % modulus
            checks += 1
        n = (1 << 350)+1234567
        for k in (1, 2, 3, 5, 9):
            assert calc.binomial(n,k) == comb(n,k) % modulus
            checks += 1
    print(f"{checks} prime-power binomial comparisons passed")


if __name__ == "__main__":
    check()
