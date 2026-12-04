"""Find a local order by polynomial blocks and verify a folded degree witness.

For a unit a modulo N and a positive multiplier E, put u=a^E mod N.
The first positive j for which gcd(u^j-1,N)>1 is min_{p|N} ord_p(u).
For a block starting just after position k, the test product is P(u^k),
where P(Z)=prod_{h=1}^s(u^h Z-1). A product tree constructs P. Another
tree evaluates it at s successive giant steps u^k,u^(k+s),... with monic
remainders over Z/N. This works with repeated points and zero divisors:
the only reversed polynomials inverted as power series have constant 1.
On the earliest block with a nonunit product, scan individual factors in
order. Several different factors in that block can account for the whole
modulus. Saturating the first individual gcd gives the full prime-power
components with local order exactly j, including when N has repeated factors.

Block sizes 1,2,4,... cover disjoint successive intervals of size s^2.
Finding a first hit at j takes soft-O(sqrt(j)) modular ring operations with
fast polynomial arithmetic, plus the initial exponentiation. For a modulus
with at least two distinct primes, the least prime divisor is <=sqrt(N), so
the projection trial needs no exponent j beyond floor(sqrt(N)). If the
orders split, (0,E*j) gives the signed-score pair. If every local order
equals j, every ord_p(a) divides E*j; the squaring ladder on 2*E*j then
splits whenever the 2-adic valuations of the original local orders differ.
Uniform units have independent local valuations at different primes. At
an odd prime, each individual valuation has probability <=1/2, by counting
orders in the cyclic 2-primary subgroup. Thus every odd N with at least two
distinct prime divisors succeeds in one trial with probability >=1/2. An
even such N has the direct base -1 and pair (0,1). A prime power has no two
distinct residue fields and always produces None. Limiting the trial count
ensures termination for every N. The default E=2^bitlength(N) removes the
2-parts of all local orders, and other positive multipliers are supported.

With fast integer multiplication these trees cost soft-O(N^(1/4) log N)
bit operations in the worst case for the interval search, plus polynomial
bit costs in log N and the bit length of E for exponentiation, gcds and
certificate construction. Space for the levels is soft-O(N^(1/4) log N)
bits. Here soft-O suppresses logarithmic factors. The implementation packs
ordinary coefficient convolution into one Python integer multiplication;
its time therefore follows the interpreter's integer-multiplication cost.
In particular CPython's Karatsuba multiplication does not implement the
quasi-linear bit bound. Newton inversion and monic division use that same
multiplication; an ordinary long division handles small degrees.

For the general baby-step/giant-step method for q-factorials see Bostan
and Yurkevich, https://arxiv.org/abs/2012.08656 . The certificate returned
by projection_from_block is independently checked using the folded defect.
"""

from math import gcd, isqrt
from random import SystemRandom

from sparse_vote_projection import (
    PairSplit,
    equal_prime_block,
    folded_degree_witness,
    ladder_split,
    projection_from_block,
)


def _multiply(left, right, n):
    """Ordinary convolution in ascending degree, with reduced coefficients."""
    length = len(left) + len(right) - 1
    if min(len(left), len(right)) < 12:
        result = [0] * length
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                result[i + j] += a * b
        return [value % n for value in result]
    bound = min(len(left), len(right)) * (n - 1) ** 2
    slot = (bound.bit_length() + 7) // 8
    x = int.from_bytes(b"".join(v.to_bytes(slot, "little") for v in left), "little")
    y = int.from_bytes(b"".join(v.to_bytes(slot, "little") for v in right), "little")
    data = (x * y).to_bytes(length * slot, "little")
    return [int.from_bytes(data[i:i + slot], "little") % n
            for i in range(0, len(data), slot)]


def _inverse_series(series, length, n):
    """Invert a series with constant coefficient one modulo Z^length."""
    inverse = [1]
    while len(inverse) < length:
        size = min(2 * len(inverse), length)
        correction = _multiply(series[:size], inverse, n)[:size]
        correction = [(-v) % n for v in correction]
        correction[0] = (2 + correction[0]) % n
        inverse = _multiply(inverse, correction, n)[:size]
        inverse += [0] * (size - len(inverse))
    return inverse


def _long_remainder(value, monic, n):
    result = value.copy()
    degree = len(monic) - 1
    for k in range(len(result) - 1, degree - 1, -1):
        scale = result[k]
        for j in range(degree):
            pos = k - degree + j
            result[pos] = (result[pos] - scale * monic[j]) % n
    return result[:degree]


def _monic_remainder(value, monic, n):
    """Divide by a nonconstant monic polynomial using reversal and Newton."""
    quotient_length = len(value) - len(monic) + 1
    if quotient_length <= 0:
        return value
    if min(quotient_length, len(monic)) < 16:
        return _long_remainder(value, monic, n)
    inverse = _inverse_series(monic[::-1], quotient_length, n)
    reversed_quotient = _multiply(value[-quotient_length:][::-1], inverse, n)
    quotient = reversed_quotient[:quotient_length][::-1]
    low_product = _multiply(quotient, monic[:-1], n)
    return [(v - w) % n for v, w in zip(value[:len(monic) - 1], low_product)]


def _product_tree(factors, n):
    levels = [factors]
    while len(levels[-1]) > 1:
        level = levels[-1]
        parents = [_multiply(level[i], level[i + 1], n)
                   for i in range(0, len(level) - 1, 2)]
        if len(level) % 2:
            parents.append(level[-1])
        levels.append(parents)
    return levels


def _evaluate_many(polynomial, points, n):
    tree = _product_tree([[(-point) % n, 1] for point in points], n)
    residues = [_monic_remainder(polynomial, tree[-1][0], n)]
    for level in reversed(tree[:-1]):
        residues = [_monic_remainder(residues[i // 2], monic, n)
                    for i, monic in enumerate(level)]
    return [residue[0] for residue in residues]


def _block_products(n, u, covered, size, count):
    factors = []
    power = 1
    for _ in range(size):
        power = power * u % n
        factors.append([n - 1, power])
    block = _product_tree(factors, n)[-1][0]
    step, point = power, pow(u, covered, n)
    points = []
    for _ in range(count):
        points.append(point)
        point = point * step % n
    return points, _evaluate_many(block, points, n)


def minimum_local_order(n, base, multiplier=1, bound=None):
    """Return (first local order of base^multiplier, saturated block) or None.

    The optional inclusive bound only tests positions from 1 through bound.
    With no bound every modulus and unit has a hit, including prime moduli.
    """
    if n < 2 or gcd(base, n) != 1 or multiplier < 1:
        raise ValueError("expected n >= 2, an invertible base and a positive multiplier")
    bound = n - 1 if bound is None else bound
    if bound < 0:
        raise ValueError("expected a nonnegative bound")
    u = pow(base, multiplier, n)
    covered, size = 0, 1
    while covered < bound:
        remaining = bound - covered
        count = min(size, (remaining + size - 1) // size)
        points, products = _block_products(n, u, covered, size, count)
        for i, (point, value) in enumerate(zip(points, products)):
            if gcd(value, n) == 1:
                continue
            start = covered + i * size
            power = point
            for j in range(start + 1, min(start + size, bound) + 1):
                power = power * u % n
                if gcd(power - 1, n) > 1:
                    return j, equal_prime_block(n, power - 1)
        covered += count * size
        size *= 2
    return None


def interval_projection_trial(n, base, multiplier=None):
    """Search with the supplied unit and return a checked (pair, projection)."""
    if n < 2:
        raise ValueError("expected n >= 2")
    multiplier = 1 << n.bit_length() if multiplier is None else multiplier
    hit = minimum_local_order(n, base, multiplier, isqrt(n))
    if hit is None:
        return None
    j, block = hit
    if block < n:
        pair = PairSplit(0, j * multiplier, block)
    else:
        pair = ladder_split(n, base, 2 * multiplier * j)
        if pair is None:
            return None
    return pair, projection_from_block(n, pair.equal_block)


def interval_projection(n, trials=1, rng=None, multiplier=None):
    """N-only search returning (base, signed-score pair, folded witness) or None."""
    if n < 2 or trials < 0 or (multiplier is not None and multiplier < 1):
        raise ValueError("expected n >= 2, nonnegative trials, and a positive multiplier")
    if trials == 0:
        return None
    if n % 2 == 0:
        witness = folded_degree_witness(n, 1, -1)
        if witness is None:
            return None
        return n - 1, PairSplit(0, 1, equal_prime_block(n, 2)), witness
    rng = SystemRandom() if rng is None else rng
    for _ in range(trials):
        base = rng.randrange(1, n)
        while gcd(base, n) != 1:
            base = rng.randrange(1, n)
        result = interval_projection_trial(n, base, multiplier)
        if result is not None:
            return base, *result
    return None


def check():
    from random import Random
    from binomial_projection import folded_defect

    rng = Random(48271)
    for n in (35, 81, 256, 2000003 * 3150817):
        for length in (17, 32, 65):
            polynomial = [rng.randrange(n) for _ in range(2 * length + 3)]
            divisor = [rng.randrange(n) for _ in range(length)] + [1]
            assert _monic_remainder(polynomial, divisor, n) == _long_remainder(polynomial, divisor, n)
            points = [rng.randrange(n) for _ in range(length)] + [0, 0, 1, 1]
            expected = [sum(c * pow(x, i, n) for i, c in enumerate(polynomial)) % n
                        for x in points]
            assert _evaluate_many(polynomial, points, n) == expected
    # Orders 2 and 3 have their first hits in the same block, with product 0.
    assert _block_products(35, 9, 1, 2, 1)[1] == [0]
    assert minimum_local_order(35, 9) == (2, 5)
    assert minimum_local_order(175, 9) == (2, 25) and gcd(9**2 - 1, 175) == 5
    assert _block_products(175, 149, 1, 2, 1)[1] == [0]
    assert minimum_local_order(175, 149) == (2, 25)
    assert interval_projection_trial(15, 2)[0] == PairSplit(0, 2, 3)

    cases = 0
    for n in range(2, 86):
        for base in range(1, n):
            if gcd(base, n) != 1:
                continue
            for multiplier in (1, 2, 7, 1 << n.bit_length()):
                u = pow(base, multiplier, n)
                j = next(k for k in range(1, n) if gcd(pow(u, k, n) - 1, n) > 1)
                block = equal_prime_block(n, pow(u, j, n) - 1)
                assert minimum_local_order(n, base, multiplier) == (j, block)
                assert minimum_local_order(n, base, multiplier, j - 1) is None
                cases += 1
    for n, primes in ((35, (5, 7)), (45, (3, 5)), (72, (2, 3)), (315, (3, 5, 7))):
        for multiplier in (1, 6, None):
            outcomes = [interval_projection_trial(n, a, multiplier)
                        for a in range(1, n) if gcd(a, n) == 1]
            assert 2 * sum(hit is not None for hit in outcomes) >= len(outcomes)
        base, pair, witness = interval_projection(n, 64, rng)
        assert pair.equal_block == equal_prime_block(n, pow(base, pair.right, n) - 1)
        defect = folded_defect(n, witness.width, witness.offset)
        degrees = [max((i for i, v in enumerate(defect) if v % p), default=-1) for p in primes]
        assert min(degrees) < max(degrees) == witness.highest_degree
        assert all((witness.lower_degree_block % p == 0) == (d < max(degrees))
                   for p, d in zip(primes, degrees))
    for n in (2, 4, 7, 27, 49, 256):
        assert interval_projection(n, 10, rng) is None
    n = 6301643452451
    multiplier = 1 << n.bit_length()
    assert minimum_local_order(n, 2, multiplier, isqrt(n)) == (98463, 3150817)
    pair, witness = interval_projection_trial(n, 2, multiplier)
    assert pair == PairSplit(0, multiplier * 98463, 3150817)
    assert gcd(pow(2, pair.right, n) - 1, n) == 3150817
    assert (witness.width, witness.offset, witness.lower_degree_block) == (1, 3150816, 3150817)
    assert gcd(folded_defect(n, witness.width, witness.offset)[0], n) == 3150817
    print(f"Verified {cases} local-order searches and their lower cutoffs, "
          "polynomial blocks, ladder probabilities and folded degree certificates.")
    print(f"N={n}, base=2, first local order {98463}, width {witness.width}, "
          f"offset {witness.offset}, factor {witness.lower_degree_block}.")


if __name__ == "__main__":
    check()
