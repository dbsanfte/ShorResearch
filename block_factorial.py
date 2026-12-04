"""Products on consecutive blocks of an integer interval, modulo any positive m.

block_products(a, L, s, m) returns the product on (a+j*s,a+(j+1)*s]
for each full block, followed by the product on the remaining interval
if it is nonempty. Set omit_prime=p to omit all multiples of p. In this
mode s must be a multiple of p, so every full block has the same pattern
of omitted positions, even when a is negative or is not a multiple of p.

Form P(X)=prod(X+i), 1<=i<=s, skipping i for which p divides a+i
when requested. Evaluate P at all a+j*s with polynomial multipoint
evaluation. All subproduct and remainder polynomials used as divisors
are monic. No integer from an interval is divided out, and coincident
evaluation points and composite m are valid. The final partial block
costs fewer than s scalar multiplications.

With fast polynomial arithmetic the full blocks take softly O(s+L/s)
ring operations, up to the cost model for polynomial multiplication.
For width near sqrt(L) this is a square-root-size computation. When
python-flint is available the implementation uses FLINT polynomial
products and fmpz_mod_poly.multipoint_evaluate; otherwise it uses the
project's integral Kronecker multiplication and monic remainder tree.
The Python fallback's actual bit cost depends on Python's big-integer
multiplication. Small interval products are evaluated directly.

There is an exact dimension bound for constant linear recurrences in the
block index. Write F(t)=P(a+s*t) and let d be the number of retained offsets
(d=s without omissions). Its leading coefficient is s^d. For 0<=i,j<=d,
the Hankel matrix H[i,j]=F(i+j) has determinant

    (-1)^(d(d+1)/2) * (d! s^d)^(d+1).

Take forward differences first on the rows, then on the columns. These
unitriangular operations give entries Delta^(i+j) F(0), vanishing when
i+j>d and equal to d! s^d on the antidiagonal. Reversing the columns gives
the formula over the integers, hence modulo m. If gcd(s!,m)=1, the
determinant is a unit. Any representation F(t)=u T^t v on just t=0,...,2d
factors H into the rows u T^i and columns T^j v, forcing dimension >=d+1
by Cauchy-Binet. The bound is attained by storing the forward differences
of orders 0,...,d. The argument concerns exact constant linear transfers.
"""

try:
    from flint import fmpz_mod_poly_ctx
except ImportError:
    fmpz_mod_poly_ctx = None


def _direct(start, length, modulus, omit):
    result = 1 % modulus
    for value in range(start+1, start+length+1):
        if omit is None or value % omit:
            result = (result*value) % modulus
            if result == 0:
                break
    return result


def _flint_blocks(offsets, points, modulus):
    ring = fmpz_mod_poly_ctx(modulus)
    level = [ring([i, 1]) for i in offsets]
    while len(level) > 1:
        parents = [level[j]*level[j+1] for j in range(0, len(level)-1, 2)]
        if len(level) % 2:
            parents.append(level[-1])
        level = parents
    return [int(v) for v in level[0].multipoint_evaluate(points)]


def _python_blocks(offsets, points, modulus):
    from interval_projection import _evaluate_many, _product_tree

    factors = [[i % modulus, 1] for i in offsets]
    block = _product_tree(factors, modulus)[-1][0]
    return _evaluate_many(block, points, modulus)


def block_products(start, length, width, modulus, omit_prime=None):
    """Return canonical residues for blocks of start+1 through start+length."""
    if not all(isinstance(x, int) for x in (start, length, width, modulus)):
        raise TypeError("expected integer interval, width, and modulus")
    if length < 0 or width < 1 or modulus < 1:
        raise ValueError("expected nonnegative length and positive width and modulus")
    if omit_prime is not None and (not isinstance(omit_prime, int) or
                                   omit_prime < 2 or width % omit_prime):
        raise ValueError("the width must be divisible by the specified omission modulus >=2")
    count, tail = divmod(length, width)
    if modulus == 1:
        return [0]*(count+int(tail != 0))
    if width <= 4 or count*width <= 256 or count <= 1:
        out = [_direct(start+j*width, width, modulus, omit_prime) for j in range(count)]
    else:
        offsets = [i for i in range(1, width+1)
                   if omit_prime is None or (start+i) % omit_prime]
        point, step = start % modulus, width % modulus
        points = [(point+j*step) % modulus for j in range(count)]
        evaluate = _python_blocks if fmpz_mod_poly_ctx is None else _flint_blocks
        out = evaluate(offsets, points, modulus)
    if tail:
        out.append(_direct(start+count*width, tail, modulus, omit_prime))
    return out


def check():
    from math import factorial, gcd, prod
    from random import Random
    from hankel_projection import integer_determinant

    rng = Random(67021)
    checks = 0
    for modulus in (1, 4, 9, 27, 35, 121, 155, 65537, 2000003*3150817):
        for omit in (None, 2, 3, 5, 7):
            for _ in range(12):
                width = (omit or 1)*rng.randrange(1, 16)
                length = rng.randrange(0, 25)*width+rng.randrange(width)
                start = rng.randrange(-10000, 10000)
                expected = [
                    prod(x for x in range(a+1, min(a+width, start+length)+1)
                         if omit is None or x % omit) % modulus
                    for a in range(start, start+length, width)]
                assert block_products(start, length, width, modulus, omit) == expected
                checks += 1
    assert block_products(-1, 0, 5, 20) == []
    assert block_products(-4, 5, 6, 6, 3) == [2]
    try:
        block_products(1, 10, 4, 6, 3)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted an incompatible omission modulus")
    determinants = 0
    for modulus in (35, 121, 17*19):
        for width, omit in ((1,None), (4,None), (5,None), (12,None), (6,2), (6,3)):
            degree = width if omit is None else width-width//omit
            for start in (-25, 0, 319):
                values = block_products(start, (2*degree+1)*width, width, modulus, omit)
                matrix = [values[i:i+degree+1] for i in range(degree+1)]
                sign = (-1)**(degree*(degree+1)//2)
                det = integer_determinant(matrix) % modulus
                assert det == sign*pow(factorial(degree)*width**degree, degree+1, modulus) % modulus
                if gcd(factorial(width), modulus) == 1:
                    assert gcd(det, modulus) == 1
                determinants += 1
    backend = "Python" if fmpz_mod_poly_ctx is None else "FLINT"
    print(f"{checks} block comparisons and {determinants} Hankel determinants passed with {backend}")


if __name__ == "__main__":
    check()
