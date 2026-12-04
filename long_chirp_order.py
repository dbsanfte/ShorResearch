"""Exact order recovery from one biased quadratic readout on a long-order input.

Let Q be a power of two >=N² and r=ord_N(a). The input promise is
r >= sqrt(Q)/B, for a positive integer B. Given odd c and positive H,
the procedure returns either the exact order or None. None guarantees
that for EVERY linear term l, |E exp(2 pi i(cY²+lY)/Q)| < 1/H, where Y
is Shor's Fourier bin. It does not require an oracle for this expectation.
The converse implication is unnecessary: a weak chirp may also find r.

The quadratic inverse theorem in chirp_witness.py gives W=8192H² and a
nonzero returning E*=|v*Q+c*w|, |v|<=3W, |w|<=W, whenever some l has that
bias and r>4W. Moreover E*=2R²|h|, where R is r or r/2, and
1<=|h|<=WQ/R²<=4WB². The public rectangle solver can return a DIFFERENT
return E. To transfer this square-factor information, first look for odd
orders up to 6W². If the search fails then r>6W². All the returning pairs
in the rectangle lie on one line: from two returns, r divides both Q*det
and c*det. The two coefficients Q,c are coprime, and |det|<=6W².
Thus each pair is a nonzero integer multiple of the same primitive vector,
with scalar of magnitude <=3W. For P=4WB² and every prime p>P the two
exponents E,E* have identical p-valuations, which at high bias equal
2*v_p(r). This conclusion includes p not dividing either exponent.

Strip all primes <=P from E, obtaining U. At high bias, U is a square,
and sqrt(U) is exactly the part of r supported on primes >P. Multiply it
by the small part of E and remove unnecessary small prime factors by modular
return tests. At high bias the result is r. At arbitrary bias, if it returns
then it is a multiple s of r and every prime dividing s/r is >P. The high-
bias result satisfies r²<=2E*<=8WQ. Whenever s²<=8WQ, the promise gives
s/r<=B sqrt(8W)<P, hence s=r even for weak signals. Otherwise abstain.

Runtime is polynomial in log N, log Q and the numerical B,H. Trying a
perfect-square return first often skips trial division. If the promise on
r is unavailable, an asserted order need only be a verified multiple.
"""

from math import gcd, isqrt
from random import SystemRandom

from chirp_witness import rectangle_relation
from known_phase import bounded_odd_order, sample_known_order


def _strip_small_primes(value, limit):
    """Return the remaining cofactor and the distinct removed primes."""
    primes = []
    divisor = 2
    while divisor <= limit and divisor*divisor <= value:
        if value % divisor == 0:
            primes.append(divisor)
            while value % divisor == 0:
                value //= divisor
        divisor = 3 if divisor == 2 else divisor+2
    if 1 < value <= limit:
        primes.append(value)
        value = 1
    return value, primes


def _order_from_relation(n, a, q, exponent, width, promise):
    """Complete one returning relation after the small-order case is removed."""
    root = isqrt(exponent)
    if root*root == exponent and pow(a, root, n) == 1:
        # r divides root. The largest valid cofactor recovers the exact r.
        bound = isqrt((root*promise)**2 // q)
        for cofactor in range(bound, 0, -1):
            if root % cofactor == 0 and pow(a, root//cofactor, n) == 1:
                return root//cofactor
    high, small = _strip_small_primes(exponent, 4*width*promise**2)
    root = isqrt(high)
    if root*root != high:
        return None
    candidate = root*(exponent//high)
    if pow(a, candidate, n) != 1:
        return None
    for p in small:
        while candidate % p == 0 and pow(a, candidate//p, n) == 1:
            candidate //= p
    return candidate if candidate*candidate <= 8*width*q else None


def long_chirp_order(n, a, q, c, inverse_bias, promise):
    """Under ord(a)>=sqrt(q)/promise, find its order or certify weak bias."""
    if (n < 2 or gcd(a, n) != 1 or q < n*n or q & (q-1) or c % 2 == 0
            or not isinstance(inverse_bias, int) or inverse_bias < 1
            or not isinstance(promise, int) or promise < 1):
        raise ValueError("expected a unit, dyadic q>=n², odd c, and positive integer H,B")
    width = 8192*inverse_bias**2
    order = bounded_odd_order(n, a, 6*width**2)
    if order is not None:
        return order
    c %= q
    shell = 1
    while True:
        pair = rectangle_relation(n, a, q, c, 3*shell, shell)
        if pair is not None:
            v, w = pair
            return _order_from_relation(n, a, q, abs(v*q+c*w), width, promise)
        if shell == width:
            return None
        shell = min(2*shell, width)


def sample_long_chirp(n, a, q, c, linear, inverse_error, promise, imaginary=False, rng=None):
    """Sample a +/-1 readout with TV <=1/H under the stated long-order promise.

    The ideal mean is the real (or imaginary) part of E e_Q(cY²+linear*Y).
    """
    from interval_fourier_search import _Grid

    order = long_chirp_order(n, a, q, c, inverse_error, promise)
    if rng is None:
        rng = SystemRandom()
    if order is None:
        return 1 if rng.getrandbits(1) else -1
    bits = q.bit_length()-1
    accuracy = inverse_error.bit_length()+1
    y = sample_known_order(order, bits, accuracy, rng)
    grid = _Grid(q, inverse_error, 1)
    coordinate = grid.at(4*((c*y+linear)*y % q))[int(bool(imaginary))]
    weight = grid.r + min(grid.r, max(-grid.r, coordinate))
    return 1 if rng.getrandbits(grid.r.bit_length()) < weight else -1


if __name__ == "__main__":
    from conditional_factoring import is_prime
    from random import Random

    checks = 0
    for n in range(2, 45):
        q = 1 << (n*n-1).bit_length()
        for a in range(1, n):
            if gcd(a, n) != 1:
                continue
            r, residue = 1, a
            while residue != 1:
                residue = residue*a % n
                r += 1
            b = isqrt(q)//r+2
            for c in (1, -3, q+5):
                assert long_chirp_order(n, a, q, c, 2, b) == r
                checks += 1
    # Above 6W², the public search really needs the rectangle certificate.
    r = 2147483693
    n, a = 2*r+1, 4
    assert is_prime(n) and is_prime(r) and pow(a, r, n) == 1
    q = 1 << (n*n-1).bit_length()
    b = isqrt(q)//r+2
    assert long_chirp_order(n, a, q, r*r, 1, b) == r
    assert long_chirp_order(n, a, q, 3*r*r, 1, b) == r
    assert long_chirp_order(n, a, q, 1, 1, b) is None
    assert _order_from_relation(n, a, q, 5*r, 8192, b) is None
    # H=2, a genuinely strong theoretical example: Q>=32768r² and odd
    # c=r² imply real bias >=1/2 by the geometric-tail argument.
    r = 17179869659
    n = 2*r+1
    assert is_prime(r) and is_prime(n) and pow(a, r, n) == 1
    large = 1 << (32768*r*r-1).bit_length()
    assert long_chirp_order(n, a, large, r*r, 2, isqrt(large)//r+2) == r
    rng = Random(19)
    assert sample_long_chirp(15,2,256,1,0,4,4,rng=rng) == 1
    print(f"Verified {checks} small orders, four long-relation branches, and a strong chirp.")
