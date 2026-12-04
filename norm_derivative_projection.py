"""Read late Euclidean degree drops from derivatives of one circulant norm.

Write B=sum b_i X^i, C_B for multiplication by B mod X^m-1, F=det C_B,
and e=(-1)^(m(m-1)/2). With the Hankel indexing of hankel_projection.py,
the following is an identity of integral polynomials in the b_i, for 0<=s<=m:

  det(partial_{b_((1+i+j) mod m)})_{0<=i,j<s} F = m^s e K_(m-s)(B).

Proof. First work over C at generic coefficients. At each m-th root z
use the variable y_z=B(z); then F=prod_z y_z. The operator matrix on
the left is V diag(z partial_{y_z}) V^T with V_(i,z)=z^i. Cauchy-Binet
expands its determinant over subsets of s distinct roots. Applying it to
the product replaces the derivatives for that subset by division by its
y_z's. Thus the result is F times det(sum_z z^(1+i+j)/y_z)_(i,j).
Fourier inversion makes this m^s F K_s(D), with D the cyclic inverse
of B. Write J for index reversal. H_m(B)=J C_B and H_m(B)^(-1)=C_D J.
Reverse both axes of its trailing s-by-s corner to obtain H_s(D).
Jacobi's complementary minor identity gives F K_s(D)=e K_(m-s)(B).
Polynomial identity over C implies identity over Z, then over any ring.
This includes singular B at which D cannot be formed.

For m a power of two, the norm derivatives have a direct implementation.
Write B(X)=E(X^2)+X O(X^2). Pair evaluations at z and -z to reduce the
norm to that of E(Y)^2-Y O(Y)^2 at half the width. Doing this over the
truncated ring (Z/N)[t]/t^3 computes the first two directional coefficients
through the same recursion. Direction b_i is X^i, reduced modulo X^m-1.
A mixed derivative uses the quadratic coefficient along X^i+X^j minus
the two separate quadratic coefficients. These are derivatives in the
independent folded coefficients, with the original offset held fixed.

After B is folded, four such norm evaluations compute K_(m-1), K_(m-2)
for odd N in soft-O(m log N) bit operations with quasi-linear arithmetic.
CPython timings follow its own multiplication cost. This provides selected
minors for any offset, including shared singular resultants. A uniform
guarantee for selecting a width and offset is a separate requirement.
"""

from math import gcd

from binomial_projection import cyclic_product, folded_defect


def _squared_jet(parts, n):
    """Coefficients through t^2 of (a + t*b + t^2*c)^2, cyclically."""
    a, b, c = parts
    ab = cyclic_product(a, b, n)
    ac = cyclic_product(a, c, n)
    bb = cyclic_product(b, b, n)
    return (cyclic_product(a, a, n), [(2*x) % n for x in ab],
            [(2*x + y) % n for x, y in zip(ac, bb)])


def norm_jet(coefficients, directions, n):
    """Return [t^0,t^1,t^2] of norm(B + t * sum(X^i for i in directions))."""
    m = len(coefficients)
    if n < 2 or m < 1 or (m & (m - 1)):
        raise ValueError("require N >= 2 and a power-of-two width")
    direction = [0] * m
    for i in directions:
        direction[i % m] = (direction[i % m] + 1) % n
    jet = ([b % n for b in coefficients], direction, [0] * m)
    while len(jet[0]) > 1:
        even = _squared_jet([row[::2] for row in jet], n)
        odd = _squared_jet([row[1::2] for row in jet], n)
        # Multiplication by Y in the half-width quotient rotates by one.
        jet = tuple([(v - o[i - 1]) % n for i, v in enumerate(a)]
                    for a, o in zip(even, odd))
    return tuple(row[0] for row in jet)


def last_two_minors(coefficients, n):
    """Return (K_m, K_(m-1), K_(m-2)) modulo odd N at dyadic width m>=2."""
    m = len(coefficients)
    if m < 2 or n % 2 == 0:
        raise ValueError("require width at least 2 and odd N")
    sign = (-1)**(m*(m-1)//2)
    inverse_width = pow(m, -1, n)
    norm, first, q1 = norm_jet(coefficients, (1,), n)
    q2 = norm_jet(coefficients, (2,), n)[2]
    q3 = norm_jet(coefficients, (3,), n)[2]
    q13 = norm_jet(coefficients, (1, 3), n)[2]
    second = q13 - q1 - q3 - 2*q2
    return (sign*norm % n, sign*first*inverse_width % n,
            sign*second*inverse_width**2 % n)


def check():
    from random import Random
    from hankel_projection import euclidean_indices, hankel, integer_determinant

    rng = Random(2403)
    count = 0
    for n in (3, 9, 15, 25, 35, 77, 209, 1003):
        for m in (2, 4, 8, 16, 32):
            for _ in range(6):
                b = [rng.randrange(n) for _ in range(m)]
                expected = tuple(integer_determinant(hankel(b, m-s)) % n
                                 for s in (0, 1, 2))
                assert last_two_minors(b, n) == expected
                count += 1
    print(f"Verified three terminal minors on {count} cyclic polynomials.")
    for n, p, q, m in ((209, 11, 19, 8), (1003, 17, 59, 16)):
        b = folded_defect(n, m, -1)
        full, first, second = last_two_minors(b, n)
        left, right = (euclidean_indices(b, r) for r in (p, q))
        assert full == 0 and gcd(first, n) == 1
        assert left[-1] == right[-1] == m-1
        assert (m-2 in left) != (m-2 in right)
        assert 1 < gcd(second, n) < n
        print(f"N={n}, width={m}, c=-1: residues {(full, first, second)}, "
              f"gcd at index {m-2} is {gcd(second,n)}.")


if __name__ == "__main__":
    check()
