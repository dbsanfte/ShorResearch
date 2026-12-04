"""Complementary leading Hankel minors in the cyclic polynomial ring.

Let R=(Z/N)[Y]/(Y^m-1); write b_i for the coefficients of B in R. The
matrix C_B of multiplication by B has entries b_((i-j) mod m). If J
reverses the m coordinates, H_m(B)=J C_B has entries b_((-1-i-j) mod m).
Let K_j(B) denote its leading j-by-j determinant and K_0=1. When K_m(B)
is a unit, D=B^(-1) exists in R and H_m(B)^(-1)=C_D J. Reversing both
axes of the trailing s-by-s block of this inverse gives H_s(D). Reversing
both axes preserves its determinant. Jacobi's complementary minor identity
applied to the leading principal minor therefore gives, also modulo N,

    K_(m-s)(B) = K_m(B) K_s(D),       0 <= s <= m.

The unit condition is equivalent to invertibility of the cyclic resultant
det C_B, since det J=(-1)^(m(m-1)/2). Thus the complementary determinant
has exactly the same gcd with N as the original minor. This replaces a
late minor by a small minor after D is computed. Computing D still uses
the whole folded polynomial; middle indices still have large complements.
The unit condition matters, and the identity provides no general speed
bound for locating a split.

To compute D without knowing any prime factor, use the characteristic
polynomial U^m+c_1 U^(m-1)+...+c_m of C_B. The trace of C_B^k equals
m times coefficient zero of B^k. Newton's identities give the coefficients
from those traces. If some k<=m is a nonunit, lift the entire computation
to precision N*m!; divide the kth numerator exactly by k while reducing
the precision by k. The numerator is known modulo a multiple of k and
is divisible by k as an integer, by Newton's identity over Z on any
integer lifts of B. The final precision is N. Cayley-Hamilton gives
the inverse using a single unit division by c_m. This path works even
when every entry of an invertible multiplication matrix is a nonunit.
"""

from itertools import product
from math import factorial, gcd

from binomial_projection import cyclic_product, folded_defect
from hankel_projection import hankel, integer_determinant


def cyclic_inverse(coefficients, modulus):
    """Return (D, K_m(B)) modulo modulus, with D=None for a nonunit resultant."""
    width = len(coefficients)
    if width < 1 or modulus < 2:
        raise ValueError("expected positive width and modulus at least two")
    base = [v % modulus for v in coefficients]
    lift = any(gcd(k, modulus) > 1 for k in range(2, width + 1))
    precision = modulus * factorial(width) if lift else modulus

    power = [1] + [0] * (width - 1)
    traces = [0]
    powers = []
    for _ in range(width):
        powers.append([v % modulus for v in power])
        power = cyclic_product(power, base, precision)
        traces.append(width * power[0] % precision)

    char = [1]
    for k in range(1, width + 1):
        numerator = -sum(char[k - i] * traces[i] for i in range(1, k + 1))
        if lift:
            coefficient, remainder = divmod(numerator % precision, k)
            if remainder:
                raise ArithmeticError("Newton numerator failed an exact division")
            precision //= k
        else:
            coefficient = numerator * pow(k, -1, modulus) % modulus
        char.append(coefficient)

    reversal_sign = (-1) ** (width * (width - 1) // 2)
    full_minor = reversal_sign * (-1) ** width * char[-1] % modulus
    if gcd(full_minor, modulus) != 1:
        return None, full_minor
    scale = -pow(char[-1], -1, modulus)
    weights = [scale * c % modulus for c in reversed(char[:-1])]
    inverse = [sum(w * x for w, x in zip(weights, column)) % modulus
               for column in zip(*powers)]
    return inverse, full_minor


def determinant_mod(matrix, modulus):
    """Use unit row pivots; if needed evaluate the residual determinant exactly."""
    rows = [[v % modulus for v in row] for row in matrix]
    factor = 1
    for i in range(len(rows)):
        pivot_row = next((r for r in range(i, len(rows)) if gcd(rows[r][i], modulus) == 1),
                         None)
        if pivot_row is None:
            if all(row[i] == 0 for row in rows[i:]):
                return 0
            trailing = [row[i:] for row in rows[i:]]
            return factor * integer_determinant(trailing) % modulus
        if i != pivot_row:
            rows[i], rows[pivot_row] = rows[pivot_row], rows[i]
            factor = -factor
        pivot = rows[i][i]
        factor = factor * pivot % modulus
        inverse = pow(pivot, -1, modulus)
        for row in rows[i + 1:]:
            scale = row[i] * inverse % modulus
            if scale:
                for j in range(i + 1, len(rows)):
                    row[j] = (row[j] - scale * rows[i][j]) % modulus
    return factor


def check():
    instances = identities = 0
    for n, max_width in ((4, 4), (6, 4), (7, 3)):
        for width in range(1, max_width + 1):
            for b in product(range(n), repeat=width):
                d, full = cyclic_inverse(b, n)
                exact = integer_determinant(hankel(b, width)) % n
                assert exact == full == determinant_mod(hankel(b, width), n)
                assert (d is not None) == (gcd(exact, n) == 1)
                instances += 1
                if d is None:
                    continue
                assert cyclic_product(list(b), d, n) == [1] + [0] * (width - 1)
                for j in range(width + 1):
                    left = integer_determinant(hankel(b, j)) % n
                    dual = integer_determinant(hankel(d, width - j)) % n
                    assert left == full * dual % n
                    identities += 1
    # C_B has no unit entries yet is invertible; H_2 has determinant -1.
    assert cyclic_inverse([2, 3], 6) == ([2, 3], 5)
    print(f"Checked {instances} folded polynomials and {identities} "
          "complementary minor identities, including composite moduli.")

    for n, width, offset, j, expected_factor in (
        (404797, 13, 1, 11, 563),
        (6301643452451, 62, 206, 43, 2000003),
        (6301643452451, 206, 122, 57, 3150817),
    ):
        b = folded_defect(n, width, offset)
        d, full = cyclic_inverse(b, n)
        assert d is not None and cyclic_product(b, d, n) == [1] + [0] * (width - 1)
        assert full == determinant_mod(hankel(b, width), n)
        left = determinant_mod(hankel(b, j), n)
        dual = determinant_mod(hankel(d, width - j), n)
        assert left == full * dual % n
        assert gcd(dual, n) == gcd(left, n) == expected_factor
        print(f"N={n} m={width} c={offset}: K_{j}(B)={left}, K_{width}(B)={full}, "
              f"K_{width-j}(D)={dual}, gcd={gcd(dual, n)}.")


if __name__ == "__main__":
    check()
