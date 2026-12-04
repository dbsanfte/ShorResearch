"""Factor a cyclic binomial projection using leading Hankel determinants."""

from itertools import product
from math import gcd

from binomial_projection import folded_defect


def hankel(coefficients, size):
    """Leading Laurent moment matrix for B(X)/(X^m - 1), in ascending degree."""
    m = len(coefficients)
    return [[coefficients[(-1 - i - j) % m] for j in range(size)]
            for i in range(size)]


def integer_determinant(matrix):
    """Bareiss elimination with integer row pivoting and exact division."""
    size = len(matrix)
    if size == 0:
        return 1
    rows = [row.copy() for row in matrix]
    sign, previous = 1, 1
    for j in range(size - 1):
        if rows[j][j] == 0:
            swap = next((i for i in range(j + 1, size) if rows[i][j]), None)
            if swap is None:
                return 0
            rows[j], rows[swap] = rows[swap], rows[j]
            sign = -sign
        pivot = rows[j][j]
        for i in range(j + 1, size):
            multiplier = rows[i][j]
            for k in range(j + 1, size):
                value = rows[i][k] * pivot - multiplier * rows[j][k]
                rows[i][k], residue = divmod(value, previous)
                assert residue == 0
            rows[i][j] = 0
        previous = pivot
    return sign * rows[-1][-1]


def hankel_factor(n, width, offset=1):
    """Return the first (minor size, determinant modulo n, proper gcd)."""
    coefficients = folded_defect(n, width, offset)
    for k in range(1, width + 1):
        determinant = integer_determinant(hankel(coefficients, k)) % n
        factor = gcd(determinant, n)
        if 1 < factor < n:
            return k, determinant, factor
    return None


def field_rank(matrix, p):
    """Ordinary modular Gaussian elimination; p must be prime."""
    rows = [[value % p for value in row] for row in matrix]
    rank = 0
    for col in range(len(matrix)):
        swap = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if swap is None:
            continue
        rows[rank], rows[swap] = rows[swap], rows[rank]
        inverse = pow(rows[rank][col], -1, p)
        for i in range(rank + 1, len(rows)):
            multiple = rows[i][col] * inverse % p
            for j in range(col, len(rows)):
                rows[i][j] = (rows[i][j] - multiple * rows[rank][j]) % p
        rank += 1
    return rank


def euclidean_indices(coefficients, p):
    """Return 0 followed by width minus each nonzero remainder degree."""
    m = len(coefficients)
    dividend = [p - 1] + [0] * (m - 1) + [1]
    divisor = [b % p for b in coefficients]
    indices = [0]
    while True:
        while divisor and divisor[-1] == 0:
            divisor.pop()
        if not divisor:
            return indices
        indices.append(m - len(divisor) + 1)
        inverse = pow(divisor[-1], -1, p)
        while len(dividend) >= len(divisor):
            scale = dividend[-1] * inverse % p
            shift = len(dividend) - len(divisor)
            for j, b in enumerate(divisor):
                dividend[shift + j] = (dividend[shift + j] - scale * b) % p
            dividend.pop()
        dividend, divisor = divisor, dividend


def check_profiles():
    count = 0
    for p in (2, 3, 5):
        for m in range(1, 5):
            for coefficients in product(range(p), repeat=m):
                indices = euclidean_indices(coefficients, p)
                expected = [indices[-1]] * (m + 1)
                for low, high in zip(indices, indices[1:]):
                    for k in range(low, high + 1):
                        expected[k] = low + max(0, 2 * k - high - low)
                for k, rank in enumerate(expected):
                    matrix = hankel(coefficients, k)
                    assert field_rank(matrix, p) == rank
                    assert (integer_determinant(matrix) % p != 0) == (k in indices)
                count += 1
    print(f"Verified all leading ranks and minors for {count} finite-field polynomials.")


def check_examples():
    for n, width, offset, expected_size, expected_factor in (
        (404797, 13, 1, 11, 563),
        (6301643452451, 21, 1451, 5, 3150817),
        (6301643452451, 62, 206, 43, 2000003),
        (6301643452451, 206, 122, 57, 3150817),
    ):
        witness = hankel_factor(n, width, offset)
        assert witness is not None
        size, determinant, factor = witness
        assert size == expected_size and factor == expected_factor
        assert gcd(determinant, n) == factor
        print(f"N={n}, width={width}, offset={offset}, minor={size}, "
              f"residue={determinant}, factor={factor}")


if __name__ == "__main__":
    check_profiles()
    check_examples()
