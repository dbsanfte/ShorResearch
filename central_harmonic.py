"""An exact modular Hankel determinant with binary size and harmonic index.

Fix integers m >= 0, H >= 1 and c. Define

    a_n = c binom(2n,n) + 2 binom(2n,n+H),
    D_m = det[a_(i+j)]_(0 <= i,j < m).

The code evaluates D_m modulo any N >= 2 using a constant number of
second-order recurrences and modular powers. It takes O(log(m+2)+log(H+1))
modular multiplications, plus a constant number of binary integer index
operations including divmod. All intermediate residues have O(log N) bits.

Proof. Write X=2+t+t^-1 and let CT mean constant Laurent coefficient.
Since X^n=t^-n(1+t)^(2n), a_n=CT[X^n(c+t^H+t^-H)]. Use the monic
polynomial basis P_0=1, P_j=t^j+t^-j for j>0, in place of the powers of
X. Both triangular basis changes have determinant one. The unweighted
Gram matrix CT[P_i P_j] is diagonal with entries 1,2,...,2. Multiplying
by c+P_H and discarding basis indices >=m therefore gives a matrix whose
determinant, multiplied by 2^(m-1), is D_m when m>=1.

In a pair of residue classes +/-r mod H with 0<r<H/2, multiplication by
P_H connects each basis vector to its two adjacent indices in path order.
Indeed P_H P_i=P_(i+H)+P_|i-H| for i>0, i!=H. The connection between r
and H-r joins the two arms. The truncation i<m keeps an interval of this
path. A path of L retained indices has determinant F_L for c on its
diagonal, where F_-1=0, F_0=1, F_(j+1)=c F_j-F_(j-1).

The zero residue class has L>=1 indices. Its first edge has product 2
because P_H P_H=P_(2H)+2 and P_H P_0=P_H. Hence its determinant is
V_L=2F_L-cF_(L-1), with initial V_1=c, V_2=c^2-2. The class H/2, when
H is even, has an endpoint loop of weight one and determinant
F_L+F_(L-1), including the empty path. For m=qH+s an ordinary pair has
length 2q+[r<s]+[H-r<s]. Counting these lengths gives the three
multiplicities used below. At most two are positive: when s<=H/2 no
pair has two extras, and when s>H/2 every pair has at least one. There
are at most four active recurrence values including the boundary paths.
This proof takes place over the integers.

For an odd prime p and c^2!=4 mod p, let z+z^-1=c in F_(p^2). Then
F_j=(z^(j+1)-z^(-j-1))/(z-z^-1) and V_j=z^j+z^-j. The three types
of path factors vanish exactly when z^(2(L+1))=1 for F_L,
z^(2L)=-1 for V_L, and z^(2L+1)=1 for F_L+F_(L-1). Thus p|D_m
requires the order of z to divide one of the POSITIVE numbers
4q,4q+2,4q+4,4q+6. When c=+/-2 mod p one has F_j=(+/-1)^j(j+1)
and V_j=2(+/-1)^j. These conditions describe a factor signal from the
determinant. They do not guarantee one on every composite modulus.

Classical Chebyshev representations and product formula:
https://dlmf.nist.gov/18.5.E1 and https://dlmf.nist.gov/18.18.E21 .
Krattenthaler's general moment determinant transformation in terms of
orthogonal polynomials: https://arxiv.org/abs/2101.04225 . Here the
single harmonic permits the explicit path decomposition above.
"""

from math import comb, gcd


def _path_pair(length, offset, modulus):
    """Return F_length and F_(length-1) by binary doubling."""
    current, previous = 1, 0
    for bit in bin(length)[2:]:
        even = (current*current - previous*previous) % modulus
        before_even = previous * (2*current - offset*previous) % modulus
        if bit == "1":
            current, previous = (offset*even - before_even) % modulus, even
        else:
            current, previous = even, before_even
    return current, previous


def harmonic_determinant(size, harmonic, offset, modulus):
    """Compute D_size modulo modulus, including even and composite moduli."""
    if size < 0 or harmonic < 1 or modulus < 2:
        raise ValueError("expected size >= 0, harmonic >= 1 and modulus >= 2")
    if size == 0:
        return 1

    offset %= modulus
    quotient, remainder = divmod(size, harmonic)
    zero_length = quotient + (remainder > 0)
    current, previous = _path_pair(zero_length, offset, modulus)
    zero_factor = (2*current - offset*previous) % modulus
    result = pow(2, size - 1, modulus) * zero_factor % modulus

    pairs = (harmonic - 1) // 2
    first_extra = min(pairs, max(0, remainder - 1))
    both_extra = max(0, pairs - harmonic + remainder)
    multiplicities = (pairs-first_extra, first_extra-both_extra, both_extra)
    for extras, count in enumerate(multiplicities):
        if count:
            path_value, _ = _path_pair(2*quotient + extras, offset, modulus)
            result = result * pow(path_value, count, modulus) % modulus

    if harmonic % 2 == 0:
        end_length = quotient + (harmonic//2 < remainder)
        current, previous = _path_pair(end_length, offset, modulus)
        result = result * (current + previous) % modulus
    return result


def _check():
    from hankel_projection import integer_determinant

    checked = zero_residues = 0
    for size in range(10):
        for harmonic in range(1, 16):
            for offset in (-3, -2, -1, 0, 1, 2, 4):
                moments = [offset*comb(2*k,k) + 2*comb(2*k,k+harmonic)
                           for k in range(max(0, 2*size-1))]
                matrix = [moments[i:i+size] for i in range(size)]
                exact = integer_determinant(matrix)
                for modulus in (2, 9, 15, 257):
                    actual = harmonic_determinant(size, harmonic, offset, modulus)
                    assert actual == exact % modulus
                    checked += 1
                    zero_residues += actual == 0

    modulus = 1009*1013
    harmonic = (1 << 777) + 22
    quotient = (1009*((1 << 1024)+1) - 1)//2
    size = quotient*harmonic
    # For H even and s=0 the paths with c=2 give 2^m(2q+1)^(H/2).
    # At c=-2 the two sign contributions cancel and the exponent drops by one.
    for offset, exponent in ((2,harmonic//2), (-2,harmonic//2-1)):
        expected = pow(2, size, modulus) * pow(2*quotient+1, exponent, modulus) % modulus
        residue = harmonic_determinant(size, harmonic, offset, modulus)
        assert residue == expected and gcd(residue, modulus) == 1009

    # Crossing beyond the largest moment removes the harmonic entirely.
    assert harmonic_determinant(size, 2*size+1, -3, modulus) == (
        pow(2, size-1, modulus) * pow(-3, size, modulus) % modulus)

    # With H=1 only the first-kind Chebyshev value remains. This independent
    # check uses a Laurent parameter and no path recurrence.
    z = 2
    inverse = pow(z, -1, modulus)
    expected = pow(2, size-1, modulus) * (pow(z, size, modulus)
                                          + pow(inverse, size, modulus)) % modulus
    assert harmonic_determinant(size, 1, z+inverse, modulus) == expected
    assert harmonic_determinant(harmonic*(2*quotient+1), harmonic, 0, modulus) == 0

    # At H=2h and s=2h-1 only the pair containing H-1 misses its second
    # extra index. Check all four path values at large m and H.
    mixed_size = size + harmonic - 1
    length = quotient + 1
    def laurent_path(n):
        numerator = pow(z, n+1, modulus) - pow(inverse, n+1, modulus)
        return numerator * pow(z-inverse, -1, modulus) % modulus
    first = pow(z, length, modulus) + pow(inverse, length, modulus)
    other = (laurent_path(2*length-1)
             * pow(laurent_path(2*length), harmonic//2-2, modulus)) % modulus
    end = laurent_path(length) + laurent_path(length-1)
    expected = pow(2, mixed_size-1, modulus) * first * other * end % modulus
    assert harmonic_determinant(mixed_size, harmonic, z+inverse, modulus) == expected
    print(f"Verified {checked} direct determinant residues ({zero_residues} zero), "
          f"and six binary-index identities with size up to "
          f"{(harmonic*(2*quotient+1)).bit_length()} bits. "
          f"The c=2 and c=-2 controls both give gcd 1009 modulo {modulus}.")


if __name__ == "__main__":
    _check()
