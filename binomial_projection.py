"""Cyclic projections of the AKS binomial polynomial, using integer arithmetic.

Every successful probe returns a verifiable divisor. The bounded schedule can
exhaust its list without returning one. It makes no primality decision.
"""

from math import comb, gcd


def cyclic_product(left, right, modulus):
    width = len(left)
    if width >= 24:
        # Before reduction, each convolution coefficient is <= width * modulus².
        # A byte-aligned slot wider than that keeps ordinary integer carries out.
        slot = ((width * modulus**2).bit_length() + 7) // 8
        a = int.from_bytes(b"".join(x.to_bytes(slot, "little") for x in left), "little")
        b = int.from_bytes(b"".join(y.to_bytes(slot, "little") for y in right), "little")
        data = (a * b).to_bytes((2 * width) * slot, "little")
        coefficients = [int.from_bytes(data[i:i+slot], "little") for i in range(0, len(data), slot)]
        return [(coefficients[i] + coefficients[i + width]) % modulus for i in range(width)]
    product = [0] * width
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            product[(i + j) % width] += x * y
    return [c % modulus for c in product]


def folded_defect(n, width, offset=1):
    """Return (offset+X)^n - X^n - offset^n modulo n and X^width-1."""
    if n < 2 or width < 1:
        raise ValueError("n must be at least two and width must be positive")
    acc = [1] + [0] * (width - 1)
    power = acc.copy()
    power[0] = offset % n
    power[1 % width] += 1
    exponent = n
    while exponent:
        if exponent & 1:
            acc = cyclic_product(acc, power, n)
        exponent //= 2
        if exponent:
            power = cyclic_product(power, power, n)
    acc[0] -= pow(offset, n, n)
    acc[n % width] -= 1
    return [x % n for x in acc]


def gcd_pivot_factor(n, defect):
    """Try polynomial Euclid on X^width-1 and the folded defect.

    If a division would require inverting a proper zero divisor, its gcd with
    n is a factor. With only unit pivots the algorithm reduces to ordinary
    Euclid over every prime field dividing n.
    """
    divisor = defect.copy()
    width = len(divisor)
    dividend = [n - 1] + [0] * (width - 1) + [1]
    while True:
        while divisor and divisor[-1] == 0:
            divisor.pop()
        if not divisor:
            return None
        lead = divisor[-1]
        d = gcd(lead, n)
        if d > 1:
            return lead, d
        inverse = pow(lead, -1, n)
        while len(dividend) >= len(divisor):
            shift = len(dividend) - len(divisor)
            scale = dividend[-1] * inverse % n
            for i, value in enumerate(divisor):
                dividend[i + shift] = (dividend[i + shift] - scale * value) % n
            dividend.pop()
        dividend, divisor = divisor, dividend


def projection_factor(n, offsets):
    """Search in increasing offset order, with widths up to the bit length.

    Return (offset, width, source, value, gcd) for the first proper factor.
    """
    for offset in offsets:
        for width in range(1, n.bit_length() + 1):
            defect = folded_defect(n, width, offset)
            for value in defect:
                d = gcd(n, value)
                if 1 < d < n:
                    return offset, width, "coefficient", value, d
            pivot = gcd_pivot_factor(n, defect)
            if pivot is not None:
                return offset, width, "pivot", *pivot
    return None


def check():
    count = 0
    for n in range(2, 81):
        for width in (*range(1, 21), 24, 31, 43, 69):
            for offset in (1, 2):
                expected = [0] * width
                for k in range(1, n):
                    expected[k % width] += comb(n, k) * offset**(n-k)
                assert folded_defect(n, width, offset) == [x % n for x in expected]
                count += 1
    print(f"Verified {count} projections against exact integer binomial coefficients.")
    for n in (15, 77, 143, 10403, 404797, 4060081, 104342989):
        hit = projection_factor(n, range(1, 5))
        if hit:
            assert 1 < hit[-1] < n and gcd(hit[-2], n) == hit[-1]
        if n == 404797:
            assert hit == (1, 13, "pivot", 1126, 563)
            p = hit[-1]
            q = n // p
            # In this example (p-1)/2 and (q-1)/2 are distinct primes.
            u, v = (p - 1) // 2, (q - 1) // 2
            assert (u, v) == (281, 359)
            assert pow(4, u * v, n) == 1 and pow(4, u, n) != 1 and pow(4, v, n) != 1
        if n == 104342989:
            assert n == 10007 * 10427 and hit is None
        print(f"{n}: width limit {n.bit_length()}, witness {hit}")
    n = 2000003 * 3150817
    cap = n.bit_length()
    assert projection_factor(n, range(1, cap + 1)) is None
    print(f"{n}: all {cap**2} offset/width pairs up to {cap} missed.")
    defect = folded_defect(n, 206, 122)
    assert all(gcd(value, n) == 1 for value in defect)
    assert gcd_pivot_factor(n, defect) == (4926831716756, 3150817)
    assert n // 3150817 == 2000003
    print(f"{n}: offset 122 and width 206 yield a proper intermediate pivot.")


if __name__ == "__main__":
    check()
