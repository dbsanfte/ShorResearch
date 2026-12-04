"""Small, reproducible checks of conditional Fourier probabilities in order finding.

Run with Python 3.8 or later. The full transform is intentionally a small-instance
reference. The first-informative-bit expression takes the order as input.
"""

from cmath import exp
from math import cos, gcd, isclose, pi, sin, tau


def output_distribution(base, modulus, size):
    """Fourier transform the joint state and sum over the unobserved residue."""
    assert gcd(base, modulus) == 1 and size > 0 and size & (size - 1) == 0
    residues = [pow(base, x, modulus) for x in range(size)]
    phases = [exp(1j * tau * x / size) for x in range(size)]
    probabilities = []
    for k in range(size):
        amplitudes = {}
        for x, residue in enumerate(residues):
            amplitudes[residue] = amplitudes.get(residue, 0j) + phases[k * x % size]
        probabilities.append(sum(abs(z) ** 2 for z in amplitudes.values()) / size**2)
    return probabilities


def next_bit_at_first_informative_depth(order, suffix):
    """Probability of bit zero, conditioned on the indicated low bits.

    For odd r and L/2 < r < L (dyadic L), the first L/2-bin marginal is
    uniform. In the L-bin marginal, the only positive colliding shift below
    L is r, with L-r pairs. The relative phase is 2*pi*r*s/L.
    """
    assert order > 1 and order % 2 == 1
    width = 1 << order.bit_length()
    assert 0 <= suffix < width // 2
    return 0.5 + (1 - order / width) * cos(tau * (order * suffix % width) / width)


def suffix_mass(order, size, width, suffix):
    """Closed form for the mass at K = suffix modulo width, for small numerical checks.

    width and size are powers of two, width divides size. Summing over Fourier
    bins selects differences divisible by size/width. In units of that stride
    a collision requires a difference divisible by w = order/gcd(order,stride).
    The width terms therefore form w classes of lengths h and h+1.
    """
    assert size >= width > 0 and size % width == 0 and 0 <= suffix < width
    w = order // gcd(order, size // width)
    if w >= width:
        return 1 / width
    h, extra = divmod(width, w)
    phase = suffix * w % width
    if phase == 0:
        return ((w - extra) * h**2 + extra * (h + 1)**2) / width**2
    if extra == 0:
        return 0.0

    # Argument reduction in integer arithmetic before any floating operation.
    def sine_at(index):
        remainder = index % width
        return sin(pi * min(remainder, width - remainder) / width)

    numerator = (w - extra) * sine_at(h * phase)**2 + extra * sine_at((h + 1) * phase)**2
    return numerator / (width * sine_at(phase))**2


def has_nonunit_factor(base, modulus, cutoff):
    """Slow reference for the missing fast interval decision procedure.

    The answer is whether the product of a^j-1 for 1 <= j <= cutoff shares
    a prime with the modulus. Early exit changes only its evaluation cost.
    """
    residue = 1
    for _ in range(cutoff):
        residue = residue * base % modulus
        if gcd(residue - 1, modulus) > 1:
            return True
    return False


def order_from_interval_test(base, modulus, interval_test):
    """Recover the exact order with O(log² N) calls to a threshold predicate.

    This reduction charges each call separately. The included implementation
    of the predicate can take exponentially many steps in the bit length.
    """
    assert modulus > 1 and gcd(base, modulus) == 1
    lo, hi = 0, modulus - 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if interval_test(base, modulus, mid):
            hi = mid
        else:
            lo = mid
    divisor = gcd(pow(base, hi, modulus) - 1, modulus)
    if divisor == modulus:
        return hi
    assert 1 < divisor < modulus
    # hi is already the order modulo divisor: an earlier return modulo
    # divisor would have made the interval predicate true before hi.
    right = order_from_interval_test(base, modulus // divisor, interval_test)
    common = hi // gcd(hi, right) * right
    # If y = a^common - 1, both child moduli divide y, so N divides y².
    # Consequently (1+y)^s = 1+s*y mod N, also for overlapping factors.
    y = pow(base, common, modulus) - 1
    return common * (modulus // gcd(modulus, y))


def check():
    branch_count = 0
    modular_inputs = 0
    for modulus in range(3, 90):
        for base in range(2, modulus):
            if gcd(base, modulus) != 1:
                continue
            # This enumeration supplies ground truth only.
            order = next(d for d in range(1, modulus) if pow(base, d, modulus) == 1)
            if order == 1 or order % 2 == 0:
                continue
            width = 1 << order.bit_length()
            # Check that folding the full spectrum also works when Q > L.
            for size in (width, 2 * width):
                distribution = output_distribution(base, modulus, size)
                for s in range(width // 2):
                    parent = sum(distribution[s::width // 2])
                    child = sum(distribution[s::width])
                    assert isclose(parent, 2 / width, abs_tol=1e-12)
                    assert isclose(child / parent, next_bit_at_first_informative_depth(order, s),
                                   abs_tol=1e-12)
                    branch_count += 1
            modular_inputs += 1

    # Doubling exponents misses both local orders for this input, whereas
    # the first three consecutive exponents yield a proper divisor.
    assert all(gcd(pow(2, 1 << j, 77) - 1, 77) == 1 for j in range(128))
    assert not has_nonunit_factor(2, 77, 2) and has_nonunit_factor(2, 77, 3)
    assert gcd(pow(2, 3, 77) - 1, 77) == 7

    order_checks = 0
    for modulus in range(2, 201):
        for base in range(1, modulus):
            if gcd(base, modulus) != 1:
                continue
            expected = next(j for j in range(1, modulus) if pow(base, j, modulus) == 1)
            assert order_from_interval_test(base, modulus, has_nonunit_factor) == expected
            order_checks += 1
    general_branches = 0
    for modulus in range(2, 34):
        for base in range(1, modulus):
            if gcd(base, modulus) != 1:
                continue
            order = order_from_interval_test(base, modulus, has_nonunit_factor)
            size = 64
            distribution = output_distribution(base, modulus, size)
            width = 1
            while width < size:
                for s in range(width):
                    parent = suffix_mass(order, size, width, s)
                    reference = sum(distribution[s::width])
                    assert isclose(parent, reference, abs_tol=1e-12)
                    if parent > 0:
                        child = suffix_mass(order, size, 2 * width, s)
                        assert isclose(child / parent, sum(distribution[s::2 * width]) / reference,
                                       abs_tol=1e-11)
                        general_branches += 1
                width *= 2
    return modular_inputs, branch_count, order_checks, general_branches


if __name__ == "__main__":
    inputs, branches, orders, general_branches = check()
    print(f"Verified {branches} conditional probabilities over {inputs} modular inputs.")
    print(f"Verified order recovery for {orders} coprime input pairs.")
    print(f"Verified {general_branches} positive-prefix branch probabilities at every depth.")
