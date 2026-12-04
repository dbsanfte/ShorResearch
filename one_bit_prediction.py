"""Check a constant-accuracy next-bit criterion against modular Fourier samples.

For odd order r > 1, M the first dyadic integer above r, and Q >= 2M
dyadic, write D_L(k) = L Pr(K = k mod L). At L = M or 2M the Fourier
coefficient of D_L at r equals 1-r/L: there are L-r exponent pairs at
distance r, and no collision at the complementary distance L-r.

Define G_L(k) = 2 Pr(child k | parent k mod (L/2)). In particular the two
values at sibling residues sum to 2. D_L(k) = G_L(k) D_{L/2}(parent).
Let eta = 1-r/M. At L=M the parent is uniform. If eta >= 1/5, G has
coefficient >= 1/5 at r. Otherwise take L=2M. At this scale the parent
density is 1+2 eta cos(2 pi r s/M), so its minimum exceeds 3/5. Averaging
over uniform k, |G_L-D_L| has mean at most 2 eta by sibling normalization.
Hence the coefficient of G_L at r is at least 1/2-3 eta/2 > 1/5.

An estimated lower-child probability with mean absolute error <= 1/100
under the correct parent law costs at most 2*(5/3)/100=1/30 in any
normalized Fourier coefficient. The coefficient at r still has magnitude
at least 1/6. A significant-Fourier-coefficient algorithm with chosen
point access can list it in randomized polynomial time. Other scales can
be tried, verifying each candidate with pow(a, candidate, N).

The checks below use ground-truth probabilities to verify the criterion.
The safe-semiprime example tests direct substitution of a nearby order.
Distinct odd frequencies in (M/2,M) yield orthogonal cosines at L=M.
"""

from math import cos, fsum, gcd, isclose, isqrt, tau

from conditional_bias import output_distribution, suffix_mass


def useful_width(order):
    assert order > 1 and order % 2 == 1
    first_width = 1 << order.bit_length()
    return first_width if 5 * (first_width - order) >= first_width else 2 * first_width


def check_certificate(order, width, child_mass):
    parent_count = width // 2
    parent_mass = [child_mass[s] + child_mass[s + parent_count] for s in range(parent_count)]
    assert min(parent_mass) * parent_count >= 0.6 - 1e-12
    lower = [child_mass[s] / parent_mass[s] for s in range(parent_count)]
    # An explicit perturbed evaluator, to exercise the accuracy statement as well.
    perturbed = [min(1.0, value + .01) if s % 2 else max(0.0, value - .01)
                 for s, value in enumerate(lower)]
    for predictor, bound in [(lower, .2), (perturbed, 1 / 6)]:
        # The sibling contributes the negative cosine because r is odd.
        coefficient = fsum((2 * p - 1) * cos(tau * (s * order % width) / width)
                           for s, p in enumerate(predictor)) / parent_count
        assert coefficient >= bound - 1e-12


def safe_semiprime_proxy():
    """Use only N to predict an order, then evaluate using independently checked factors."""
    N, p, q = 404797, 563, 719
    assert p * q == N
    u, v = (p - 1) // 2, (q - 1) // 2
    assert all(all(t % d for d in range(2, isqrt(t) + 1)) for t in (p, q, u, v))
    order = u * v
    assert pow(4, order, N) == 1 and pow(4, u, N) != 1 and pow(4, v, N) != 1
    # Approximate (N+1-2 sqrt(N))/4 by the nearest odd integer.
    # As N is nonsquare, the numerator lies strictly between the two adjacent
    # integers ending at upper_integer_numerator. This determines the rounding.
    floor_term = isqrt(4 * N)
    upper_integer_numerator = N + 1 - floor_term
    rounded = 2 * ((upper_integer_numerator - 1) // 8) + 1
    width = 1 << order.bit_length()
    assert width // 2 < order < rounded < width
    near_strength, true_strength = 1 - rounded / width, 1 - order / width
    correlation = 0.0
    absolute_error = 0.0
    for s in range(width // 2):
        proxy = near_strength * cos(tau * (s * rounded % width) / width)
        target = true_strength * cos(tau * (s * order % width) / width)
        correlation += proxy * target
        absolute_error += abs(proxy - target)
    correlation /= width // 2
    absolute_error /= width // 2
    assert isclose(correlation, 0.0, abs_tol=1e-12)
    return order, rounded, absolute_error


def check():
    count = 0
    for N in range(3, 70):
        for a in range(2, N):
            if gcd(a, N) != 1:
                continue
            order = next(d for d in range(1, N) if pow(a, d, N) == 1)
            if order == 1 or order % 2 == 0:
                continue
            width = useful_width(order)
            size = width * 2
            distribution = output_distribution(a, N, size)
            child_mass = [sum(distribution[s::width]) for s in range(width)]
            check_certificate(order, width, child_mass)
            count += 1
    for order in range(3, 1024, 2):
        width = useful_width(order)
        masses = [suffix_mass(order, width, width, s) for s in range(width)]
        check_certificate(order, width, masses)
    print(f"Verified both bounds from full modular Fourier distributions on {count} inputs.")
    print("Verified both bounds for all 511 odd orders from 3 to 1023.")
    order, rounded, error = safe_semiprime_proxy()
    print(f"N=404797: true order {order}, predicted {rounded}, mean absolute bias error {error:.6f}.")


if __name__ == "__main__":
    check()
