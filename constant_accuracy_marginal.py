"""A constant-accuracy conditional-bit criterion for the joint half-wave law.

Use D_L from sign_marginal.py. Let r=2^v d (d odd), Q>=4r dyadic, M the
first dyadic width exceeding d, and e=1-d/M. At L=M or 2M, the return
indices in D_L are exactly the positive multiples of d below L: Q/L is
divisible by 2^v. Write G_L(k)=D_L(k)/D_(L/2)(k mod (L/2)) when the
parent has mass. The two sibling values of G are twice their conditional
probabilities. At a zero-mass parent use G=1 on both children.

With normalized Fourier coefficients, tau on a dyadic grid has nonnegative
coefficients because it is a half-wave autocorrelation. Its coefficient at
1 is 4/(L² sin²(π/L)) >= 4/π². Substitution k -> jk preserves spectral
nonnegativity (frequencies that coincide add). At frequency d the j=d term
in D_L therefore contributes at least (8/π²)(1-d/L); d is odd and hence
invertible modulo L. At L=M the parent is uniform and G=D. At L=2M the
parent is 1+2e tau(dk/M). Since sibling values of G average to 1, uniform
mean |G-D| is the uniform parent mean |1-D_M| <= 2e. Thus the real part
of the coefficient of G at d is at least (4/π²)(1+e)-2e at this width.

Use M if e>=1/6, otherwise 2M. The true coefficient exceeds 0.13 and the
parent density is at least 2/3. Suppose a chosen-point oracle predicts the
lower-child probability at any requested parent; clip outputs to [0,1].
If the oracle's mean response has mean absolute error at most 0.01 under
the true parent distribution at the selected width, the *uniform* mean
error in G is at most 2*(3/2)*0.01=0.03. The estimated coefficient at d
still exceeds 0.10. This permits deterministic predictions or fresh random
responses, including conditional sampling itself. The width can be hidden:
try every dyadic width. Other widths need only return bounded responses.

Finding a significant frequency by chosen-point queries. Center G by 1;
the resulting g is bounded by 1 and has unchanged nonzero coefficients.
For a frequency residue t mod B, B dividing L, the sum of |g_hat(h)|²
over h=t mod B is the expectation of

    g(x) g(x+uL/B) cos(2πtu/B)

for x uniform modulo L and u uniform modulo B. Expanding both g values in
characters proves the identity by orthogonality. Independent oracle draws
at the two points yield an unbiased estimator even when the points coincide.
Traverse the binary tree of these residue classes. For desired magnitude
a, put gamma=a². Estimate each energy to gamma/4 by averaging and retain
estimates at least 3gamma/4. Every class containing a significant frequency
survives, and each survivor has energy at least gamma/2. By Parseval there
are at most 2/gamma survivors per level. Hoeffding's inequality and a union
bound give polynomial query/time cost in log L, 1/a and log(1/failure).
The general cyclic SFT result appears in Adi Akavia's thesis, Thm. 3.16:
https://people.csail.mit.edu/akavia/AkaviaPhDThesis.pdf#page=61

Each odd candidate e' may be a multiple of the true odd part. Try e',
2e',4e',... below N, retaining its first modular return. Every return is
a multiple of r. The least return across the lists is exactly r whenever
they contain d. What remains to be constructed is the classical conditional
bit predictor on the modular inputs. The checks use ground truth.

Alternatively, at M the sign of D_M(s)-1 is the sign of cos(2πds/M)
away from its two ties. Suppose a ±1 classifier misclassifies at most
one fifth of *all* uniform residues, counting only errors away from ties.
Its real Fourier coefficient at d is at least the uniform mean |cos| minus
2/5. For M>=4, that mean is at least E cos²=1/2, since d is odd. Thus
magnitude 1/10 survives, including arbitrary classifier outputs at ties.
The same energy tree applies to the classifier directly. For d=1 one can
always include 1 in the candidate list.
"""

from cmath import exp
from math import ceil, cos, log, pi

from sign_marginal import direct_bin_masses


def significant_frequencies(width, centered, rng, magnitude=0.10, failure=0.01):
    """List significant frequencies of a bounded [-1,1] point oracle."""
    gamma = magnitude**2
    cap = ceil(2 / gamma)
    levels = width.bit_length() - 1
    query_bound = 2 * levels * cap
    samples = ceil(32 * log(2 * query_bound / failure) / gamma**2)

    prefixes = [0]
    for level in range(1, levels + 1):
        size = 1 << level
        survivors = []
        for parent in prefixes:
            for t in (parent, parent + size // 2):
                total = 0.0
                for _ in range(samples):
                    x, u = rng.randrange(width), rng.randrange(size)
                    y = (x + u * (width // size)) % width
                    phase = 2*pi * (((t*u) % size) / size)
                    total += centered(x) * centered(y) * cos(phase)
                if total / samples >= 0.75 * gamma:
                    survivors.append(t)
        if not survivors or len(survivors) > cap:
            return []
        prefixes = survivors
    return prefixes


def least_verified_lift(n, base, candidates):
    best = None
    for odd in candidates:
        if odd <= 0 or odd % 2 == 0:
            continue
        trial = odd
        while trial < n and (best is None or trial < best):
            if pow(base, trial, n) == 1:
                best = trial
                break
            trial *= 2
    return best


def order_from_predictor(n, base, lower_child, rng, failure=0.01):
    """For Q=2^(bit_length(N)+2), try every width of that law."""
    levels = n.bit_length() + 2
    candidates = {1}
    for level in range(1, levels + 1):
        width = 1 << level

        def centered(k):
            p = max(0.0, min(1.0, lower_child(width, k % (width // 2))))
            return (2*p - 1) if k < width // 2 else (1 - 2*p)

        candidates.update(significant_frequencies(width, centered, rng,
                                                   failure=failure / levels))
    return least_verified_lift(n, base, candidates)


def chosen_width(d):
    m = 1 << d.bit_length()
    return m if 6 * (m-d) >= m else 2*m


def check_profile(d, densities):
    width = len(densities)
    half = width // 2
    parents = [(densities[s] + densities[s+half]) / 2 for s in range(half)]
    assert min(parents) >= 2/3 - 1e-12
    lower = [densities[s] / (2*parents[s]) for s in range(half)]
    for noise, bound in [(0.0, 0.13), (0.01, 0.10)]:
        # Choose the direction of each perturbation adversarially for the cosine.
        cosines = [cos(2*pi*((d*s) % width)/width) for s in range(half)]
        values = [max(0, min(1, p-noise if c >= 0 else p+noise))
                  for p, c in zip(lower, cosines)]
        coefficient = sum((2*p-1)*c for p, c in zip(values, cosines)) / half
        assert coefficient > bound


def check():
    for d in range(1, 512, 2):
        if d > 1:
            critical = 1 << d.bit_length()
            cosines = [cos(2*pi*((s*d) % critical)/critical) for s in range(critical)]
            magnitudes = sorted((abs(c) for c in cosines), reverse=True)
            worst = (sum(magnitudes) - 2*sum(magnitudes[:critical//5])) / critical
            assert worst >= 0.1 - 1e-12
        width = chosen_width(d)
        densities = []
        for s in range(width):
            value = 1.0
            for j in range(d, width, d):
                e = (s*j) % width
                value += 2 * (1-j/width) * (1-4*min(e, width-e)/width)
            densities.append(value)
        check_profile(d, densities)
    for n, base, q, order in [(7,3,32,6), (11,2,64,10), (23,2,64,11), (15,2,16,4)]:
        masses = direct_bin_masses(n, base, q)
        d = order // (order & -order)
        width = chosen_width(d)
        check_profile(d, [float(width * sum(masses[s::width])) for s in range(width)])
    assert least_verified_lift(31, 2, [15, 3, 5]) == 5
    assert least_verified_lift(31, 30, [3, 1]) == 2

    # Test the exact class-energy identity independently of the tree's Monte Carlo budget.
    g = [1.0, 0.7, -0.4, 0.3, -1.0, -0.7, 0.4, -0.3]
    width = len(g)
    spectrum = [sum(y*exp(-2j*pi*h*x/width) for x,y in enumerate(g))/width
                for h in range(width)]
    for size in (1, 2, 4, 8):
        for t in range(size):
            energy = sum(abs(spectrum[h])**2 for h in range(t, width, size))
            estimate = sum(g[x]*g[(x+u*(width//size))%width]*cos(2*pi*t*u/size)
                           for x in range(width) for u in range(size)) / (width*size)
            assert abs(energy-estimate) < 1e-12
    print("Constant-accuracy bounds, finite modular laws, candidate lifts, and Fourier energies passed.")


if __name__ == "__main__":
    check()
