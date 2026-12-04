"""Recover a verified order multiple from weakly overlapping Fourier samples.

Let n>=2, b=bit_length(n), gcd(a,n)=1, r=ord_n(a), and Q the first
power of two strictly greater than n^2. For each call on the same n,a,Q,
suppose a classical source independently draws from a law whose overlap
with the ideal Shor bin distribution is at least 1/H, for a known integer
H>=1. The overlap of finite laws P,S is sum_k min(P(k),S(k)) = 1-TV(P,S).
The other mass may be arbitrary. Given H polynomial in b, the algorithm
below has polynomial bit complexity and uses O(H(log b + f)) samples for
failure probability <=2^(-f). Its power check certifies r divides the
returned integer. The construction does not require factoring that integer.

Tail bound. The ideal law is the uniform mixture over j=0,...,r-1 of the
phase-estimation kernels |sum_{x<Q} exp(2 pi i x(j/r-k/Q))/Q|^2.
This follows by expanding the Fourier basis on the r-element modular orbit.
Write k0 for the nearest bin to Qj/r and use circular distance on the
Q-cycle. At integer distance h>=1 from k0 a bin has mass at most
1/(4(h-1/2)^2): sum the geometric series and use sin(pi t/Q)>=2t/Q for
0<=t<=Q/2, with t the circular distance to Qj/r. The bound also holds
for grid-aligned phases, whose entire mass is at k0. There are at most
two bins at each distance. Comparison with the integral from T to
infinity bounds Pr[dist(k,k0)>T | j] by 1/(2T-1), for integer T>=1.

Decoding. Set T=4H. For a sampled bin test all shifts from -T to T
modulo Q. If the tail event above did not occur, these shifts include
k0. Also |k0/Q-j/r|<=1/(2Q)<1/(2r^2); no wrap is needed for k0 itself,
as Q/r>1. Legendre's continued-fraction criterion includes the reduced
j/r among the convergents of k0/Q, including j=0 with denominator one.
Take every convergent denominator <=n from every tested shift. For each
prime ell|r with ell>T, a uniform j fails to supply its full ell-part
only when ell divides j. Thus the ideal law's mass on bins whose decoded
list lacks this prime power is at most 1/ell+1/(2T-1) <=1/(2H).
For the actual law the good list event consequently has probability
>=1/H-1/(2H)=1/(2H), by the overlap assumption.

Seed E with lcm(1,...,min(T,n))^b: this includes every prime power of
r supported on ell<=T. Take the lcm with all decoded denominators.
Extraneous factors cost bit length but preserve divisibility. After K
independent draws, r fails to divide E with probability at most
b exp(-K/(2H)), by a union bound over the at most b distinct primes of r.
Using K=2H(ceil(log_2(b+1))+f) makes this at most 2^(-f).
The seed uses O(b T log(T+1)) bits; O(K T b) denominators of at most b
bits contribute at most O(K T b^2) further bits. All powers, convergents,
and gcd/lcm operations take polynomial time in b,H,f. Early return after
the modular power check is valid even when it uses a spurious denominator.

For an odd n with at least two prime divisors, a random unit has unequal
2-adic local-order valuations in two fields with probability >=1/2:
the two are independent and each atom of the cyclic 2-primary group's
valuation distribution has mass <=1/2. For each such base, every verified
multiple works in the usual squaring ladder. A trial therefore produces
a checked factor with probability >=(1-2^(-f))/2. Repeating and using
classical primality and perfect-power tests gives full factoring. The
remaining open step is a classical source with the required overlap for
general modular inputs. As a baseline the uniform-bin source has overlap
only O(sqrt(r/Q)): the union of radius-T windows around the r nearest
bins has uniform mass <=r(2T+1)/Q and the ideal tail is <=1/(2T-1).
Take T around sqrt(Q/r). Here Q>n^2 and r<n, so this is O(1/sqrt(n)).

Pooling over bases. Let lambda be the exponent of the finite abelian
group (Z/n)^*. Define the ideal pooled bin law by drawing a fresh uniform
unit a and then an ideal Shor bin for that a. The sampler may omit a
entirely: only the OVERLAP OF THE BIN MARGINALS must be >=1/H. In
particular average per-base overlap >=1/H suffices by convexity of TV.
The input may even associate each returned bin with a different base.

For each prime power ell^v exactly dividing lambda, the uniform unit
has an order missing that full power with probability <=1/ell. Indeed
a -> a^(lambda/ell) is a homomorphism whose image has exponent ell and
is nontrivial by minimality of lambda. Its kernel therefore has index
at least ell. Conditioned on a full ell-power in ord(a), the uniform
phase numerator is divisible by ell with probability 1/ell. Set T=8H
for window decoding and seed all primes <=8H. The pooled ideal bin
probability of missing ell^v for an unseeded ell is then at most
2/ell+1/(2T-1) <=1/(2H). The same overlap and union-bound arguments give
a multiple of lambda except with probability 2^(-f), using the same
sample budget. No base-dependent early power check is used. A fresh
uniform unit, independent of the decoded multiple, recovers the usual
factor-splitting probability even when every informative sample came
from a base whose own order gives no split. Every returned divisor is
verifiable. The multiple itself has a statistical guarantee: if lambda
does not divide E, x^E=1 defines a proper subgroup, so independent
uniform-unit tests each reject with probability >=1/2.

Alternatively, suppose the classical source produces single denominators
in [1,n] overlapping the ideal pooled law of r/gcd(j,r), with a and j
as above. No window is required and the ideal prime-power miss probability
is <=2/ell. Seeding up to 4H suffices. The uniform-bin overlap bound
also applies to the pooled output upon using lambda in place of r:
all possible phase centers lie on the lambda-denominator grid.

Shor's phase-estimation factoring algorithm and its continued fractions:
https://doi.org/10.1137/S0097539795293172 .
"""

from math import gcd, lcm
from random import SystemRandom

from sparse_vote_projection import ladder_split


def fourier_grid(n):
    if n < 2:
        raise ValueError("expected n >= 2")
    return 1 << (n * n).bit_length()


def convergent_denominators(numerator, denominator, limit):
    """Denominators of the ordinary finite continued fraction up to limit."""
    previous, current = 1, 0
    while denominator:
        quotient, remainder = divmod(numerator, denominator)
        previous, current = current, quotient * current + previous
        if current > limit:
            break
        yield current
        numerator, denominator = denominator, remainder


def decoded_denominators(observed, grid, n, radius):
    """Decode the circular window only once if its shifts cover the grid."""
    if not isinstance(observed, int) or not 0 <= observed < grid or radius < 0:
        raise ValueError("invalid sample bin or radius")
    if 2 * radius + 1 >= grid:
        bins = range(grid)
    else:
        bins = ((observed + shift) % grid for shift in range(-radius, radius + 1))
    return {d for k in bins for d in convergent_denominators(k, grid, n)}


def _sample_budget(n, inverse_overlap, failure_bits):
    if n < 2:
        raise ValueError("expected n >= 2")
    if not isinstance(inverse_overlap, int) or inverse_overlap < 1:
        raise ValueError("expected a positive integer inverse overlap")
    if not isinstance(failure_bits, int) or failure_bits < 1:
        raise ValueError("expected a positive integer failure exponent")
    return 2 * inverse_overlap * (n.bit_length().bit_length() + failure_bits)


def _seed_exponent(n, cutoff):
    small = 1
    for d in range(2, min(n, cutoff) + 1):
        small = lcm(small, d)
    return small ** n.bit_length()


def recover_order_multiple(n, base, sample, inverse_overlap, failure_bits=8):
    """Return an E with a^E=1 mod n, or None after the bounded sample budget.

    sample(n, base, Q) must supply an independent integer bin on each call.
    inverse_overlap is an integer upper bound on the reciprocal overlap.
    """
    trials = _sample_budget(n, inverse_overlap, failure_bits)
    if gcd(base, n) != 1:
        raise ValueError("expected a unit base")
    radius = 4 * inverse_overlap
    exponent = _seed_exponent(n, radius)
    if pow(base, exponent, n) == 1:
        return exponent
    grid = fourier_grid(n)
    for _ in range(trials):
        observed = sample(n, base, grid)
        for d in decoded_denominators(observed, grid, n, radius):
            exponent = lcm(exponent, d)
        if pow(base, exponent, n) == 1:
            return exponent
    return None


def factor_with_base(n, base, sample, inverse_overlap, failure_bits=8):
    """One verified split attempt at a supplied unit; excess factors of E are fine."""
    multiple = recover_order_multiple(n, base, sample, inverse_overlap, failure_bits)
    if multiple is None:
        return None
    split = ladder_split(n, base, 2 * multiple)
    return split.equal_block if split is not None else None


def pooled_order_multiple(n, sample_bin, inverse_overlap, failure_bits=8):
    """Pool independent sample_bin(n,Q) draws; E is a multiple of lambda statistically."""
    trials = _sample_budget(n, inverse_overlap, failure_bits)
    grid = fourier_grid(n)
    radius = 8 * inverse_overlap
    exponent = _seed_exponent(n, radius)
    for _ in range(trials):
        for d in decoded_denominators(sample_bin(n, grid), grid, n, radius):
            exponent = lcm(exponent, d)
    return exponent


def pooled_denominator_multiple(n, sample_denominator, inverse_overlap, failure_bits=8):
    """Pool independent sample_denominator(n) draws from the denominator source."""
    trials = _sample_budget(n, inverse_overlap, failure_bits)
    exponent = _seed_exponent(n, 4 * inverse_overlap)
    for _ in range(trials):
        d = sample_denominator(n)
        if not isinstance(d, int) or not 1 <= d <= n:
            raise ValueError("expected a denominator in [1,n]")
        exponent = lcm(exponent, d)
    return exponent


def split_with_fresh_units(n, multiple, trials=1, rng=None):
    """Make independent attempts after pooling; return a checked proper block or None."""
    if n < 2 or multiple < 1 or trials < 1:
        raise ValueError("expected n >= 2, positive multiple and positive trial count")
    rng = SystemRandom() if rng is None else rng
    for _ in range(trials):
        base = rng.randrange(1, n)
        while gcd(base, n) != 1:
            base = rng.randrange(1, n)
        split = ladder_split(n, base, 2 * multiple)
        if split is not None:
            return split.equal_block
    return None


def check():
    from cmath import exp
    from math import pi
    from random import Random

    decoded = 0
    for n in range(2, 30):
        grid = fourier_grid(n)
        for r in range(1, n + 1):
            for j in range(r):
                center = (2 * grid * j + r) // (2 * r)
                d = r // gcd(j, r)
                for shift in (-2, 0, 2):
                    assert d in decoded_denominators((center + shift) % grid, grid, n, 2)
                    decoded += 1

    tail_checks = 0
    grid = 64
    for r in (4, 7, 11, 15):
        for j in range(r):
            center = (2 * grid * j + r) // (2 * r)
            law = [abs(sum(exp(2j * pi * x * (j / r - k / grid))
                           for x in range(grid)) / grid) ** 2 for k in range(grid)]
            assert abs(sum(law) - 1) < 1e-11
            for radius in (1, 2, 5, 9):
                tail = sum(law[k] for k in range(grid)
                           if min((k-center) % grid, (center-k) % grid) > radius)
                assert tail <= 1 / (2 * radius - 1) + 1e-12
                tail_checks += 1

    n, base = 607 * 11, 2
    r = next(k for k in range(1, n) if pow(base, k, n) == 1)
    assert r == 3030 and r % 101 == 0
    counts = [0, 0]
    rng = Random(44571)

    def contaminated(_n, _base, grid):
        # Ground truth is used only in this test source. Three quarters of
        # observations point to the spurious denominator 17. The rest give
        # nearest bins for uniformly chosen EVEN phases, none coprime to r.
        # Each such ideal bin has mass >=4/(pi^2*r), and our source gives it
        # >=1/(2r). Therefore the total overlap is >=2/pi^2 > 1/5.
        if rng.randrange(4):
            counts[0] += 1
            return (grid + 8) // 17
        counts[1] += 1
        j = 2 * rng.randrange(r // 2)
        return (2 * grid * j + r) // (2 * r)

    multiple = recover_order_multiple(n, base, contaminated, 5)
    assert multiple is not None and multiple % r == 0 and all(counts)
    assert multiple % 17 == 0 and r % 17 != 0
    factor = factor_with_base(n, base, contaminated, 5)
    assert factor in (11, 607) and n % factor == 0
    # A source with no promised overlap can exhaust its budget safely.
    assert recover_order_multiple(n, base, lambda _n, _a, _q: 0, 5, 2) is None
    print(f"Checked {decoded} shifted rational recoveries and {tail_checks} phase tails.")
    print(f"Even-phase contaminated source: recovered a verified multiple "
          f"of order {r} and factor {factor} of {n}.")

    # Half the units have the same local 2-adic order valuation, since
    # 607-1 and 11-1 each have exactly one factor of 2. Only these useless
    # bases contribute informative samples. The other half return phase 0.
    group_exponent = lcm(606, 10)
    good_bad = [0, 0]

    def selective_phase():
        a = rng.randrange(1, n)
        while gcd(a, n) != 1:
            a = rng.randrange(1, n)
        if (pow(a, 303, 607) == 1) != (pow(a, 5, 11) == 1):
            good_bad[1] += 1
            return 0, 1
        assert ladder_split(n, a, 2 * group_exponent) is None
        good_bad[0] += 1
        order = group_exponent
        for ell in (2, 3, 5, 101):
            while order % ell == 0 and pow(a, order // ell, n) == 1:
                order //= ell
        return rng.randrange(order), order

    def pooled_bin(_n, grid):
        # Each informative base's nearest-bin law has overlap >=4/pi^2.
        # Average overlap >=2/pi^2>1/5, without observing the bases.
        j, order = selective_phase()
        return (2 * grid * j + order) // (2 * order)

    def pooled_denominator(_n):
        # The conditional law at each informative base is exactly ideal.
        j, order = selective_phase()
        return order // gcd(j, order)

    pooled = pooled_order_multiple(n, pooled_bin, 5)
    direct = pooled_denominator_multiple(n, pooled_denominator, 2)
    assert all(good_bad) and pooled % group_exponent == direct % group_exponent == 0
    # A fresh random unit has a new chance to split, independently of the
    # original base/phase association. Check a split from each source.
    fresh_rng = Random(66904)
    for multiple in (pooled, direct):
        assert split_with_fresh_units(n, multiple, 32, fresh_rng) in (11, 607)
    print(f"Both anonymous pooled sources recovered multiples of lambda={group_exponent} "
          "while every informative base had equal local 2-adic valuations.")


if __name__ == "__main__":
    check()
