"""Exact classical readout of bounded Pauli experiments on Shor's control.

Write f(x)=a^x mod N on Q=2^n labels. The control density matrix is
rho[x,y]=[f(x)=f(y)]/Q. A Hermitian Pauli (u,v,k) acts on |x> by the
phase i^k (-1)^popcount(v & x), followed by the xor shift u.

If all shifts of a fixed measurement sequence belong to a known binary
space V of rank d, first measure the work label f(x) and the coset x+V.
These measurements commute with every requested projector. Draw x uniformly,
enumerate its coset, and initialize the uniform state on its intersection
with f^-1(f(x)). Simulating the sequence then costs 2^d poly(n,k,log N),
where k here denotes the number of measurements. The integer amplitudes
below implement the exact Born coins. The sequence itself need not commute.

More generally, consider any adaptive same-copy protocol. On a transcript t
let V_t be the span of its own shifts; the spans can vary across branches.
Run the protocol on a uniformly random computational basis input |x>. Call
the record bad if x+V_t contains another y with f(y)=f(x). Then

    Pr_dephased(t and good) <= Pr_ideal(t)       for EACH t.
    TV(ideal, dephased) <= Pr_dephased(bad).

Indeed the leaf effect E_t=K_t^* K_t is positive and block diagonal on
the cosets of V_t. Partition each coset into its f-fibers. A singleton
contributes E_t[x,x]/Q to both laws. Every other fiber S contributes
1_S^* E_t 1_S/Q >= 0 to the ideal law. Removing these fibers leaves
precisely Pr_dephased(t and good). Summing the missing mass proves the TV
bound. The same proof works for any coset-block-diagonal leaf effects
whose baseline experiment can be sampled. A single bad record gives the
verified positive order multiple |x-y|. On bases where the usual repeated
squaring procedure factors from an order multiple, use that factor on bad
records and use the original output verifier on good records. This has
success at least that of the ideal verifier, since the mass removed from
the ideal law equals Pr_dephased(bad). No bound on the joint union of all
branch spans is needed. Enumerating each realized span costs O(2^rank V_t).

There is also an EXACT sampler for such adaptive protocols with a given
path-rank bound D. Draw a baseline proposal (x,t). Let S be x's fiber in
x+V_t. Calculate L=||K_t 1_S||² / sum_{y in S} ||K_t |y>||² by replaying
the realized projectors on this coset. The denominator is positive on a
baseline proposal. Cauchy-Schwarz gives L<=|S|<=2^D. The baseline mass
of (S,t) is the denominator divided by Q, so weighting it by L gives the
ideal contribution of that fiber. Consequently E[L]=1. Accepting with the
rational probability L/2^D yields the exact ideal transcript in expected
2^D proposals, using O(2^(3D) poly(n,k,log N)) expected bit operations.
The policy may choose its next mask and its stopping time from all earlier
outcomes. It must halt after at most k measurements.

For an independent uniform rank-d subspace the probability of bad is at
most (2^d−1) floor((Q−1)/r)/(Q−1), by the expected number of partners
of a uniform x (each fiber has size <=ceil(Q/r)). In a contiguous block
of d control bits starting at bit j, all states in the coset have different
work labels whenever 2^d <= r/gcd(2^j,r). Such a block alone has exactly
maximally mixed readout. The full adaptive semiclassical inverse Fourier
transform uses a path span covering all its measured bits. The bounds here
provide no polynomial general Shor sampler.
"""

from collections import defaultdict
from fractions import Fraction
from math import gcd
from random import Random


def shift_span(shifts):
    space = {0}
    for u in shifts:
        if u not in space:
            space |= {s ^ u for s in space}
    return space


def branches(vector, pauli):
    """Unnormalized (I+P)v and (I-P)v as Gaussian-integer amplitudes."""
    u, v, k = pauli
    if (k - (u & v).bit_count()) % 2:
        raise ValueError("the Pauli observable must be Hermitian")
    image = {}
    for x, (re, im) in vector.items():
        rotation = (k + 2*(v & x).bit_count()) % 4
        image[x ^ u] = ((re, im), (-im, re), (-re, -im), (im, -re))[rotation]
    plus, minus = {}, {}
    for x in vector.keys() | image.keys():
        re, im = vector.get(x, (0, 0))
        f, g = image.get(x, (0, 0))
        if re+f or im+g:
            plus[x] = re+f, im+g
        if re-f or im-g:
            minus[x] = re-f, im-g
    return plus, minus


def norm2(vector):
    return sum(re*re+im*im for re, im in vector.values())


def _domain(n, a, bits):
    if n < 2 or bits < 0 or gcd(a, n) != 1:
        raise ValueError("expected a unit base and a nonnegative register width")
    return 1 << bits


def _check_width(pauli, size):
    if not 0 <= pauli[0] < size or not 0 <= pauli[1] < size:
        raise ValueError("Pauli mask lies outside the control register")


def measure(vector, pauli, rng):
    plus, minus = branches(vector, pauli)
    if rng.randrange(4*norm2(vector)) < norm2(plus):
        return 1, plus
    return -1, minus


def sample_fixed(n, a, bits, paulis, rng):
    """Exact sequence of Pauli outcomes on the original Shor state."""
    size = _domain(n, a, bits)
    paulis = tuple(paulis)
    for p in paulis:
        _check_width(p, size)
    label = rng.randrange(size)
    work = pow(a, label, n)
    vector = {}
    for shift in shift_span(p[0] for p in paulis):
        y = label ^ shift
        if pow(a, y, n) == work:
            vector[y] = (1, 0)
    transcript = []
    for pauli in paulis:
        outcome, vector = measure(vector, pauli, rng)
        transcript.append(outcome)
    return tuple(transcript)


def collision(n, a, x, shifts):
    work = pow(a, x, n)
    for shift in shift_span(shifts):
        y = x ^ shift
        if x != y and pow(a, y, n) == work:
            return abs(y-x)
    return None


def _baseline_path(size, policy, rng):
    x = rng.randrange(size)
    vector = {x: (1, 0)}
    transcript, paulis = (), []
    while (pauli := policy(transcript)) is not None:
        _check_width(pauli, size)
        paulis.append(pauli)
        outcome, vector = measure(vector, pauli, rng)
        transcript += (outcome,)
    return x, transcript, paulis


def adaptive_record(n, a, bits, policy, rng):
    """Dephased same-copy transcript and its verified order multiple, if any."""
    x, t, paulis = _baseline_path(_domain(n, a, bits), policy, rng)
    return t, collision(n, a, x, (p[0] for p in paulis))


def _likelihood(n, a, x, t, paulis, span):
    work = pow(a, x, n)
    fiber = [x ^ v for v in span if pow(a, x ^ v, n) == work]
    if len(fiber) == 1:
        return Fraction(1)

    def leaf_norm(labels):
        vector = {y: (1, 0) for y in labels}
        for outcome, pauli in zip(t, paulis):
            vector = branches(vector, pauli)[0 if outcome == 1 else 1]
        return norm2(vector)

    return Fraction(leaf_norm(fiber), sum(leaf_norm((y,)) for y in fiber))


def sample_adaptive(n, a, bits, policy, rank_bound, rng):
    """Exact adaptive sampler under the supplied uniform path-rank bound."""
    size = _domain(n, a, bits)
    if not 0 <= rank_bound <= bits:
        raise ValueError("expected a path rank bound within the width")
    cap = 1 << rank_bound
    while True:
        x, t, paulis = _baseline_path(size, policy, rng)
        span = shift_span(p[0] for p in paulis)
        if len(span) > cap:
            raise ValueError("the measurement policy exceeded its rank bound")
        weight = _likelihood(n, a, x, t, paulis, span)
        if rng.randrange(cap*weight.denominator) < weight.numerator:
            return t


def _leaves(vector, policy, transcript=(), shifts=()):
    pauli = policy(transcript)
    if pauli is None:
        yield transcript, shifts, Fraction(norm2(vector), 4**len(transcript))
        return
    for sign, branch in zip((1, -1), branches(vector, pauli)):
        if branch:
            yield from _leaves(branch, policy, transcript+(sign,), shifts+(pauli[0],))


if __name__ == "__main__":
    n, a, bits = 21, 4, 4
    q = 1 << bits
    fibers = defaultdict(dict)
    for x in range(q):
        fibers[pow(a, x, n)][x] = (1, 0)

    def policy(t):
        if not t:
            return 1, 0, 0
        if len(t) == 1:
            return (2 if t[0] == 1 else 4), 0, 0
        if len(t) == 2:
            return (0, 1, 0) if t[1] == 1 else (1, 1, 1)
        return None

    ideal, baseline, good, weighted = (defaultdict(Fraction) for _ in range(4))
    for fiber in fibers.values():
        for t, _, mass in _leaves(fiber, policy):
            ideal[t] += mass/q
    for x in range(q):
        for t, shifts, mass in _leaves({x: (1, 0)}, policy):
            baseline[t] += mass/q
            paulis = [policy(t[:j]) for j in range(len(t))]
            weighted[t] += mass/q * _likelihood(n, a, x, t, paulis, shift_span(shifts))
            if collision(n, a, x, shifts) is None:
                good[t] += mass/q
    tv = sum(abs(ideal[t]-v) for t, v in baseline.items())/2
    bad = 1-sum(good.values())
    assert sum(ideal.values()) == sum(baseline.values()) == 1
    assert all(good[t] <= ideal[t] for t in baseline)
    assert ideal == weighted
    assert 0 < tv <= bad < 1

    # Check the full distribution of the fixed sampler's initialization law.
    fixed = ((1, 0, 0), (2, 0, 0), (1, 1, 1))
    def fixed_policy(t):
        return fixed[len(t)] if len(t) < len(fixed) else None

    direct, by_coset = defaultdict(Fraction), defaultdict(Fraction)
    span = shift_span(p[0] for p in fixed)
    for fiber in fibers.values():
        for t, _, mass in _leaves(fiber, fixed_policy):
            direct[t] += mass/q
        for representative in {min(x ^ v for v in span) for x in fiber}:
            piece = {representative ^ v: (1, 0) for v in span if representative ^ v in fiber}
            for t, _, mass in _leaves(piece, fixed_policy):
                by_coset[t] += mass/q
    assert direct == by_coset
    rng = Random(17)
    assert sample_fixed(n, a, bits, fixed, rng) in direct
    for _ in range(32):
        assert sample_adaptive(n, a, bits, policy, 2, rng) in ideal
        t, multiple = adaptive_record(n, a, bits, policy, rng)
        assert t in baseline and (multiple is None or pow(a, multiple, n) == 1)
    print(f"Fixed law verified on {len(direct)} outcomes; adaptive TV={tv}, flagged mass={bad}")
