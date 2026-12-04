"""Finite certificates for the second wave of order-finding experiments.

Run with python3. All assertions use integer or rational arithmetic. A
floating-point root seeds one integer search. Decimal output is for display.
The circuit grid has Q = 2^(2 bit_length(N)) and the modular base is two.
The order-one mean uses a uniform unit base, including the identity.

The 32-bit j=9 prefix has a full affine plane. The sharp all-transcript
Sidon theorem applies to the 48- and 64-bit prefixes. The signed-path
results concern the standard doubled Fourier paths. The transfer bounds
concern the stated unsigned or separate-maximum estimates.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod


# (p, q, prime factors of ord_N(2) with repetition, round, XOR histogram)
BENCHMARKS = (
    (48523, 58909, (2, 2, 3, 4909, 8087), 9, {1: 130810, 2: 3}),
    (13780843, 15699623, (2, 3, 2296807, 7849811), 10, {1: 523776}),
    (3023889371, 3980973629, (2, 2, 5, 302388937, 995243407), 11, {1: 2096128}),
)


def certified_order(p, q, factors):
    for n in {p, q, *factors}:
        assert n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))
    r = prod(factors)
    assert p != q and pow(2, r, p*q) == 1
    assert all(pow(2, r//f, p*q) != 1 for f in set(factors))
    return r


def prefix(N, j):
    b = pow(2, 1 << (2*N.bit_length() - j), N)
    labels = [1]
    for _ in range(1, 1 << j):
        labels.append(labels[-1]*b % N)
    assert len(set(labels)) == len(labels)
    return labels


def xor_certificate(labels, bits):
    """Count each pair once. Separate the top three XOR bits to bound memory."""
    buckets = [[] for _ in range(8)]
    for x in labels:
        buckets[x >> (bits-3)].append(x)
    histogram = Counter()
    repeats = set()
    for top in range(8):
        counts = Counter()
        for i, bucket in enumerate(buckets):
            j = i ^ top
            if i > j:
                continue
            pairs = combinations(bucket, 2) if i == j else product(bucket, buckets[j])
            counts.update(x ^ y for x, y in pairs)
        histogram.update(counts.values())
        repeats.update(x for x, n in counts.items() if n > 1)
    return histogram, repeats


def reduced_roots(counts):
    """Coefficients at a primitive dyadic root, reduced modulo X^(n/2)+1."""
    half = len(counts)//2
    return [a-b for a, b in zip(counts[:half], counts[half:])]


def pauli_fourth_check(N):
    """Expand |<X^a Z^z>|^4 and average exactly over *all* Z masks.

    Each ordered transition contributes a root and a Walsh sign. The signs
    average to zero unless the four source labels XOR to zero. Each surviving
    term below has denominator L^4 after state normalization.
    """
    labels = prefix(N, 3)
    L = len(labels)
    moves = defaultdict(list)
    for e, x in enumerate(labels):
        for f, y in enumerate(labels):
            moves[x ^ y].append((x, e-f))
    assert len(moves) == 1 + L*(L-1)//2
    phases = Counter()
    for terms in moves.values():
        for (x, a), (y, b), (z, c), (w, d) in product(terms, repeat=4):
            if x ^ y ^ z ^ w == 0:
                phases[(a-b+c-d) % L] += 1
    moments = []
    for h in range(L):
        counts = [0]*L
        for power, mult in phases.items():
            counts[h*power % L] += mult
        expected = (6 + (4*h % L == 0))*L**2 - 6*L
        assert reduced_roots(counts) == [expected, 0, 0, 0]
        moments.append(Fraction(expected, L**4))
    return moments


def flat_fidelity_bound(L, bits, excess):
    # In a flat of size s there are only s-1 nonzero XORs. Excess
    # multiplicities bound how many more occupied pairs can fit in it.
    # Stabilizers have constant modulus on their affine support.
    bounds = []
    for dim in range(bits+1):
        s = 1 << dim
        occupied = min(s, L, (1 + isqrt(1+8*(s-1+excess)))//2)
        bounds.append(Fraction(occupied**2, L*s))
    return max(bounds)


def one_plane_extent(labels, plane, bits):
    """Match a dual extent witness to a positive-transcript decomposition."""
    L = len(labels)
    subset = [x for x in labels if x != plane[0]]
    hist, _ = xor_certificate(subset, bits)
    assert hist == {1: (L-1)*(L-2)//2}
    F = flat_fidelity_bound(L-1, bits, 0)
    assert F == Fraction(9, 4*(L-1))
    # The normalized restricted state with matching phases has squared
    # overlap (L-1)/L with the full state. Scaling it by 1/sqrt(F) gives
    # a feasible dual witness for all h, including the positive transcript.
    lower = Fraction(L-1, L)/F

    # For h=0, use the uniform plane with coefficient 6. On the remaining
    # points use cyclic triples, each represented by two unit plane states
    # with coefficient 1. The second has phase (-1)^(uv) in coordinates
    # taking x,y,z to 00,01,10, so only the fourth amplitude cancels.
    # Accumulate twice the amplitudes. Divide coefficients by 3 sqrt(L)
    # afterwards to normalize the target.
    twice = Counter({x: 6 for x in plane})
    rest = [x for x in labels if x not in plane]
    cyclic = rest + rest[:2]
    cost = 6
    for i in range(len(rest)):
        x, y, z = cyclic[i:i+3]
        fourth = x ^ y ^ z
        for sign in (1, -1):
            twice.update((x, y, z))
            twice[fourth] += sign
            cost += 1
    assert twice == Counter({x: 6 for x in labels})
    assert Fraction(cost**2, 9*L) == lower < Fraction(4*L, 9)
    return lower


def stabilizer_check():
    print("Stabilizer fidelity, extent and Pauli fourth moment")
    for p, q, factors, j, expected in BENCHMARKS:
        N, L = p*q, 1 << j
        r = certified_order(p, q, factors)
        assert r//gcd(r, 1 << (2*N.bit_length()-j)) >= L
        labels = prefix(N, j)
        hist, repeats = xor_certificate(labels, N.bit_length())
        assert hist == expected and sum(k*v for k, v in hist.items()) == L*(L-1)//2
        excess = sum((k-1)*v for k, v in hist.items())
        upper = flat_fidelity_bound(L, N.bit_length(), excess)
        # On each pair (e,e+L/2) the relative phase is (-1)^h. The L/2
        # normalized stabilizer lines each have coefficient sqrt(2/L),
        # so the squared l1 cost is L/2. Duality gives extent >= 1/F.
        for h in range(L):
            assert h*(L//2) % L == (h % 2)*(L//2)
        print(f"  {N.bit_length()} bits, j={j}, XOR multiplicities {dict(sorted(hist.items()))}")
        if repeats:
            support = set(labels)
            plane = [i for i, x in enumerate(labels)
                     if any(x ^ d in support for d in repeats)]
            assert plane == [138, 214, 355, 505]
            a, b, c, d = (labels[i] for i in plane)
            assert a ^ b ^ c == d and upper == Fraction(4, L)
            extent = one_plane_extent(labels, (a, b, c, d), N.bit_length())
            print(f"    Exponents {plane} span a full plane with F(h=0)={upper}.")
            print(f"    All h have F <= {upper} and {extent} <= extent <= {L//2}.")
            print(f"    At h=0 the extent equals {extent} < 4L/9.")
        else:
            a, b, c = (labels[i] for i in (0, L//4, L//2))
            assert a ^ b ^ c not in labels and upper == Fraction(9, 4*L)
            # Independent affine coordinates at b,c allow two independent
            # powers of i. They match the three occupied phases for every h.
            assert all(h*e % (L//4) == 0 for h in range(L) for e in (L//4, L//2))
            print(f"    All h have F={upper} and {1/upper} <= extent <= {L//2}.")
        moments = pauli_fourth_check(N)
        print(f"    At j=3, 2^(-M2) equals {moments[0]} for even h and {moments[1]} for odd h.")


def real_path_mass_check(Q, r, lags, C):
    """Enclose the absolute-cosine mass on the complete reachable phase grid."""
    # |cos(2 pi d r y/Q)| = |cos(pi d s/n)|, where s runs through Z/n.
    # Reflection identifies s with -s. Each table entry is bounded above
    # by one, which gives C as the exact upper bound attained at s=0.
    n = (Q//2)//gcd(Q//2, r)
    scale = 10**18
    lower = [cos_endpoint(n//2, min(i, n-i), scale)[0] for i in range(n)]
    assert min(lower) == 0 and max(lower) == lower[0] == scale
    positive_lags = list(enumerate(lags[1:], 1))
    for s in range(n//2+1):
        mass = Q*scale + 2*sum(v*lower[(d*s) % n] for d, v in positive_lags)
        assert 2*mass >= C*scale


def path_check():
    print("\nFourier path sign cost and sign-quenched weak sampling")
    for N, r in ((55, 20), (253, 110)):
        Q = 1 << (2*N.bit_length())
        K, t = divmod(Q, r)
        C = (r-t)*K*K + t*(K+1)**2
        work, sizes = 1, Counter()
        for _ in range(Q):
            sizes[work] += 1
            work = 2*work % N
        fibers = Counter(sizes.values())
        assert fibers == {K: r-t, K+1: t}
        assert sum(n*n for n in sizes.values()) == C
        # Verify the entire Laurent polynomial of the path sum. At positive
        # lag d (in orbit steps), |D_n|^2 contributes max(n-d,0) pairs.
        lags = [sum(mult*max(n-d, 0) for n, mult in fibers.items())
                for d in range(K+1)]
        assert lags == [Q-d*r for d in range(K+1)]
        assert lags[0] + 2*sum(lags[1:]) == C
        # Twice the cos^2 path mass is C + sum_n mult |D_n(z^2)|^2
        # coefficient by coefficient, by 2 cos^2(v) = 1 + cos(2v).
        # Thus C/2 <= sum_paths |cos(v)| <= C at *every* bin.
        real_path_mass_check(Q, r, lags, C)
        # At z=-1 both absolute masses are C. Check the signed sum exactly.
        at_minus_one = Q + 2*sum((-1)**d*v for d, v in enumerate(lags) if d)
        assert at_minus_one == (r-t)*(K % 2) + t*((K+1) % 2) > 0
        print(f"  N={N}, Q={Q}, C={C}. Every bin satisfies C/2 <= A_R(y) <= C.")
        print(f"    Both sign costs at z=-1 equal {Fraction(C, at_minus_one)}.")

    # The absolute complex paths are uniform. In a B-bin neighborhood of
    # the r peaks they put at most r(2B+1)/Q mass. The ideal tail is at
    # most 1/[2(B-1)] by the inverse-square eigenphase tail. Absolute real
    # weights have per-bin probability <=2/Q by the two mass bounds above.
    limits = ("1.017e-5", "7.391e-8", "2.660e-10")
    for (p, q, factors, _, _), limit in zip(BENCHMARKS, limits):
        r, Q = prod(factors), 1 << (2*(p*q).bit_length())
        B = 1 + isqrt(Q//(4*r))
        tail, uniform = Fraction(1, 2*(B-1)), Fraction(r*(2*B+1), Q)
        assert tail + uniform < Fraction(limit)
        print(f"  At {(p*q).bit_length()} bits, B={B} gives TV(complex) > 1 - {limit}.")
        print(f"    The real-proposal deficit bound rounds to {float(tail+2*uniform):.8g}.")


def realignment_check():
    """Use rows (high input bit, low output bit), columns (x',y').

    Product input/output basis changes preserve realignment singular values.
    Nonnegative unitaries are permutations (orthogonal nonnegative rows
    have disjoint supports), so distinct fourth moments exclude such bases.
    """
    print("\nProduct-basis obstruction for the coherent QFT")
    histogram = Counter()
    for perm in permutations(range(4)):
        rows = [[0]*4 for _ in range(4)]
        for x, y in enumerate(perm):
            rows[2*(x//2) + y % 2][2*(x % 2) + y//2] = 1
        moment = sum(sum(a*b for a, b in zip(u, v))**2 for u in rows for v in rows)
        histogram[moment] += 1
    assert set(histogram) == {4, 8, 16} and sum(histogram.values()) == 24
    print(f"  S4 permutation counts by fourth moment are {dict(sorted(histogram.items()))}.")
    for m in (2, 3, 4):
        n, M = 1 << m, 1 << (m-1)
        # Store exponents of the unnormalized Fourier matrix. Its fourth
        # moment has common denominator n^2. All products are cyclotomic.
        rows = [[(M*s+x)*(2*y+t) % n for x in range(M) for y in range(M)]
                for s, t in product(range(2), repeat=2)]
        coeff = [0]*n
        for row in rows:
            for other in rows:
                gram = Counter((a-b) % n for a, b in zip(row, other))
                for a, u in gram.items():
                    for b, v in gram.items():
                        coeff[(a-b) % n] += u*v
        moment = reduced_roots(coeff)
        if m == 2:
            assert moment == [12*n*n, 0] and 12 not in histogram
        else:
            assert any(moment[1:])
        # (moment - 2 M^2)(2-z-z^-1) = 8, since z=exp(pi i/M).
        coeff[0] -= n*n*2*M*M
        check = [2*c-coeff[i-1]-coeff[(i+1) % n] for i, c in enumerate(coeff)]
        assert reduced_roots(check) == [8*n*n] + [0]*(M-1)
        value = "12" if m == 2 else "nonintegral"
        print(f"  At m={m}, the fourth moment 2 M^2 + 2 csc^2(pi/(2M)) is {value}.")


def clock_check():
    print("\nBinary clock and the native controlled multiplier")
    # P selects |0...0>. Its amplitude is 1 (honest) or 0 (fake)
    # outside the plateau, and 1/sqrt(2) in either GHZ state on it.
    # Store twice each projected amplitude as a + b sqrt(2).
    times = 128
    honest = [(0, 1) if 56 <= t <= 71 else (2, 0) for t in range(times)]
    fake = [(0, 1) if 56 <= t <= 71 else (0, 0) for t in range(times)]
    rational = radical = 0
    for t in range(times):
        a, b = (fake if t >= 64 else honest)[t]
        u, v = honest[t]
        w, z = honest[t ^ 64]
        # F^dagger F = 2(I-X_MSB)P. Each off-diagonal crosses the
        # selector, hence its block of B comes from the honest history.
        rational += a*a + 2*b*b - u*w - 2*v*z
        radical += 2*a*b - u*z - v*w
    assert (Fraction(rational, 2*times), Fraction(radical, 2*times)) == (
        Fraction(-1, 2), Fraction(-1, 4))
    print("  The contiguous splice gives tr(B F†F) = -1/2 - sqrt(2)/4 < 0.")
    for k in (1, 2, 3):
        last = (1 << (4*k+1)) - 1
        # Low bits can be chosen equal. These high-block distances are
        # therefore the exact minima even after adding arbitrary low bits.
        first_to_fake = min(h.bit_count() for h in range(last+1) if h.bit_count() > 2*k)
        last_to_honest = min((last ^ h).bit_count() for h in range(last+1)
                             if h.bit_count() <= 2*k)
        assert first_to_fake == last_to_honest == 2*k+1
        print(f"  At k={k}, the first-to-fake and last-to-honest minima "
              f"are {first_to_fake} and {last_to_honest}.")

    p, q, *_ = BENCHMARKS[-1]
    N = p*q
    b = pow(2, 1 << (2*N.bit_length()-1), N)
    assert b == 4873834825547828201
    for ctrl, x in ((0, 1), (1, b)):
        work = x*pow(b, -1, N) % N if ctrl else x       # C_b^dagger
        ctrl_out = ctrl ^ 1                               # X_ctrl
        work = work*b % N if ctrl_out else work          # C_b
        assert (ctrl_out, work) == ((1, b) if ctrl == 0 else (0, 1))
    print(f"  D = C_b X_ctrl C_b† exchanges |0,1> and |1,{b}> at 64 bits.")


def dedekind_integer(u, n):
    """12 n s(u,n), using reciprocity and Euclidean reduction."""
    if n == 1:
        return 0
    u %= n
    quotient, rem = divmod(u*u+n*n+1-3*u*n - n*dedekind_integer(n, u), u)
    assert rem == 0
    return quotient


def dedekind_check():
    print("\nDedekind congruence and base-two short-window gcds")
    for N in (55, 253, 893, 2773):
        values = {u: dedekind_integer(u, N) for u in range(1, N) if gcd(u, N) == 1}
        assert all((D-u-pow(u, -1, N)) % N == 0 for u, D in values.items())
        # Anchor the normalization independently with the sawtooth definition.
        for u in (1, 2, N-1):
            assert N*values[u] == 3*sum((2*i-N)*(2*(u*i % N)-N) for i in range(1, N))
        powers = [pow(2, x, N) for x in range(1, 33)]
        for u, v in combinations(powers, 2):
            assert gcd(values[u]-values[v], N) == gcd((u-v)*(u*v-1), N)
        print(f"  All {len(values)} units and all 496 exponent pairs passed at N={N}.")


def difference_counts(mask, Q):
    cube = [x for x in range(Q) if x & mask == x]
    return Counter((x-y) % Q for x in cube for y in cube)


def return_pair_sq_le_diagonal(Q):
    """Check the Fejér folding bound for every order up to Q (larger r are empty).

    With a_h = w_h A(hr), the inner squared sum at d is bounded by
    sum_e A(e)^2 B(d-e)^2 = 1 if sum_{hr=e} w_h^2 <= 1.
    The only possible representatives are e and e-Q for 0 < e < Q.
    Their weights add to one when both occur, so their squares sum to <= 1.
    Multiplication by a_h^2 and summation gives the asserted diagonal.
    """
    for r in range(1, Q+1):
        H = (Q-1)//r
        folded = Counter()
        for h in range(-H, H+1):
            if h:
                folded[h*r % Q] += (Q-abs(h)*r)**2
        assert all(w <= Q*Q for w in folded.values())
        if r == 1:
            assert all(folded[d] == (Q-d)**2+d*d for d in range(1, Q))


def primitive_slope_off_le_diagonal(H):
    """Check the coefficientwise AM-GM bound on every primitive signed ray.

    For h=gu, l=gv, 2 a_h a_l B((h-l)r) <= a_h^2+a_l^2.
    Each index occurs at most once in each column. Thus summing costs at
    most twice the diagonal before dividing by two. Smaller H truncate rays.
    """
    rays = defaultdict(list)
    indices = [h for h in range(-H, H+1) if h]
    for h in indices:
        for l in indices:
            if h != l:
                g = gcd(h, l)
                rays[h//g, l//g].append((h, l))
    for (u, v), pairs in rays.items():
        assert gcd(u, v) == 1
        assert len(pairs) == H//max(abs(u), abs(v))
        rows, cols = zip(*pairs)
        assert len(set(rows)) == len(set(cols)) == len(pairs)


def pair_kernel_check():
    print("\nComplementary digit kernels and unwrapped returns")
    tested = 0
    for m in range(2, 8):
        Q = 1 << m
        counts = [difference_counts(mask, Q) for mask in range(Q)]
        for mask, fixed in enumerate(counts):
            free = counts[Q-1-mask]
            nx, ny = free[0], fixed[0]
            assert nx*ny == Q and ny == 1 << mask.bit_count()
            assert sum(free.values()) == nx**2 and sum(fixed.values()) == ny**2
            # A^2 and B^2 are the Fourier transforms of these normalized
            # difference counts. Their convolution has Fourier coefficients
            # Q*free[s]*fixed[s]/(nx*ny)^2. Only the constant survives.
            assert free.keys() & fixed.keys() == {0}
            assert Q*free[0]*fixed[0] == (nx*ny)**2
            # Summing that constant against A(d)^2 gives Q*free[0]/nx^2.
            assert Q*free[0] == (1 << mask.bit_count())*nx**2
            tested += 1
        return_pair_sq_le_diagonal(Q)
    primitive_slope_off_le_diagonal((1 << 7)-1)
    assert tested == 252
    print(f"  All {tested} masks give convolution 1 at every d and double sum 2^k.")
    print("  return_pair_sq_le_diagonal and primitive_slope_off_le_diagonal passed.")


@lru_cache(None)
def cos_endpoint(b, i, scale):
    """Enclose scale*cos(pi*i/(2b)) with dyadic half angles, 0 <= i <= b."""
    if b == 1:
        return (scale, scale) if i == 0 else (0, 0)
    if i % 2 == 0:
        return cos_endpoint(b//2, i//2, scale)
    lo, hi = cos_endpoint(b//2, min(i, b-i), scale)
    if 2*i > b:
        lo, hi = -hi, -lo
    return isqrt(scale*(scale+lo)//2), isqrt(scale*(scale+hi)//2)+1


def physical_fejer_check():
    """Lower-bound the marginal masses before squaring on the physical grid."""
    m, R, fixed = 14, 64, (5, 6, 12, 13)
    Q, scale = 1 << m, 10**26
    indices = [sum(((y >> bit) & 1) << i for i, bit in enumerate(fixed)) for y in range(Q)]
    # 2 sin^2(pi d/Q) = 1 - cos(2 pi d/Q). The common factor 2 cancels.
    s_lo, s_hi = [], []
    for d in range(Q):
        i = min(d, Q-d)
        lo, hi = cos_endpoint(Q//4, min(i, Q//2-i), scale)
        if i > Q//4:
            lo, hi = -hi, -lo
        s_lo.append(max(0, scale-hi))
        s_hi.append(scale-lo)
    orders = range(R+1, 2*R, 2)
    chi = Fraction()
    diagonal = Fraction()
    for r in orders:
        K, t = divmod(Q, r)
        mass = [0]*(1 << len(fixed))
        for y, index in enumerate(indices):
            d = r*y % Q
            if d == 0:
                num, den = (r-t)*K**2+t*(K+1)**2, Q**2
            else:
                # K*r = Q-t, (K+1)*r = Q+r-t. Both fiber lengths enter.
                num = (r-t)*s_lo[t*y % Q] + t*s_lo[(r-t)*y % Q]
                den = Q**2*s_hi[d]
            mass[index] += scale*num//den
        assert 0 < sum(mass) <= scale
        chi += Fraction(len(mass)*sum(x*x for x in mass), scale**2) - 1
        diagonal += Fraction(len(mass)-1, r)  # each latent peak has collision mass <= 1
    chi /= len(orders)
    diagonal /= len(orders)
    assert len(orders) == 32 and chi > Fraction("0.19247686")
    assert diagonal < Fraction("0.16244922") and chi-diagonal > Fraction("0.03002764")
    print("  At m=14, R=64, F={5,6,12,13}, the 32 odd orders give mean chi^2 > 0.19247686.")
    print("    The mean physical diagonal is < 0.16244922 and off-diagonal is > 0.03002764.")


SCALE = 10**9


def transfer_certificate(bins, num, den, tau=0, word="0", rounds=60, lower_seed=False):
    """Enclose the radius by a positive vector on symmetric constant bins.

    Letter 0 applies the two weighted inverse branches, letter 1 their
    unweighted sum D. Weights are max(tau/SCALE, |cos|)^(num/den).
    Reflection folds the second child onto the first half-grid. Child bins
    are exact, and monotonicity gives weight bounds at the two endpoints.
    Outward rounding after every letter preserves the composed inequalities.
    Iteration bounds the continuous partition sums off the dyadic grid.
    Continuity extends the same uniform growth bounds to dyadic endpoints.
    """
    S = SCALE
    left, right = S**max(num-den, 0), S**max(den-num, 0)

    def power_ceiling(x):
        target = x**num * right
        w = int(S*(x/S)**(num/den))
        while w**den * left < target:
            w += 1
        while w and (w-1)**den * left >= target:
            w -= 1
        return w

    endpoints = [cos_endpoint(bins, i, S) for i in range(bins+1)]
    hi = [max(tau, c) for _, c in endpoints[:-1]]
    lo = [max(tau, c) for c, _ in endpoints[1:]]
    if num != den:
        hi = [power_ceiling(x) for x in hi]
        lo = [max(0, power_ceiling(x)-1) for x in lo]
    half = bins//2
    hi_pairs = list(zip(hi[:half], reversed(hi[half:])))
    lo_pairs = list(zip(lo[:half], reversed(lo[half:])))

    def apply(v, upper):
        weights, pad = (hi_pairs, S-1) if upper else (lo_pairs, 0)
        for letter in word:
            if letter == "1":
                v = [v[i//2]+v[(bins-1-i)//2] for i in range(half)]
            else:
                v = [(a*v[i//2]+b*v[(bins-1-i)//2]+pad)//S
                     for i, (a, b) in enumerate(weights)]
        return v

    v = [S]*half
    for _ in range(rounds):
        w = apply(v, not lower_seed)
        v = [x*S//w[0] for x in w]
    assert min(v) > 0
    low = min(x*S//y for x, y in zip(apply(v, False), v))
    high = max((x*S+y-1)//y for x, y in zip(apply(v, True), v))
    return low, high


def log2_lower(x):
    """Dyadic lower bound on log2 of a positive Fraction, including x < 1.

    Range-reduce into [1,2). Squaring and removing powers of two extracts
    log digits. Rounding the mantissa down and dropping the final positive
    residual both give lower bounds. -log2_lower(1/x) gives an upper bound.
    """
    n, d = x.numerator, x.denominator
    exponent = n.bit_length() - d.bit_length()
    n <<= max(0, -exponent)
    d <<= max(0, exponent)
    if n < d:
        n *= 2
        exponent -= 1
    assert d <= n < 2*d
    unit = 1 << 80
    mantissa = n*unit//d
    digits = exponent
    for _ in range(40):
        mantissa = mantissa**2//unit
        bit = int(mantissa >= 2*unit)
        mantissa >>= bit
        digits = 2*digits + bit
    return Fraction(digits, 1 << 40)


def order_one_check():
    """At r=1 the two Fejér representatives fold to total weight one.

    In the unsigned pair sum replace B by B^2 <= B. The Fourier coefficients
    of B^2 are fixed-digit difference probabilities, all nonnegative. Its
    constant coefficient 2^-k alone gives 2^-k (Z-1)^2, Z=sum_d A(d).
    Removing the diagonal costs at most sum_d A(d)^2=2^k. The positive
    transfer subeigenvector gives Z >= const * lambda^t for m=7t. Each
    trailing free bit preserves Z (only even frequencies survive).
    A uniform unit has order one with probability 1/phi(N) >= 2^(-m/2).
    """
    low, _ = transfer_certificate(1024, 1, 1, word="0000001", rounds=8, lower_seed=True)
    assert low == 4849801948 and low**4 > 2**9 * 10**36
    # After averaging, the leading exponential rate is
    # (2 log2(lambda)-1)/7 - 1/2. The subtracted diagonal is smaller.
    rate = (2*log2_lower(Fraction(low, SCALE))-1)/7 - Fraction(1, 2)
    assert rate > Fraction("0.00797")
    print("  At order one and density 1/7, 1024 bins give r_sp(D A_1^6) >= 4.849801948.")
    print("    4849801948^4 > 2^9 * 10^36. The unsigned semiprime mean exponent exceeds 0.00797.")


def compact_squared_check():
    """A linear interpolant through 32 bins (17 integers by reflection).

    On each smooth piece a clipped squared weight has |w'| <= pi/2
    and w'' >= -pi^2/2. Each child interpolant has slope at most Lip(v)/2.
    The sum of the two products therefore has second derivative bounded
    below by -(10 max(v) + 4 Lip(v)). At a clipping point the derivative
    jumps upwards since v>0. Within a parent bin each child is linear.
    Hence the image exceeds its endpoint chord by at most curvature/(8B^2).
    The proposed right-hand side lambda*v is linear on that same bin.
    """
    bins, tau = 32, 483_000_000
    v = (1000, 997, 989, 976, 959, 937, 911, 881, 848,
         812, 774, 754, 743, 735, 730, 726, 725)
    lam = Fraction(1173, 1000)
    weights = [max(tau, cos_endpoint(bins, i, SCALE)[1])**2 for i in range(bins+1)]
    twice_child = [v[i//2]+v[(i+1)//2] for i in range(bins+1)]
    lip = bins*max(abs(x-y) for x, y in zip(v, v[1:]))
    pad = Fraction(10*max(v)+4*lip, 8*bins**2)
    for i, x in enumerate(v):
        j = bins-i
        image = Fraction(weights[i]*twice_child[i]+weights[j]*twice_child[j], 2*SCALE**2)
        assert image + pad <= lam*x
    assert lam**4 < 4*Fraction(tau, SCALE)  # lambda*tau^(-2/8) < sqrt(2)
    print(f"  On 32 bins, 17 integer vertices give lambda <= {lam} and squared threshold > 1/8.")


def pointwise_threshold_cap():
    """Certify rho_0 <= .0824 using the variational formula for z_1.

    G(s)=log2(radius)-rho*s-1/2, s=log2(tau), is convex: clipped
    partition sums are log-convex. The trimmed-product pressure formula
    gives z_1(rho)-1/2=inf G. Four equally spaced s nodes permit a
    rational extrapolation of the secants, including both exterior rays.
    """
    rho = Fraction("0.0824")
    taus = [Fraction(103, 1000)*Fraction(53, 50)**i for i in range(4)]
    lo, hi = [], []
    for tau in taus:
        scaled = tau*SCALE
        assert scaled.denominator == 1
        a, b = transfer_certificate(32768, 1, 1, int(scaled), rounds=35)
        lo.append(log2_lower(Fraction(a, SCALE)) + rho*log2_lower(1/tau) - Fraction(1, 2))
        hi.append(-log2_lower(Fraction(SCALE, b)) - rho*log2_lower(tau) - Fraction(1, 2))
    # G decreases from node 0 to 1 and increases from 2 to 3. Thus its
    # exterior values exceed the end values. On [0,2] extend secant (2,3)
    # left by at most two steps. On [1,3] extend (0,1) right by at most two.
    assert lo[0] > hi[1] and lo[3] > hi[2] and min(lo) > 0
    assert 3*lo[2]-2*hi[3] > 0 and 3*lo[1]-2*hi[0] > 0
    return rho


def transfer_check():
    print("\nTransfer operators for unsigned returns and separate maxima")
    order_one_check()
    tau = Fraction("0.483")
    lo, hi = transfer_certificate(16384, 2, 1, int(tau*SCALE))
    assert (lo, hi) == (1169188021, 1169413719)
    rho = Fraction("0.13059")
    # z_t(rho) <= log2(lambda) - t*rho*log2(tau).
    bound = -log2_lower(Fraction(SCALE, hi)) - 2*rho*log2_lower(tau)
    assert bound < Fraction(1, 2)
    print("  At tau=0.483, 16384 bins give 1.169188021 <= squared radius <= 1.169413719.")
    print("    z_2(0.13059) < 1/2 gives a strict simultaneous diagonal bound.")
    compact_squared_check()

    cap = pointwise_threshold_cap()
    t, tau = Fraction(19, 20), Fraction("0.107")
    _, hi = transfer_certificate(16384, t.numerator, t.denominator, int(tau*SCALE))
    assert hi == 1199450138
    f_right = -log2_lower(Fraction(SCALE, hi))/t - cap*log2_lower(tau)
    assert f_right < Fraction("0.542")
    # At the pointwise threshold f(1)=1/2. Norm interpolation makes
    # f(x)=x*z_(1/x)(rho_0) convex even for x>1 (Hölder on positive sums).
    # Its secant to x=20/19 bounds f from below throughout [1/2,1].
    slope = (Fraction("0.542")-Fraction(1, 2))/(1/t-1)
    assert slope == Fraction("0.798") and 1-cap-slope > 0
    # For k~rho_0*m, all multiples of 2^k have k unit cosine factors,
    # giving z_q(1-rho_0) >= 1-rho_0. With x=1/p, 1/q=2(1-x),
    # the Young exponent 2 f(x)+(1/q) z_q(1-rho_0)-1 is bounded below.
    print("  At t=19/20 and tau=0.107, radius <= 1.199450138 gives f(20/19) < 0.542.")
    print("    E_p >= 2(1-1/p)(1-rho_0-0.798) > 0 for 1 < p <= 2."
          " E_1=0 at z_1(rho_0)=1/2.")


def check():
    stabilizer_check()
    path_check()
    realignment_check()
    clock_check()
    dedekind_check()
    pair_kernel_check()
    physical_fejer_check()
    transfer_check()
    print("\nAll assertions passed.")


if __name__ == "__main__":
    check()
