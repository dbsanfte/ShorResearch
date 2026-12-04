"""Reproduce six white-box order-finding experiments with the standard library.

Circuit grids have 2*bit_length(N) phase bits. The hybrid sums use the
smallest power of two Q >= N^2. The large Griffiths–Niu Schmidt ranks
use round 16. The midpoint stabilizer lower bounds use certified
orders and the degree of a cyclotomic field, even when the state is too large
to enumerate. Branch amplitudes share an explicit power-of-two denominator.

The unary-clock experiment compares a moment submatrix with an integer Gram
matrix. The uniform-output experiment uses the separate repetition-encoded
compilation. The dual decoder is given synthetic noisy coordinates. Its prime
certificates and the secret numerator belong only to the test fixture.

Schmidt ranks, Pauli norms, primality, moment entries, fourth moments and
transfer inequalities use exact arithmetic. Fourier probabilities and the
finite Young norm comparisons use floating point. Run with python3.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import cos, fsum, gcd, isqrt, pi, prod, sin, tau


# Prime factors of N and the complete prime factorization of ord_N(2).
INSTANCES = (
    (5, 11, {2: 2, 5: 1}),
    (11, 23, {2: 1, 5: 1, 11: 1}),
    (19, 47, {2: 1, 3: 2, 23: 1}),
    (47, 59, {2: 1, 23: 1, 29: 1}),
    (48523, 58909, {2: 2, 3: 1, 4909: 1, 8087: 1}),
    (13780843, 15699623, {2: 1, 3: 1, 2296807: 1, 7849811: 1}),
    (3023889371, 3980973629, {2: 2, 5: 1, 302388937: 1, 995243407: 1}),
)


def trial_prime(n):
    return n == 2 or (n > 2 and n % 2 and
                      all(n % d for d in range(3, isqrt(n) + 1, 2)))


def gn_branch(N, a, j, h):
    """Return {work: {power: integer}} for the joint (unnormalized) branch.

    Read each transcript low bit first. Its amplitude at work w is the given
    polynomial in X = exp(-2 pi i / 2^j), divided by 2^j. Reduction modulo
    X^(2^(j-1)) + 1 is exact, including collisions and zero amplitudes.
    """
    if N < 3 or gcd(N, a) != 1 or not 0 <= j <= 2 * N.bit_length():
        raise ValueError("expected a unit base and a round in the phase register")
    length = 1 << j
    if not 0 <= h < length:
        raise ValueError("transcript outside this round")
    if j == 0:
        return {1: {0: 1}}
    degree = length // 2
    b = pow(a, 1 << (2 * N.bit_length() - j), N)
    work, power = 1, 0
    branch = {}
    for _ in range(length):
        terms = branch.setdefault(work, {})
        e = power % degree
        terms[e] = terms.get(e, 0) + (1 if power < degree else -1)
        if not terms[e]:
            del terms[e]
        work = work * b % N
        power = (power + h) % length
    return {work: terms for work, terms in branch.items() if terms}


def minor(a, b, c, d, degree):
    """a*b - c*d in Z[X]/(X^degree + 1), for a power-of-two conductor."""
    result = Counter()
    for left, right, sign in ((a, b, 1), (c, d, -1)):
        for i, u in left.items():
            for j, v in right.items():
                e = i + j
                result[e % degree] += (sign if e < degree else -sign) * u * v
    return {e: x for e, x in result.items() if x}


def cut_rank(branch, mask, j):
    """Exact Schmidt rank and isolated-edge count across mask | complement."""
    rows, cols = defaultdict(dict), defaultdict(set)
    for work, coeff in branch.items():
        u, v = work & mask, work & ~mask
        rows[u][v] = coeff
        cols[v].add(u)
    isolated = sum(len(row) == 1 and len(cols[next(iter(row))]) == 1
                   for row in rows.values())
    leaves = [(False, u) for u in rows if len(rows[u]) == 1]
    leaves.extend((True, v) for v in cols if len(cols[v]) == 1)
    rank = 0
    while leaves:
        column, key = leaves.pop()
        neighbors = (cols if column else rows).get(key, ())
        if len(neighbors) != 1:
            continue
        other = next(iter(neighbors))
        u, v = (other, key) if column else (key, other)
        for c in rows.pop(u):
            cols[c].remove(u)
            if len(cols[c]) == 1:
                leaves.append((True, c))
        for r in cols.pop(v):
            del rows[r][v]
            if len(rows[r]) == 1:
                leaves.append((False, r))
        rank += 1

    # Only small cyclic cores survive in this suite. Multiplying a row by a
    # nonzero pivot preserves rank over the cyclotomic field of fractions.
    core = [row for row in rows.values() if row]
    degree = 1 << max(0, j - 1)
    while core:
        core.sort(key=len, reverse=True)
        pivot = core.pop()
        col, lead = next(iter(pivot.items()))
        rest = []
        for row in core:
            if col in row:
                coeff = row[col]
                row = {v: minor(lead, row.get(v, {}), coeff, pivot.get(v, {}), degree)
                       for v in row.keys() | pivot.keys() if v != col}
                row = {v: x for v, x in row.items() if x}
            if row:
                rest.append(row)
        core = rest
        rank += 1
    return rank, isolated


def entanglement_check():
    print("Griffiths–Niu branches on balanced work cuts")
    standard = [(4, 4, 4), (4, 8, 14), (13, 17, 24), (23, 31, 39)]
    ranges = [((3, 5), (3, 5)), ((8, 11), (8, 11)),
              ((15, 21), (15, 21)), ((27, 38), (27, 38))]
    large = [(31646, 5405), (65264, 64990), (65534, 65532)]
    bounds = [1, 4, 8, 16, 16384, 4194304, 1073741824]
    for i, (p, q, factors) in enumerate(INSTANCES):
        N = p * q
        n = N.bit_length()
        assert p != q and abs(p.bit_length() - q.bit_length()) <= 1
        assert all(trial_prime(v) for v in (p, q, *factors))
        r = prod(ell ** e for ell, e in factors.items())
        assert pow(2, r, N) == 1 and all(pow(2, r // ell, N) != 1 for ell in factors)
        mid = n // 2
        mask = (1 << mid) - 1
        j = min(mid, 16)
        branch = gn_branch(N, 2, j, 0)
        rank, edges = cut_rank(branch, mask, j)
        if i < 4:
            ranks = tuple(cut_rank(gn_branch(N, 2, t, 0), mask, t)[0]
                          for t in (mid - 1, mid, mid + 1))
            assert ranks == standard[i]
            # Complementary cuts have the same rank. Keep the side with bit 0.
            masks = [1 + sum(1 << b for b in bits)
                     for bits in combinations(range(1, n), mid - 1)]
            assert edges == (3, 1, 4, 7)[i]
            # Odd powers of X act by field automorphisms. One representative
            # per 2-adic valuation therefore covers every transcript's ranks.
            extrema = []
            for h in [0] + [1 << e for e in range(mid)]:
                state = branch if h == 0 else gn_branch(N, 2, mid, h)
                cuts = [cut_rank(state, m, mid)[0] for m in masks]
                extrema.append((min(cuts), max(cuts)))
                if h in (0, 1):
                    assert cut_rank(state, mask, mid)[0] == rank
            all_cuts = (min(lo for lo, hi in extrema), max(hi for lo, hi in extrema))
            assert tuple(extrema[:2]) == ranges[i]
            assert all_cuts == ((2, 5), (8, 11), (15, 21), (27, 38))[i]
            print(f"  N={N}, standard ranks j={mid-1}..{mid+1}: {ranks}; "
                  f"midpoint balanced ranges h=0,1: {extrema[:2]}, all h: {all_cuts}")
        else:
            assert len(branch) == 65536 and (rank, edges) == large[i-4]

        # On a collision-free odd transcript the coordinates include every
        # power of a primitive root. Their Q(i)-span has degree phi(2^t)/2.
        # Each stabilizer contributes at most one scalar to that span.
        t = mid
        orbit = r // gcd(r, 1 << (2*n - t))
        if N == 55:
            assert orbit == 5 < 1 << t and len(branch) == 5
            assert gn_branch(55, 2, 3, 1)[1] == {0: 1, 1: -1}
            t -= 1
            orbit = r // gcd(r, 1 << (2*n - t))
        assert t >= 2 and (1 << t) <= orbit
        bound = (1 << (t-1)) // 2
        assert bound == bounds[i]
        if i < 4:
            # X^bound=-i, so the monomials grouped modulo bound form
            # independent Q(i) basis directions. Check the actual coordinates.
            odd = gn_branch(N, 2, t, 1)
            assert len(odd) == 1 << t and all(len(terms) == 1 for terms in odd.values())
            assert {next(iter(terms)) % bound for terms in odd.values()} == set(range(bound))
        print(f"  {n:2}-bit N={N}, j={j}: rank={rank:,}, isolated={edges:,}; "
              f"odd h, j={t}, orbit={orbit:,}, stabilizer rank >= {bound:,}")


def displacement_certificate(N):
    """Certify K distinct displacements for the identity-padded doubler.

    The witnesses are exactly the x with N-M <= 2x < M, M = 2^(n-1).
    The conjugated permutation sends them to M+2x. The linear part of
    x XOR (M+2x) is I+shift over F_2. Check its inverse on a basis to
    certify injectivity on the whole interval without enumerating it.
    """
    if N < 3 or N % 2 == 0:
        raise ValueError("the modular doubler requires an odd N >= 3")
    n = N.bit_length()
    D, M = 1 << n, 1 << (n-1)
    first, stop = (N-M+1)//2, M//2
    K = (D-N)//2
    assert stop-first == K
    for i in range(n):
        bit = 1 << i
        y = (bit ^ (bit << 1)) % D
        x = y
        shift = 1
        while shift < n:
            x ^= (x << shift) % D
            shift *= 2
        assert x == bit
    if K:
        assert N-M <= 2*first <= 2*(stop-1) < M
        assert N <= M+2*first <= M+2*(stop-1) < D
    if n <= 12:
        inverse = pow(2, -1, N)
        displacements = set()
        for x in range(first, stop):
            y = (2*x % N) ^ M
            z = inverse*y % N if y < N else y
            assert z == M+2*x
            displacements.add(x ^ z)
        assert len(displacements) == K
    return K


def pauli_column(N):
    """Walsh spectra of displacement indicators, with common denominator D."""
    D = 1 << N.bit_length()
    perm = [2*x % N if x < N else x for x in range(D)]
    inverse = [0]*D
    for x, y in enumerate(perm):
        inverse[y] = x
    blocks = {}
    for x, y in enumerate(perm):
        d = x ^ inverse[y ^ (D//2)]
        if d not in blocks:
            blocks[d] = [0]*D
        blocks[d][x] = 1
    mass = support = squares = 0
    for d, w in blocks.items():
        step = 1
        while step < D:
            for start in range(0, D, 2*step):
                for i in range(start, start+step):
                    w[i], w[i+step] = w[i]+w[i+step], w[i]-w[i+step]
            step *= 2
        # The Hermitian Pauli phase has modulus one. Odd phases vanish.
        assert all(not x or (d & z).bit_count() % 2 == 0 for z, x in enumerate(w))
        assert sum(map(abs, w)) >= D  # inverse Walsh at an occupied entry
        mass += sum(map(abs, w))
        support += sum(bool(x) for x in w)
        squares += sum(x*x for x in w)
    assert squares == D*D and mass*mass <= support*squares
    return Fraction(mass, D), support


def pauli_check():
    print("\nPauli column of the modular doubler, top-bit X")
    for p, q, _ in INSTANCES:
        N = p*q
        K = displacement_certificate(N)
        extra = ""
        if N in (55, 253):
            norm, support = pauli_column(N)
            assert norm >= K and support >= K*K
            assert (norm, support) == {55: (Fraction(43, 4), 272),
                                       253: (Fraction(349, 64), 512)}[N]
            extra = f", exact L1={norm}, support={support}"
        print(f"  N={N}, L1 >= {K:,}, support >= {K*K:,}{extra}")


def marginal(labels, mask, sign):
    """Twice the reduced density matrix of (|u> + sign |v>)/sqrt(2)."""
    reduced = Counter()
    for i, u in enumerate(labels):
        for j, v in enumerate(labels):
            if (u ^ v) & ~mask == 0:
                reduced[u & mask, v & mask] += 1 if i == j else sign
    return reduced


def clock_moments(labels, k):
    """Compare 50-by-50 splice moments on an identity plateau to a Gram matrix.

    A word (cx,cz,dx,dz) applies X and Z masks on the clock and data.
    Their X and Z supports are disjoint. Include both clock transitions and
    weight-k data tests. All entries below have denominator 2*(T+1).
    """
    cut = 2*k+1
    T = 2*cut+1
    clocks = [(1 << t)-1 for t in range(T+1)]
    times = {clock: t for t, clock in enumerate(clocks)}
    words = [(0, 0, 0, 0)]
    for t in range(cut-k, cut+k+1):
        words.extend([(1 << t, 0, 0, 0), (0, 1 << t, 0, 0)])
    differing = [1 << b for b in range(max(labels).bit_length())
                 if (labels[0] ^ labels[1]) & (1 << b)]
    for i in range(len(differing)):
        flip = sum(differing[(i+j) % len(differing)] for j in range(k))
        words.extend([(0, 0, flip, 0), (1 << cut, 0, flip ^ differing[i], 0)])
    for i in range(50-len(words)):
        words.append((0, 1 << cut, 0, differing[i]))
    assert len(set(words)) == len(words) == 50
    assert max((cx | cz).bit_count() + (dx | dz).bit_count()
               for cx, cz, dx, dz in words) == k

    def phase(c, d, cz, dz):
        return (-1) ** (((c & cz).bit_count() + (d & dz).bit_count()) % 2)

    # Integer columns P|history+>, indexed by the reached basis state.
    gram_columns = []
    for cx, cz, dx, dz in words:
        gram_columns.append({(c ^ cx, d ^ dx): phase(c, d, cz, dz)
                             for c in clocks for d in labels})

    crossings = 0
    for i, (cx, cz, dx, dz) in enumerate(words):
        for j, (ex, ez, fx, fz) in enumerate(words):
            moment = 0
            for t, c in enumerate(clocks):
                other = c ^ cx ^ ex
                s = times.get(other)
                if s is None:
                    continue
                late = min(t, s) > cut
                for d in labels:
                    e = d ^ dx ^ fx
                    if e in labels:
                        # Only the late-late density blocks use the minus history.
                        sign = -1 if late and d != e else 1
                        moment += sign * phase(c, d, cz, dz) * phase(other, e, ez, fz)
                        crossings += (min(t, s) <= cut < max(t, s))
            col = gram_columns[j]
            gram = sum(x * col.get(w, 0) for w, x in gram_columns[i].items())
            assert moment == gram
            if i == j:
                assert moment == 2*(T+1)
    assert crossings > 0
    return len(words)**2


def shor_bin(Q, r, y):
    """Ideal probability from the squared geometric sums of the orbit fibers."""
    count, extra = divmod(Q, r)
    step = r*y % Q
    if step == 0:
        return ((r-extra)*count**2 + extra*(count+1)**2) / Q**2

    def sine(k):
        t = k*step % Q
        return sin(pi * min(t, Q-t) / Q)

    return ((r-extra)*sine(count)**2 + extra*sine(count+1)**2) / (Q*sine(1))**2


def verified_bin(y, Q, N, good):
    """Scan the actual continued-fraction convergents of y/Q."""
    a, b = y, Q
    prev, den = 1, 0
    while b:
        digit, rem = divmod(a, b)
        prev, den = den, digit*den+prev
        if den >= N:
            break
        if den in good:
            return True
        a, b = b, rem
    return False


def splice_check():
    print("\nUnary-clock splice on the native controlled multiplier")
    for N, a, b_ref, k, distance, count_ref in (
            (253, 211, 246, 3, 8, 466), (893, 166, 766, 4, 10, 1981),
            (2773, 1459, 1790, 5, 11, 8100)):
        n = N.bit_length()
        b = pow(a, 2, N)  # choose the controlled a^(2^1) gate first
        labels = (1, (1 << n) | b)
        diff = labels[0] ^ labels[1]
        assert b == b_ref and diff.bit_count() == distance == 1+(1 ^ b).bit_count()
        assert distance > 2*k
        count = 0
        for mask in range(1 << (n+1)):
            if mask.bit_count() <= 2*k:
                assert marginal(labels, mask, 1) == marginal(labels, mask, -1)
                count += 1
        assert count == count_ref and marginal(labels, diff, 1) != marginal(labels, diff, -1)
        print(f"  N={N}, b={b}, d={distance}, level {k}: {count:,} equal marginals")
        if N == 2773:
            print(f"  {clock_moments(labels, k):,} exact splice entries equal the positive Gram matrix")

    p, q, _ = INSTANCES[-1]
    N = p*q
    b = pow(2, 1 << (2*N.bit_length()-1), N)
    assert b == 4873834825547828201 and 1+(1 ^ b).bit_count() == 37 > 6*5+2
    print(f"  64-bit highest power first: b={b}, d=37 > 6*5+2")

    print("  Factoring flag after the repetition-encoded splice (dephased phase input)")
    for N, r, count, ref in [(55, 20, 114, 0.3927449032), (253, 110, 300, 0.3537619362)]:
        Q = 1 << (2*N.bit_length())
        good = {d for d in range(2, N, 2)
                if pow(2, d, N) == 1 and 1 < gcd(pow(2, d//2, N)-1, N) < N}
        hits = [y for y in range(Q) if verified_bin(y, Q, N, good)]
        ideal = fsum(shor_bin(Q, r, y) for y in hits)
        assert len(hits) == count and abs(ideal-ref) < 5e-11
        print(f"    N={N}, ideal={ideal:.10f}, uniform fake={Fraction(len(hits), Q)}")


def unit_root(k, modulus):
    angle = tau * ((k + modulus//2) % modulus - modulus//2) / modulus
    return complex(cos(angle), sin(angle))


def orbit(N, a):
    if gcd(N, a) != 1:
        raise ValueError("orbit requires a unit")
    values = [1]
    w = a % N
    while w != 1:
        values.append(w)
        w = w*a % N
    return values


def fiber_amplitudes(work, Q, y):
    """Group exp(-2 pi i xy/Q)/Q by x mod r in the finite phase grid."""
    r = len(work)
    count, extra = divmod(Q, r)
    step = r*y % Q

    def geometric(length):
        if step == 0:
            return length
        # Use centered sine arguments even for a nearly resonant bin.
        num = (length*step + Q) % (2*Q) - Q
        return (unit_root(-(length-1)*step, 2*Q)
                * sin(pi*num/Q) / sin(pi*step/Q))

    short, long = geometric(count)/Q, geometric(count+1)/Q
    if y == Q//2:
        return [(long if t < extra else short) * (-1)**t for t in range(r)]
    return [unit_root(-t*y, Q) * (long if t < extra else short) for t in range(r)]


def character_powers(N, work, Q, y, characters):
    roots = [unit_root(c, N) for c in range(N)]
    fibers = list(zip(work, fiber_amplitudes(work, Q, y)))
    return [abs(sum(roots[c*w % N]*z for w, z in fibers))**2 for c in characters]


def fft(values):
    """Unnormalized forward transform on a power-of-two grid."""
    n = len(values)
    roots = [unit_root(-i, n) for i in range(n//2)]
    out = list(values)
    j = 0
    for i in range(1, n):
        bit = n//2
        while j & bit:
            j ^= bit
            bit //= 2
        j ^= bit
        if i < j:
            out[i], out[j] = out[j], out[i]
    size = 2
    while size <= n:
        half = size//2
        for j, w in enumerate(roots[::n//size]):
            for i in range(j, n, size):
                v = out[i+half]*w
                out[i], out[i+half] = out[i]+v, out[i]-v
        size *= 2
    return out


def hybrid_law(N, work, Q):
    """All bins of mean_c |S(c,y)|^2 via averaged finite autocorrelations.

    Expanding the square at lag d leaves Q-d pairs. The character average
    depends only on the difference of the two work residues. For a fixed
    lag modulo r those differences repeat every r steps. The imaginary part
    of the kernel cancels between c and -c.
    """
    r = len(work)
    roots = [unit_root(c, N).real for c in range(N)]
    kernel = [fsum(roots[c*w % N] for c in range(N))/N for w in range(N)]
    prefix = []
    for shift in range(r):
        partial = [0.0]
        for t, w in enumerate(work):
            delta = (work[(t+shift) % r]-w) % N
            partial.append(partial[-1]+kernel[delta])
        prefix.append(partial)
    lag = []
    for d in range(Q):
        full, tail = divmod(Q-d, r)
        row = prefix[d % r]
        lag.append(full*row[-1]+row[tail])
    cyclic = [lag[0]] + [lag[d]+lag[Q-d] for d in range(1, Q)]
    return [z.real/Q**2 for z in fft(cyclic)]


def digit_moment(N, a, B, T):
    rows = [pow(a, i, N) for i in range(B)]
    cols = [pow(a, B*t, N) for t in range(T)]
    for values in (rows, cols):
        assert all(gcd(u-v, N) == 1 for u, v in combinations(values, 2))
    exponents = [[pow(a, i+B*t, N) for t in range(T)] for i in range(B)]
    # The character average extracts the constant coefficient in Z[X]/(X^N-1).
    # For a Gram entry with frequencies f_t, its squared modulus contributes
    # one for each ordered pair with f_t == f_u mod N.
    trace = 0
    for x in exponents:
        for y in exponents:
            freq = Counter((s-t) % N for s, t in zip(x, y))
            trace += sum(v*v for v in freq.values())
    assert trace == B*T*(B+T-1)
    return trace


def dark_peak_bound(N, work, Q):
    """Integer upper bound for every unit character at the half-grid bin."""
    r = len(work)
    assert r % 2 == 0
    bins = 1 << 18

    def cosine_box(k):
        # Enclose cos(pi*k/(2N)) between adjacent dyadic quadrant endpoints.
        k %= 4*N
        k = min(k, 4*N-k)
        index, rem = divmod(min(k, 2*N-k)*bins, N)
        lo = cos_endpoint(bins, index+bool(rem))[0]
        hi = cos_endpoint(bins, index)[1]
        return (-hi, -lo) if k > N else (lo, hi)

    real = [cosine_box(4*c) for c in range(N)]
    imag = [cosine_box(4*c-N) for c in range(N)]
    width = max(hi-lo for lo, hi in real+imag)
    re, im = [lo for lo, hi in real], [lo for lo, hi in imag]
    count, rem = divmod(Q, r)
    signed = [((count+(t < rem)) * (-1)**t, w) for t, w in enumerate(work)]
    assert sum(abs(v) for v, w in signed) == Q
    # Each component of the unnormalized sum has error at most Q*width.
    worst = 0
    for c in range(N):
        if gcd(c, N) == 1:
            x = y = 0
            for v, w in signed:
                i = c*w % N
                x += v*re[i]
                y += v*im[i]
            worst = max(worst, (abs(x)+Q*width)**2 + (abs(y)+Q*width)**2)
    return Fraction(r*worst, (Q*SCALE)**2)


def hybrid_check():
    print("\nHybrid character average and finite-grid Shor law")
    for N, a in [(15, 2), (35, 2), (77, 4), (253, 4)]:
        Q = 1 << (N*N-1).bit_length()
        work = orbit(N, a)
        r = len(work)
        law = hybrid_law(N, work, Q)
        err = max(abs(p-shor_bin(Q, r, y)) for y, p in enumerate(law))
        assert err < 1e-12 and abs(fsum(law)-1) < 1e-12
        for y in (0, 1, round(Fraction(Q, r)), Q//2, Q//3, Q-1):
            direct = fsum(character_powers(N, work, Q, y, range(N)))/N
            assert abs(direct-law[y]) < 1e-12
        print(f"  N={N}, a={a}, all {Q:,} bins: max absolute error {err:.2g}")

    N, a = 2773, -4
    Q = 1 << (N*N-1).bit_length()
    work = orbit(N, a)
    r = len(work)
    powers = character_powers(N, work, Q, Q//2, range(N))
    peak = max(r*x for c, x in enumerate(powers) if gcd(c, N) == 1)
    length, rem = divmod(Q, r)
    scaled = Fraction(r*((r-rem)*length**2 + rem*(length+1)**2), Q**2)
    assert r == 1334 and scaled >= 1 and abs(r*fsum(powers)/N-scaled) < 1e-12
    upper = dark_peak_bound(N, work, Q)
    assert peak <= upper < Fraction(1, 25)
    print(f"  N={N}, a={a}, y=Q/2: max unit r|S|²={peak:.7f} "
          f"(certified < 0.04), rP={float(scaled):.9f}")
    for N, B, T in ((77, 2, 3), (253, 4, 4), (2773, 8, 7)):
        print(f"  N={N}, {B} by {T} digit split: exact mean fourth moment {digit_moment(N, 4, B, T)}")


def certified_safe_prime(k, s):
    """Two Pocklington steps for h=k*2^s+1 and the safe prime p=2h+1.

    For h, witness 3 passes Fermat and gcd(3^((h-1)/2)-1,h)=1 since
    its half power is -1. The known part 2^s exceeds sqrt(h). For p,
    witness 2 and the certified part h similarly force primality.
    """
    h = (k << s)+1
    p = 2*h+1
    assert k > 0 and s > 0 and (1 << (2*s)) > h
    assert pow(3, (h-1)//2, h) == h-1
    assert h*h > p and pow(2, p-1, p) == 1 and gcd(2**2-1, p) == 1
    return p


def decode_dual(N, B, sample):
    """Recover the reduced dual phase and factors from public data only.

    The B preimages are (x+i)/B on the circle. Rounding B*y-x selects
    the one nearest the preceding observation y, including across zero.
    The combined error in this rounding is at most (B+1)/(5B) < 1/2.
    """
    x = sample[-1] % 1
    for y in reversed(sample[:-1]):
        x = ((x + round(B*y-x))/B) % 1
    phase = x.limit_denominator(N) % 1
    d = phase.denominator
    factor = gcd(2*d+1, N)
    if not 1 < factor < N:
        total = N+1-4*d
        disc = total*total-4*N
        if disc < 0:
            return phase, None
        root = isqrt(disc)
        if root*root != disc:
            return phase, None
        factor = (total-root)//2
    if factor <= 1 or N % factor or factor >= N:
        return phase, None
    return phase, tuple(sorted((factor, N//factor)))


def dual_check():
    print("\nChosen-base dual decoder, one synthetic noisy sample per trial")
    primes = [(11, 23), (47, 59)]
    for s, k1, k2 in [(32, 1696513267, 1997162083),
                      (64, 7286463909115281337, 8577735994274942437)]:
        primes.append((certified_safe_prime(k1, s), certified_safe_prime(k2, s)))
    for bits, (p, q) in zip((8, 12, 128, 256), primes):
        hp, hq = (p-1)//2, (q-1)//2
        if bits <= 12:
            assert all(map(trial_prime, (hp, hq, p, q)))
        N, r = p*q, hp*hq
        assert p < q < 3*p and N.bit_length() == bits
        assert pow(4, r, N) == 1 and all(pow(4, r//h, N) != 1 for h in (hp, hq))
        d = isqrt(bits)
        B = 1 << ((2*bits+2+d-1)//d)
        assert Fraction(1, 5*B**d) < Fraction(1, 2*N*N)
        powers = [pow(B, i, r) for i in range(d)]
        bases = [pow(4, e, N) for e in powers]
        assert bases[0] == 4 and all(pow(u, B, N) == v for u, v in zip(bases, bases[1:]))

        for j in (1, r-1, hp, hq):
            clean = [Fraction(j*e % r, r) for e in powers]
            noise = Fraction(1, 5*B)
            sample = [(z + (-1)**i * noise) % 1 for i, z in enumerate(clean)]
            assert all(min((z-y) % 1, (y-z) % 1) == noise for y, z in zip(sample, clean))
            phase, factors = decode_dual(N, B, sample)
            assert phase == Fraction(j, r) and factors == (p, q)
        print(f"  {bits}-bit N, d={d}, B={B}, denominators p', q', p'q': "
              f"factors {p} and {q}")


def valuation(d):
    """2-adic valuation of a nonzero signed integer."""
    assert d
    return (d & -d).bit_length()-1


def half_turn(m, d):
    """Mask of the unique bit whose cosine vanishes, or 0 at zero frequency."""
    d %= 1 << m
    return 1 << (m-1-valuation(d)) if d else 0


def cosine_product(m, d, mask):
    if half_turn(m, d) & mask:
        return 0.0
    Q = 1 << m
    return prod(abs(cos(pi*((d << j) % Q)/Q))
                for j in range(m) if mask & (1 << j))


def shell_check():
    m, r = 14, 667
    Q = 1 << m
    fixed = sum(1 << j for j in (0, 3, 6, 9, 12))
    free = Q-1-fixed
    # For distinct valuations v2(d1-d2) is their minimum. Check the
    # half-turn bit for every active pair of shells on the whole grid.
    active = [s for s in range(m) if not (half_turn(m, 1 << s) & free)]
    for s, t in combinations(active, 2):
        assert valuation((1 << t)-(1 << s)) == s
        assert half_turn(m, 1 << s) & fixed

    def returns(limit):
        stop = (limit-1)//r
        return [h*r for h in range(-stop, stop+1) if h]

    a = {d: (1-abs(d)/Q)*cosine_product(m, d, free) for d in returns(Q)
         if not (half_turn(m, d) & free)}
    b = {d: cosine_product(m, d, fixed) for d in returns(2*Q)}
    shells = defaultdict(list)
    for d in a:
        shells[valuation(d)].append(d)
    for d, e in combinations(a, 2):
        if valuation(d) != valuation(e):
            assert half_turn(m, d-e) & fixed and b[d-e] == 0
        else:
            assert valuation(d-e) > valuation(d)

    print("\nFixed-mask Young sweep, m=14, F={0,3,6,9,12}, r=667")
    print("       p      q     unsplit      shell")
    for p in map(Fraction, ("32/27", "19/16", "6/5", "5/4", "13/10", "4/3",
                            "27/20", "7/5", "3/2", "8/5")):
        q = p/(2*p-2)
        assert 2/p+1/q == 2
        def young(xs, ys):
            return (fsum(x**float(p) for x in xs)**float(2/p)
                    * fsum(y**float(q) for y in ys)**float(1/q))
        unsplit = young(a.values(), b.values())
        split = fsum(young((a[d] for d in ds), (y for d, y in b.items() if valuation(d) > s))
                     for s, ds in shells.items())
        if p == Fraction(19, 16):
            assert (round(unsplit, 6), round(split, 6)) == (0.006919, 0.003403)
        assert 0 < split <= unsplit
        print(f"  {str(p):>6} {str(q):>6}    {unsplit:.6f}   {split:.6f}")


# Piecewise-linear positive transfer vectors on [0,1/2], reflected about 1/2.
# This smaller certificate recomputes its edge weights at each run.
SCALE = 10**9
GRID = 256
HISTORY = 10


def ceil_div(a, b):
    return -(-a//b)


@lru_cache(None)
def cos_endpoint(b, i):
    """Outward integer bounds on SCALE*cos(pi*i/(2*b)), b a power of two."""
    if b == 1:
        return (SCALE, SCALE) if i == 0 else (0, 0)
    if i % 2 == 0:
        return cos_endpoint(b//2, i//2)
    lo, hi = cos_endpoint(b//2, min(i, b-i))
    if 2*i > b:
        lo, hi = -hi, -lo
    return isqrt(SCALE*(SCALE+lo)//2), isqrt(SCALE*(SCALE+hi)//2)+1


def transfer_ratios(num, den, reverse):
    """Upper ratios for every edge, for p=num/den and its own mask word.

    Dv(x)=v(x/2)+v((1-x)/2) after folding. A_p weights those children
    by cos(pi*x/2)^p and sin(pi*x/2)^p. A source grid cell maps inside
    single interpolation cells for both children. Dv is therefore linear.

    For w=cos^p or sin^p, w'' >= -p*(pi/2)^2 and |w'| <= p*pi/2
    (p>1). If v has maximum V and slope bounded by L, the weighted sum
    has second derivative >= -p*(5V+22L/7) within the parent cell.
    Its value exceeds its linear interpolant by at most that curvature
    bound times 1/(8*GRID^2), also at the endpoints by continuity.
    Adding this error before comparing both endpoints certifies the
    ratio everywhere since the successor vector itself is linear there.
    """
    half = GRID//2
    weights = []
    for i in range(GRID+1):
        x = cos_endpoint(GRID, i)[1]
        w = int(SCALE*(x/SCALE)**(num/den))
        target, factor = x**num, SCALE**(num-den)
        while w**den * factor < target:
            w += 1
        while w and (w-1)**den * factor >= target:
            w -= 1
        weights.append(w)
    pairs = list(zip(weights[:half+1], reversed(weights[half:])))

    def step(v, letter):
        # Twice the grid values at all half steps, avoiding midpoint rounding.
        doubled = [0]*(GRID+1)
        doubled[::2] = [2*x for x in v]
        doubled[1::2] = [x+y for x, y in zip(v, v[1:])]
        children = zip(doubled[:half+1], reversed(doubled[half:]))
        if bool(letter) ^ reverse:
            return [(x+y+1)//2 for x, y in children]
        return [(c*x+s*y+2*SCALE-1)//(2*SCALE) for (c, s), (x, y) in zip(pairs, children)]

    vectors = [[SCALE]*(half+1)]
    for _ in range(HISTORY):
        successors = []
        for v in vectors:
            for letter in (0, 1):
                u = step(v, letter)
                successors.append([x*SCALE//u[0] for x in u])
        vectors = successors
    ratios = []
    for i, v in enumerate(vectors):
        assert min(v) > 0
        slope = GRID*max(abs(x-y) for x, y in zip(v, v[1:]))
        error = ceil_div(num*(35*max(v)+22*slope), 56*den*GRID**2)
        for letter in (0, 1):
            w = vectors[(2*i+letter) % len(vectors)]
            pad = 0 if bool(letter) ^ reverse else error
            ratios.append(max(((x+pad)*SCALE+y-1)//y for x, y in zip(step(v, letter), w)))
    return ratios


def log2_upper(num, den, bits=32):
    """Upper bound on 2^bits log2(num/den), for num >= den, via binary digits.

    Each squaring doubles the residual logarithm. Removing a factor of
    two extracts its integer bit. Round the fixed-point mantissa upward
    throughout, then include the whole final residual in the upper bound.
    """
    assert num >= den > 0
    exponent = num.bit_length()-den.bit_length()
    if num < den << exponent:
        exponent -= 1
    unit = 1 << 80
    x = ceil_div(num*unit, den << exponent)
    prefix = exponent
    for _ in range(bits):
        x = ceil_div(x*x, unit)
        digit = int(x >= 2*unit)
        if digit:
            x = (x+1)//2
        prefix = 2*prefix+digit
    assert unit <= x <= 2*unit
    return prefix+1


def threshold_check():
    # Original p=6/5 criterion with rational transfer bounds z and u.
    z, u = log2_upper(1114, 1000), log2_upper(210431, 100000)
    assert 5*(65963*z+34037*u) < (200000+34037)*(1 << 32)

    p, q = Fraction(32, 27), Fraction(16, 5)
    assert 2/p+1/q == 2
    a = transfer_ratios(p.numerator, p.denominator, False)
    b = transfer_ratios(q.numerator, q.denominator, True)
    K, slope = 10**8, 112000000
    n = 1 << HISTORY
    assert len(a) == len(b) == 2*n
    edge = []
    for j, (x, y) in enumerate(zip(a, b)):
        # alpha^(2/p) beta^(1/q) = (alpha^27 beta^5)^(1/16).
        upper = log2_upper(x**27 * y**5, SCALE**32)
        weight = ceil_div(K*upper, 16 << 32)
        edge.append(100000*(weight+1-K-slope*(j % 2)) + 34134*slope)

    # Potential in units of 1/(100000 K). Along a mask word the potential
    # differences telescope. For density <= 34134/100000 the slope term
    # is nonpositive, leaving a strict -1/K per letter in the exponent.
    v = [0]*n
    for iteration in range(n):
        u = [max(0, v[j//2]+edge[j], v[(n+j)//2]+edge[n+j]) for j in range(n)]
        if u == v:
            break
        v = u
    else:
        raise AssertionError("no feasible edge potential")
    assert all(weight <= v[j % n]-v[j//2] for j, weight in enumerate(edge))
    print(f"  Density 0.34037 passes at p=6/5; 0.34134 passes at p={p}, q={q}"
          f" on all {2*n:,} edges ({iteration} potential updates).")


def check():
    entanglement_check()
    pauli_check()
    splice_check()
    hybrid_check()
    dual_check()
    shell_check()
    threshold_check()
    print("\nAll assertions passed.")


if __name__ == "__main__":
    check()
