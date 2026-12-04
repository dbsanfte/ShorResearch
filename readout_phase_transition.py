"""Finite-size readout experiments and rational adaptive Fourier certificates.

All bit positions count from the least significant bit. A read of k positions
is compared with k fair bits in total variation (TV). An adaptive reader may
choose a different next position on every transcript. Only the arithmetic in
the certificate sections is used to draw rigorous threshold conclusions.

Dirichlet averages. Write n=2^t and D_n(x)=sum_{u<n} exp(2 pi i u x).
On 0 <= theta <= 1 the signs of sin(pi(h+theta)) alternate. Expanding the
centered geometric sum and summing over h gives the following real formula:

 f_t(theta) = (1/n) sum_{s=1-n,3-n,...,n-1}
                 cos(pi s (theta-1/2)/n) / cos(pi s/(2n)).

Each term is concave on this interval and symmetric about 1/2. By periodicity
the paired average on [0,1/2] is concave and symmetric about 1/4. Interleaving
the cosecants at 1/4 and 3/4 gives f_t(1/4)=f_{t+1}(1/2)/sqrt(2).
Put L_n=f_t(1/2). In the cosecant sum for L_{2n}, pair the angles x/2 and
(x+pi)/2, where x=(h+1/2)pi/n. Subtracting L_n leaves the midpoint average
of 1/(1+cos(x/2)+sin(x/2)). This function is convex (its positive denominator
is concave), hence the average is at most its integral mean, 2 ln(2)/pi,
by u=tan(x/4). Starting at L_1=1 and L_2=sqrt(2) proves both bounds for all
angles. A free run followed by a fixed bit averages over the two shifts.
An unpaired terminal run sees shift zero and costs one. Iteration over runs
and the arithmetic-geometric mean inequality give the paired cylinder bound.
For each tested m,k the reported mask is the unique maximizer: its rational
lower norm bound exceeds every competitor's upper bound. Thus an exact
expression for the maximum is 2^-k sum_d prod_{j outside that mask}
|cos(pi d/2^(m-j))|; the printed norm is its decimal approximation.

Adaptive certificates. In the binary tree for d/Q, prepend one digit at a
time, starting at theta=0. Its two new cosine magnitudes are cos(pi theta/2)
and sin(pi theta/2). Marking a factor free contributes its magnitude, and
marking it fixed contributes tau in the generating bound. The product of the
larger choices dominates tau^k times the best product with k fixed positions,
path by path. This best product is 2^k max_F |ghat_F(d)|. Positivity gives
the sum bound tau^-k T_tau^m(1)(0). The bin children of j are j//2 and
(j+B)//2. On that bin use the left endpoint cosine and right endpoint sine.
T_tau v <= Lambda v costs at most (max v/min v) Lambda^m. Requiring the
bound to grow slower than the typical order scale 2^(m/2) gives the fraction
(ln(2)/2-ln(Lambda))/(-ln(tau)). Integer square roots enclose every endpoint
by repeated half angles. The final row inequalities use fractions.Fraction;
floating point only proposes the positive vector. Printed integer vectors
are themselves valid certificate vectors, with no normalization required.

Readout experiments. For Q=2^m, tracing out the work register leaves r
arithmetic progressions of lengths floor(Q/r) and ceil(Q/r). Squaring their
finite Fourier sums computes the full Shor law, including peak widths and
tails, in floating point. An independent small-grid Fourier inversion checks
the formula. For a fixed mask, chi^2=2^k Pr[F(Y)=F(Y')]-1 for iid outcomes.
We split this into the same-outcome term 2^k sum_y p_y^2 and the distinct-
outcome term with the uniform baseline subtracted. Parseval gives the former
independently from the exact rational characteristic function. The benchmark
2^k/(1.5 R) uses R=r, the actual number of phases. For odd r>1 the two
signed families of nonzero shifts are disjoint, and summing squared triangular
weights gives sum_y p_y^2 approximately 2/(3r). Collisions of
distinct outcomes in the same cylinder can substantially change chi^2.
Equivalently one can center the kernel 2^k [F(y)=F(z)]-1 on both terms:
subtract sum_y p_y^2 from the printed diagonal and add it to the off-diagonal.

The two populations are all odd r in (sqrt(Q)/2,sqrt(Q)), and
seeded uniform units of sampled balanced odd semiprimes in the same modulus
window (N^2 <= Q). Small grids admit very few prime pairs. Oblivious masks
are chosen before the order. Through m=10, each state on the ternary cube
(*,0,1) represents a partial assignment. At depth k its TV contribution is
|mass-2^-k|/2. Summing contributions for a common mask optimizes the fixed
reader after maximizing over masks. For the adaptive reader a parent takes
the largest sum of its two child scores over all unqueried positions. Storing
one attaining query along each path recovers an optimal tree. Larger exact-law beams
and the large-grid beams on nearest-integer ideal peaks give attained lower
bounds on their respective optima. Tables average over orders or sampled
triples, weighting repeated draws. Each TV uses the full distribution.

Sparse multiples. A signed frequency digit 2^e has dual bit m-1-e.
The first-harmonic magnitude (2/pi)^w is a heuristic for separated digits.
Its phase matters: reflection y -> Q-1-y multiplies a Walsh sign by (-1)^w.
Consequently its Fourier coefficient at d is a real multiple of
i^w exp(i pi d/Q). A conjugate pair contributes twice its REAL part times
1-d/Q. Other multiples contribute too. The weight-three example below
distinguishes the magnitude heuristic from the actual ordinary Walsh bias.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import cos, fsum, gcd, isqrt, log, pi, sin, sqrt
from operator import add, sub
from random import Random
from statistics import mean, median


SCALE = 10**24


@lru_cache(None)
def cos_endpoint(b, j):
    """Enclose cos(pi*j/(2b)) in units of 1/SCALE using integer arithmetic.

    For odd j, reflection gives the signed cosine of the doubled angle.
    The increasing positive half-angle square root preserves the enclosure.
    isqrt(floor(x)) is floor(sqrt(x)); adding one rounds strictly upward.
    """
    if b == 1:
        return (SCALE, SCALE) if j == 0 else (0, 0)
    if j % 2 == 0:
        return cos_endpoint(b//2, j//2)
    lo, hi = cos_endpoint(b//2, min(j, b-j))
    if 2*j > b:
        lo, hi = -hi, -lo
    return isqrt(SCALE*(SCALE+lo)//2), isqrt(SCALE*(SCALE+hi)//2)+1


@lru_cache(None)
def quadrant(b):
    return tuple(cos_endpoint(b, j) for j in range(b+1))


def midpoint_bounds(n):
    """Enclose L_n by outward-rounded cosecant reciprocals."""
    intervals = quadrant(n)
    lo = hi = 0
    for h in range(n):
        a, b = intervals[abs(n-2*h-1)]
        lo += SCALE**2//b
        hi += -(-SCALE**2//a)
    return Fraction(lo, n*SCALE), Fraction(hi, n*SCALE)


def dirichlet_check():
    print("Dirichlet maxima (1024 equally spaced shifts per period)")
    print(" t   single     bound    paired     bound")
    ln2_lo = log_bounds(Fraction(2))[0]
    root_lo = Fraction(isqrt(2*SCALE**2), SCALE)
    slope_lo = 2*ln2_lo/Fraction(22, 7)  # the elementary pi < 22/7
    grid = 1024
    for t in range(13):
        n = 1 << t
        lo, hi = midpoint_bounds(n)
        _, twice_hi = midpoint_bounds(2*n)
        if t:
            assert hi < 1 + t*slope_lo
            assert twice_hi/root_lo < 1 + t*slope_lo*root_lo/2
        # t=0 has D_1 identically one, including at integral shifts.
        def at(i):
            if i == 0 or n == 1:
                return 1.0
            theta = i/grid
            return sin(pi*theta)/n * fsum(1/sin(pi*(h+theta)/n) for h in range(n))

        half = [at(i) for i in range(grid//2+1)]
        values = half + half[-2:0:-1]
        paired = [(v+values[(i+grid//2) % grid])/2 for i, v in enumerate(values)]
        single, pair = max(values), max(paired)
        assert abs(single-float(lo)) < 2e-12
        assert abs(pair-float(twice_hi)/sqrt(2)) < 2e-12
        assert abs(pair-values[grid//4]) < 2e-12
        print(f"{t:2} {single:8.5f} {1+2/pi*t*log(2):9.5f}"
              f" {pair:9.5f} {1+sqrt(2)/pi*t*log(2):9.5f}")


def absolute_cosines(q):
    """A complete period for |cos(pi*d/q)|."""
    return [quadrant(q//2)[min(d, q-d)] for d in range(q)]


def direct_cylinder_maxima(m):
    """Small-grid audit by Fourier transforming the indicator of each cylinder."""
    q = 1 << m
    roots = [complex(cos(2*pi*x/q), sin(2*pi*x/q)) for x in range(q)]
    best = [0.0]*(m+1)
    for mask in range(q):
        words = [x for x in range(q) if not x & mask]
        norm = fsum(abs(sum(roots[d*x % q] for x in words)) for d in range(q))/q
        k = mask.bit_count()
        best[k] = max(best[k], norm)
    return best


def cylinder_check():
    print("\nExhaustive cylinder norms (rigorous enclosures; rounded for display)")
    print(" m  k     max L1     paired          old     mask")
    for m in (6, 8, 10, 12):
        q = 1 << m
        cosines = {1 << j: absolute_cosines(1 << j) for j in range(1, m+1)}
        def norms(upper):
            by_mask = [0]*q

            def visit(weights, mask, bit):
                n = len(weights)//2
                if not n:
                    by_mask[mask] = weights[0]
                    return
                row = cosines[2*n]
                # Each fixed bit contributes 1/2. A free bit contributes |cos|.
                visit([(a+b+upper)//2 for a, b in zip(weights, weights[n:])], mask | bit, 2*bit)
                visit([(weights[d]*row[d][upper] + weights[d+n]*row[d+n][upper]
                        + upper*(SCALE-1))//SCALE for d in range(n)], mask, 2*bit)

            visit([SCALE]*q, 0, 1)
            return by_mask

        lower, upper = norms(0), norms(1)
        direct = direct_cylinder_maxima(m) if m == 6 else None
        for k in range(m+1):
            masks = [f for f in range(q) if f.bit_count() == k]
            winner = max(masks, key=lower.__getitem__)
            a, b = lower[winner], upper[winner]
            assert all(upper[f] < a for f in masks if f != winner)
            if direct is not None:
                assert abs(direct[k]-a/SCALE) < 1e-12
            assert b-a < SCALE//10**11  # width < 1e-11
            free = Fraction(m-k, k+1)
            bound = (1 + Fraction(1414213, 10**6)*log_bounds(Fraction(2))[0]
                     / Fraction(22, 7)*free)**(k+1)
            assert Fraction(b, SCALE) <= bound
            paired = (1+sqrt(2)/pi*log(2)*float(free))**(k+1)
            old = (3+log(2)*float(free))**(k+1)
            print(f"{m:2} {k:2} {a/SCALE:10.5f} {paired:10.5f} {old:12.4g} {winner:#8x}")


@lru_cache(None)
def log_bounds(x):
    """Rational log on positive rationals by range reduction and atanh."""
    if x < 1:
        lo, hi = log_bounds(1/x)
        return -hi, -lo
    if x > 2:
        lo, hi = log_bounds(x/2)
        a, b = log_bounds(Fraction(2))
        return lo+a, hi+b
    z = (x-1)/(x+1)
    total = 2*sum(z**(2*i+1)/(2*i+1) for i in range(20))
    return total, total + 2*z**41/(41*(1-z*z))


def transfer_ratios(b, tau, vec):
    """Upper bounds for (T_tau v)/v using strict trigonometric enclosures."""
    assert len(vec)*2 == b and min(vec) > 0 and 0 < tau < 1
    c = [Fraction(hi+1, SCALE) for _, hi in quadrant(b)]
    assert max(hi+1-lo for lo, hi in quadrant(b)) < SCALE//10**13
    full = vec + vec[::-1]
    return [(max(c[j], tau)*full[j//2] + max(c[b-1-j], tau)*full[(j+b)//2])/full[j]
            for j in range(b)]


def certificate(b, tau):
    """Propose v by power iteration and round Lambda upward on the half-grid."""
    rows = [(max(cos(pi*j/(2*b)), float(tau)), max(sin(pi*(j+1)/(2*b)), float(tau)))
            for j in range(b//2)]
    v = [1.0]*(b//2)
    for _ in range(80):
        w = [a*v[j//2]+s*v[(b-1-j)//2] for j, (a, s) in enumerate(rows)]
        v = [x/w[0] for x in w]
    vec = tuple(round(10**6*x) for x in v)
    ratios = transfer_ratios(b, tau, vec)[:b//2]
    units = 10**8
    lam = Fraction(int(max(ratios)*units)+1, units)
    return b, tau, lam, vec


def certificate_check():
    print("\nStrict rational super-eigenfunctions; rho=(ln(2)/2-ln(Lambda))/-ln(tau)")
    print(" B       tau        Lambda        rho        >1/14 >1/13   min slack    v (integers)")
    certs = []
    for b, tau in zip((8, 16, 32, 64), map(Fraction, ("0.19509", "0.098017", "0.104", "0.118"))):
        cert = certificate(b, tau)
        _, _, lam, vec = cert
        slack = lam-max(transfer_ratios(b, tau, vec))
        assert slack > 0
        a, z = log_bounds(Fraction(2))
        l, u = log_bounds(lam)
        t, s = log_bounds(1/tau)
        lo, hi = (a/2-u)/s, (z/2-l)/t
        assert 0 < lo <= hi and hi-lo < Fraction(1, 10**16)
        beats = [lam**(2*n) < 2**n*tau**2 for n in (14, 13)]
        assert beats == [b >= 32, b >= 64]
        print(f"{b:2} {str(tau):>12} {str(lam):>20} {float(lo):.9f}"
              f" {str(beats[0]):>6} {str(beats[1]):>5} {float(slack):11.3g}   {vec}")
        certs.append(cert)
    print("Reference spectral threshold 0.082086; finite-bin gap",
          f"{0.082086-float(lo):.6f}")
    return certs


def product_check(certs):
    print("\nDirect pointwise mask maxima, all k and all four certificates")
    print(" m  closest k    B       sum (upper)    certified bound     ratio")
    for m in (6, 8, 10, 12, 14):
        q = 1 << m
        rows = [[hi for _, hi in absolute_cosines(1 << j)] for j in range(1, m+1)]
        totals = [0]*(m+1)
        for d in range(q//2+1):
            # Dropping the k smallest factors solves the pointwise maximum.
            factors = sorted((row[d % len(row)] for row in rows), reverse=True)
            term = 1 if d in (0, q//2) else 2
            totals[m] += term
            for length, c in enumerate(factors, 1):
                term *= c
                totals[m-length] += term
        scores = []
        for k in range(m+1):
            upper = Fraction(totals[k], SCALE**(m-k))
            for b, tau, lam, vec in certs:
                bound = Fraction(max(vec), min(vec))*lam**m/tau**k
                assert upper < bound
                scores.append((upper/bound, k, b, upper, bound))
        ratio, k, b, upper, bound = max(scores)
        print(f"{m:2} {k:10} {b:4} {float(upper):17.6f} {float(bound):18.6f} {float(ratio):10.7f}")


@lru_cache(None)
def sine_squares(q):
    return [sin(pi*min(y, q-y)/q)**2 for y in range(q)]


def shor_law(m, r):
    """Squared Fourier sums over the two possible work-register fibre lengths."""
    q = 1 << m
    length, rem = divmod(q, r)
    sq = sine_squares(q)
    at_zero = ((r-rem)*length**2 + rem*(length+1)**2)/q**2
    short, long = (r-rem)/q**2, rem/q**2
    half = []
    for y in range(q//2+1):
        phase = r*y & (q-1)
        if phase == 0:
            half.append(at_zero)
        else:
            half.append((short*sq[rem*y & (q-1)] + long*sq[(r-rem)*y & (q-1)])/sq[phase])
    law = half + half[-2:0:-1]
    assert abs(fsum(law)-1) < 2e-12
    return law


def characteristic(q, r, d):
    d %= q
    return Fraction((q-d)*(d % r == 0) + d*((q-d) % r == 0), q)


def collision(q, r):
    """Exact same-outcome probability from Parseval, including r dividing Q."""
    if q % r == 0:
        return Fraction(1, r)
    h = (q-1)//r
    squares = h*q*q - q*r*h*(h+1) + r*r*h*(h+1)*(2*h+1)//6
    return Fraction(q*q + 2*squares, q**3)


def law_check():
    for m, r in ((5, 1), (5, 4), (5, 6), (6, 15), (6, 63), (6, 65)):
        q = 1 << m
        cf = [float(characteristic(q, r, d)) for d in range(q)]
        p = shor_law(m, r)
        for y, py in enumerate(p):
            assert abs(py-sum(c*cos(2*pi*(d*y % q)/q) for d, c in enumerate(cf))/q) < 1e-13
        assert abs(fsum(x*x for x in p)-float(collision(q, r))) < 1e-13


def fixed_masks(m, k):
    """Two contiguous masks and three reproducible, order-independent masks."""
    alternate = list(range(0, m, 2))+list(range(1, m, 2))
    spaced = [round(j*(m-1)/(k-1)) for j in range(k)] if k > 1 else [m//2]
    shuffled = list(range(m))
    Random(60013+m).shuffle(shuffled)
    low = (1 << k)-1
    return (low, low << (m-k), sum(1 << j for j in alternate[:k]),
            sum(1 << j for j in spaced), sum(1 << j for j in shuffled[:k]))


@lru_cache(128)
def compression(m, mask):
    """Map a word to the dense index of its selected digits."""
    index = [0]
    weight = 1
    for j in range(m):
        if mask & (1 << j):
            index += [i+weight for i in index]
            weight *= 2
        else:
            index += index
    return index


def fixed_stats(law, index, k, same):
    n = 1 << k
    mass = [0.0]*n
    cross = 0.0
    for v, p in zip(index, law):
        cross += mass[v]*p
        mass[v] += p
    tv = fsum(abs(x-1/n) for x in mass)/2
    chi = n*fsum((x-1/n)**2 for x in mass)
    diag, off = n*float(same), 2*n*cross-1
    assert abs(chi-(diag+off)) < 2e-11*(1+chi)
    assert 4*tv**2 <= chi+2e-13
    return tv, chi, diag, off


def hadamard(a):
    """Walsh transform. Each butterfly rotates its processed bit to the top."""
    for _ in range(len(a).bit_length()-1):
        even, odd = a[::2], a[1::2]
        a = list(map(add, even, odd))
        a.extend(map(sub, even, odd))
    return a


def marginal_spectrum(walsh, mask):
    """Walsh coefficients of the marginal minus uniform, in binary order."""
    sub = mask
    a = []
    while sub:
        a.append(walsh[sub])
        sub = (sub-1) & mask
    a.append(0.0)  # subtract the uniform mass
    a.reverse()
    return a


def subset_tv(walsh, mask):
    a = hadamard(marginal_spectrum(walsh, mask))
    return sum(map(abs, a))/(2*len(a))


def spectral_stats(walsh, mask, same):
    """Compute chi^2 by Walsh Parseval and collision terms by marginal inversion."""
    a = marginal_spectrum(walsh, mask)
    chi = fsum(x*x for x in a)
    a = hadamard(a)  # 2^k P_F(v) - 1
    n = len(a)
    tv = fsum(map(abs, a))/(2*n)
    diag = n*float(same)
    off = fsum((1+x)**2 for x in a)/n-diag-1
    assert abs(chi-diag-off) < 2e-12*(1+chi)
    return tv, chi, diag, off


def exact_law_beam(m, walsh, max_k, width=3):
    masks = [0]
    result = {}
    for k in range(1, max_k+1):
        candidates = {mask | (1 << j) for mask in masks for j in range(m) if not mask >> j & 1}
        # Include the fixed-mask controls; a beam can otherwise miss them.
        candidates.update(fixed_masks(m, k))
        if k == 2:
            # All pairs are cheap, and even weak individual bits can be correlated.
            candidates.update((1 << i) | (1 << j) for j in range(m) for i in range(j))
        ranked = sorted(((subset_tv(walsh, mask), mask) for mask in candidates), reverse=True)
        result[k] = ranked[0]
        masks = [mask for _, mask in ranked[:width]]
    return result


def submasks(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub-1) & mask
    yield 0


@lru_cache(None)
def ternary_cube(m):
    """Group ternary states by fixed positions, retaining all legal next queries."""
    q = 1 << m
    stride = [3**j for j in range(m)]
    lift = [0]*q
    for word in range(1, q):
        low = word & -word
        lift[word] = lift[word-low]+stride[low.bit_length()-1]
    layers = [[] for _ in range(m+1)]
    for mask in range(q):
        states = [lift[mask]+lift[v] for v in submasks(mask)]
        steps = [p for j, p in enumerate(stride) if not mask >> j & 1]
        layers[mask.bit_count()].append((mask, states, steps))
    return layers


def ternary_optima(m, law, depths):
    """Return maximizing masks and optimal adaptive trees (preorder bit indices)."""
    layers = ternary_cube(m)
    mass = [0.0]*(3**m)
    full_states = layers[m][0][1]
    for state, p in zip(reversed(full_states), law):
        mass[state] = p
    for layer in reversed(layers[:m]):
        for _, states, steps in layer:
            p = steps[0]
            for i in states:
                mass[i] = mass[i+p]+mass[i+2*p]
    assert abs(mass[0]-1) < 2e-12
    fixed, adaptive = {}, {}
    for depth in depths:
        fair = 2**-depth
        score = [0.0]*len(mass)
        best = (-1.0, 0)
        for mask, states, _ in layers[depth]:
            vals = [abs(mass[i]-fair)/2 for i in states]
            for i, x in zip(states, vals):
                score[i] = x
            best = max(best, (fsum(vals), mask))
        fixed[depth] = best
        for layer in reversed(layers[:depth]):
            for _, states, steps in layer:
                p = steps[0]
                for i in states:
                    score[i] = score[i+p]+score[i+2*p]
                for p in steps[1:]:
                    for i in states:
                        value = score[i+p]+score[i+2*p]
                        if value > score[i]:
                            score[i] = value
        # Recover and evaluate one attaining reader only along its own paths.
        tree = []
        def walk(i, free):
            if len(free) == m-depth:
                return abs(mass[i]-fair)/2
            j = max(free, key=lambda j: score[i+3**j]+score[i+2*3**j])
            tree.append(j)
            p = 3**j
            rest = free-{j}
            return walk(i+p, rest)+walk(i+2*p, rest)
        attained = walk(0, set(range(m)))
        assert abs(attained-score[0]) < 2e-13 and best[0] <= attained+2e-13
        adaptive[depth] = attained, tuple(tree)
    return fixed, adaptive


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def semiprime_draws(m, rng, count=8):
    """Uniform pairs in the modulus box with p<q<=5p/2, then uniform units."""
    top = 1 << (m//2)
    pairs = [(p, q) for p in range(3, isqrt(top)+1, 2) if prime(p)
             for q in range(p+2, 5*p//2+1, 2) if prime(q) and top//2 < p*q < top]
    draws = []
    for _ in range(count):
        p, q = rng.choice(pairs)
        n = p*q
        while True:
            a = rng.randrange(1, n)
            if gcd(a, n) == 1:
                break
        r, v = 1, a
        while v != 1:
            r += 1
            v = v*a % n
        draws.append((p, q, a, r))
    return draws


def exact_experiments(details):
    rng = Random(23801)
    print("\nFinite Shor law. C exhaustive through m=10 and for k<=2, then width-3 beam.")
    print("D is the exact optimum on the ternary cube. R is the per-instance order r.")
    for m in (8, 10, 12, 14, 16):
        top = 1 << (m//2)
        odds = list(range(top//2+1, top, 2))
        populations = {"all odd": odds}
        if m <= 14:
            draws = semiprime_draws(m, rng)
            print(f"m={m} uniform unit draws (p,q,a,r): {draws}")
            populations["units"] = [row[-1] for row in draws]
        depths = range(1, m+1) if m <= 10 else (1, 2, m//4, m//2-1, m//2, m//2+1)
        records = {}
        for r in sorted(set().union(*populations.values())):
            law = shor_law(m, r)
            same = collision(1 << m, r)
            assert abs(fsum(p*p for p in law)-float(same)) < 2e-12
            walsh = hadamard(law)
            if m <= 10:
                chosen, trees = ternary_optima(m, law, depths)
            else:
                chosen, trees = exact_law_beam(m, walsh, max(depths)), {}
            for k in depths:
                controls = fixed_masks(m, k)
                stats = [spectral_stats(walsh, mask, same) for mask in controls]
                if m <= 10 or r == odds[0]:
                    for mask, expected in zip(controls, stats):
                        direct = fixed_stats(law, compression(m, mask), k, same)
                        assert all(abs(a-b) < 2e-11*(1+abs(a)) for a, b in zip(direct, expected))
                best, mask = chosen[k]
                if m <= 10 or r == odds[0]:
                    attained = fixed_stats(law, compression(m, mask), k, same)[0]
                    assert abs(best-attained) < 2e-12
                assert best+2e-12 >= max(s[0] for s in stats)
                adaptive = trees[k][0] if trees else None
                records[r, k] = stats, best, adaptive, 2**k/(1.5*r)
                if details:
                    print(f"r={r} m={m} k={k} mask={mask:#x} TV={best:.8f}"
                          f" A/B(TV,chi2,D,O)={stats} tree={trees.get(k)}")
        for label, orders in populations.items():
            print(f"\nm={m}, {label} (n={len(orders)}); TV by regime")
            print(" k    A low   A high    B alt  B space   B rand        C        D")
            for k in depths:
                rows = [records[r, k] for r in orders]
                fixed = [mean(row[0][j][0] for row in rows) for j in range(5)]
                adaptive = f"{mean(row[2] for row in rows):8.5f}" if m <= 10 else "       ."
                print(f"{k:2}", *(f"{v:8.5f}" for v in fixed), f"{mean(row[1] for row in rows):8.5f}", adaptive)
            print(" k   2^k/(1.5R)  diagonal    chi2 alt/off    chi2 space/off     chi2 rand/off")
            for k in depths:
                rows = [records[r, k] for r in orders]
                values = [(mean(row[0][j][1] for row in rows), mean(row[0][j][3] for row in rows))
                          for j in (2, 3, 4)]
                print(f"{k:2} {mean(row[3] for row in rows):12.5f} {mean(row[0][0][2] for row in rows):9.5f}",
                      *(f"{chi:8.5f}/{off:8.5f}" for chi, off in values))
            if label == "all odd":
                groups = {}
                for r in orders:
                    w = min_naf(m, r)
                    groups.setdefault(w, []).append(records[r, 2][1])
                print("Minimum NAF weight, count, mean adversarial two-bit TV:",
                      [(w, len(v), round(mean(v), 6)) for w, v in sorted(groups.items())])


def ideal_beam(m, r, depth, width=3):
    """Integer TV on the r nearest-bin peaks, keeping the best width masks."""
    q = 1 << m
    peaks = [(2*q*j+r)//(2*r) for j in range(r)]
    columns = [bytes((y >> j) & 1 for y in peaks) for j in range(m)]
    beam = [(0, [0]*r)]
    result = {}
    for k in range(1, depth+1):
        n = 1 << k
        candidates = {}
        for mask, labels in beam:
            doubled = [2*v for v in labels]
            for j, column in enumerate(columns):
                new = mask | (1 << j)
                if new == mask or new in candidates:
                    continue
                bins = [0]*n
                for v, bit in zip(doubled, column):
                    bins[v+bit] += 1
                # Each positive excess is a multiple of 1/(r*n).
                excess = sum(n*x-r for x in bins if n*x > r)
                candidates[new] = excess, doubled, column
        winners = sorted(candidates, key=lambda mask: (candidates[mask][0], mask), reverse=True)[:width]
        beam = []
        for mask in winners:
            score, doubled, column = candidates[mask]
            beam.append((mask, [v+bit for v, bit in zip(doubled, column)]))
        mask = winners[0]
        tv = Fraction(candidates[mask][0], n*r)
        assert 0 <= tv <= 1 and tv >= 1-Fraction(r, n)
        result[k] = tv, mask
    return result


def ideal_check(details):
    print("\nNearest-bin ideal peaks, one seeded odd order per grid, width-3 beam (attained TV)")
    print(" m     r  k=m/4      TV   k=m/2-1      TV   k=m/2      TV   k=m/2+1      TV")
    rng = Random(1321)
    for m in range(16, 29, 2):
        top = 1 << (m//2)
        r = rng.randrange(top//2+1, top, 2)
        result = ideal_beam(m, r, m//2+1)
        row = []
        for k in (m//4, m//2-1, m//2, m//2+1):
            tv, mask = result[k]
            bins = Counter(((2*(1 << m)*j+r)//(2*r)) & mask for j in range(r))
            n = 1 << k
            assert tv == Fraction(sum(max(0, n*x-r) for x in bins.values()), r*n)
            row.append(f"{k:6} {float(tv):8.5f}")
        print(f"{m:2} {r:5}", *row)
        if details:
            print("Attaining ideal masks (k, mask, rational TV):",
                  [(k, hex(mask), str(tv)) for k, (tv, mask) in result.items()])


def naf_digits(n):
    """Canonical signed digits as (exponent, sign) pairs in increasing order."""
    digits = []
    j = 0
    while n:
        if n & 1:
            s = 2-(n % 4)
            digits.append((j, s))
            n -= s
        n //= 2
        j += 1
    return digits


def min_naf(m, r):
    """3n xor n marks the nonzero NAF digits of n, shifted one place left.

    For even n both representations shift. For n=4u+1 the XOR is the
    XOR for u shifted twice, plus 2; for n=4u-1 the same holds with u.
    These are exactly the two odd recursions of the signed-digit algorithm.
    """
    return min(((3*d) ^ d).bit_count() for d in range(r, 1 << m, r))


def signed_cos(q, d):
    d %= 2*q
    d = min(d, 2*q-d)
    lo, hi = cos_endpoint(q//2, min(d, q-d))
    return (-hi, -lo) if 2*d > q else (lo, hi)


def interval_product(a, b):
    products = [x*y for x in a for y in b]
    return min(products)//SCALE, -(-max(products)//SCALE)


def walsh_coefficient(m, bits, d):
    """Enclose the signed radial factor and real part of the normalized DFT."""
    q = 1 << m
    shift = 1 << (m-1-max(bits))
    if d % (2*shift) != shift:
        return (0, 0), (0, 0)
    radial = (SCALE, SCALE) if d % 2 == 0 else (-SCALE, -SCALE)
    for j in range(m):
        angle = d << j
        factor = signed_cos(q, q//2-angle if j in bits else angle)
        radial = interval_product(radial, factor)
    real = interval_product(radial, signed_cos(q, d+len(bits)*q//2))
    return radial, real


def sparse_check():
    print("\nWalsh witnesses (absolute heuristic, signed pair and signed full Shor bias)")
    print(" m     r   h      d      dual bits    2(1-d/Q)(2/pi)^w   weighted |pair|   real pair   full bias")
    for m, r, h, exponents in ((14, 127, 1, (0, 7)), (14, 129, 1, (0, 7)),
                               (24, 4555, 58, (1, 11, 18))):
        q, d = 1 << m, h*r
        digits = naf_digits(d)
        assert tuple(e for e, _ in digits) == exponents
        assert sum(s*(1 << e) for e, s in digits) == d
        bits = {m-1-e for e, _ in digits}
        radial, real = walsh_coefficient(m, bits, d)
        # The characteristic has two triangular contributions for signed hr.
        lo = hi = 0
        for shift in range(r, q, r):
            _, (a, b) = walsh_coefficient(m, bits, shift)
            lo += 2*(q-shift)*a
            hi += 2*(q-shift)*b
        lower, upper = Fraction(lo, q*SCALE), Fraction(hi, q*SCALE)
        assert upper-lower < Fraction(1, 10**9)
        bias = float((lower+upper)/2)
        weight = 2*(1-d/q)
        heuristic = weight*(2/pi)**len(bits)
        pair_magnitude = weight*abs(sum(radial))/(2*SCALE)
        pair = weight*sum(real)/(2*SCALE)
        assert abs(pair_magnitude/heuristic-1) < 0.02
        if m == 14:
            mask = sum(1 << j for j in bits)
            law = shor_law(m, r)
            direct = fsum(p*(-1)**((y & mask).bit_count()) for y, p in enumerate(law))
            assert abs(direct-bias) < 2e-12 and abs(bias) > 0.95
        else:
            assert 0 < lower < upper < Fraction(31, 1000) and heuristic > 0.5
        print(f"{m:2} {r:5} {h:3} {d:6} {str(sorted(bits)):>14} {heuristic:19.7f}"
              f" {pair_magnitude:17.7f} {pair:11.7f} {bias:11.7f}")

    for n in range(1, 8192):
        digits = naf_digits(n)
        assert ((3*n) ^ n) == sum(2 << e for e, _ in digits)
    print("\nMinimum NAF weight, all odd orders in the window and every positive multiple < Q")
    print("Full NAF permits a carry at bit m.")
    print(" m    orders   median   mean     histogram (weight: count)")
    for m in (12, 16, 20, 24):
        top = 1 << (m//2)
        orders = range(top//2+1, top, 2)
        weights = [min_naf(m, r) for r in orders]
        print(f"{m:2} {len(orders):9} {median(weights):8.1f} {mean(weights):7.3f}"
              f"     {dict(sorted(Counter(weights).items()))}")


def check(details=False):
    dirichlet_check()
    cylinder_check()
    product_check(certificate_check())
    law_check()
    exact_experiments(details)
    ideal_check(details)
    sparse_check()
    print("\nAll assertions passed.")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="Verify the certificates and run the four readout regimes.")
    parser.add_argument("--details", action="store_true", help="also print per-order masks, statistics and attaining trees")
    parser.add_argument("--certificates-only", action="store_true", help="print and verify the four rational witnesses")
    args = parser.parse_args()
    if args.certificates_only:
        certificate_check()
    else:
        check(args.details)
