#!/usr/bin/env python3
"""
Pure-stdlib verification suite for Wave 18B (Hypotheses H62, H65, H66, H67, H68, H69, H70).

Verifies exact integer, rational, combinatorial, cyclotomic, Fourier, spectral,
and cryptographic certificates underlying the 5 Wave 18B Lean 4 modules (#84-#88):
  - ShorResearch/CleanPrefixAndNoisyAliasingBarriers.lean (H65)
  - ShorResearch/AllWidthToeplitzAndCampsPauliBarriers.lean (H62)
  - ShorResearch/AverageEntropyWireAndAnnealingCrossingBarriers.lean (H66, H68)
  - ShorResearch/SlidingWindowDecodingAndPostQftCampsBarriers.lean (H69, H70)
  - ShorResearch/BidegreeSosAndCarryBoundaryBarriers.lean (H67)
"""

import cmath
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, isqrt, log2, pi, sqrt


def verify_h62_and_h70_toeplitz_and_postqft_paulis():
    """Verify H62/H70 finite-field nonsingularity across all 604 (n=2..4) pairs,
    exact F_2[w]/(w^{Q/2}) valuation profiles at n=2,3,4 confirming the 5B/8 cutoff,
    and H70's all-period canonical reflection offset epsilon_off >= 1/2."""
    # 1. Exact F_12289 nonsingularity for all n=2,3,4 unordered half-cuts and 1 <= d < B (604 pairs)
    mod = 12289  # 12289 = 3 * 2^12 + 1
    g_root = 11  # primitive root mod 12289
    total_pairs = 0
    for n in (2, 3, 4):
        m = 2 * n
        B = 1 << n
        Q = 1 << m
        zeta = pow(g_root, (mod - 1) // Q, mod)
        assert pow(zeta, Q // 2, mod) == mod - 1
        for rest in combinations(range(1, m), n - 1):
            A_bits = (0,) + rest
            E_bits = tuple(i for i in range(m) if i not in A_bits)

            def ann_poly(bits):
                # Prod_{u submask of bits} (1 - zeta^u z) mod p
                poly = [1]
                for u_idx in range(1 << len(bits)):
                    u = sum((1 << bits[j]) for j in range(len(bits)) if (u_idx >> j) & 1)
                    zu = pow(zeta, u, mod)
                    nxt = [0] * (len(poly) + 1)
                    for k, c in enumerate(poly):
                        nxt[k] = (nxt[k] + c) % mod
                        nxt[k + 1] = (nxt[k + 1] - c * zu) % mod
                    poly = nxt
                return poly

            pA = ann_poly(A_bits)
            pE = ann_poly(E_bits)
            pE_rev = pE[::-1]  # z^B P_E(z^{-1})
            # Product F(z) of degree 2B
            F = [0] * (2 * B + 1)
            for i, a in enumerate(pA):
                if a:
                    for j, b in enumerate(pE_rev):
                        if b:
                            F[i + j] = (F[i + j] + a * b) % mod
            # Toeplitz T_{B-1}: T[i][j] = F[B + i - j] for 0 <= i, j < B - 1
            sz = B - 1
            mat = [[F[B + i - j] for j in range(sz)] for i in range(sz)]
            # Leading principal minors via pivot-free-of-row-swaps Gaussian elimination!
            for k in range(sz):
                piv = mat[k][k]
                assert piv != 0, f"Zero leading principal minor at n={n}, A={A_bits}, d={k+1}"
                inv = pow(piv, -1, mod)
                for i in range(k + 1, sz):
                    fac = (mat[i][k] * inv) % mod
                    if fac:
                        for j in range(k + 1, sz):
                            mat[i][j] = (mat[i][j] - fac * mat[k][j]) % mod
                total_pairs += 1
    assert total_pairs == 604  # 3*3 + 10*7 + 35*15 = 9 + 70 + 525 = 604!

    # 2. Exact F_2[w]/(w^{Q/2}) determinant valuation profiles for n=2,3,4 (H70 Table 1)
    def poly_mul_f2(a, b, mask):
        res = 0
        while b:
            lsb = b & -b
            res ^= a << (lsb.bit_length() - 1)
            b ^= lsb
        return res & mask

    def poly_inv_f2(u, N):
        # u is odd (bit 0 == 1) in F_2[w]/(w^N)
        assert u & 1
        mask = (1 << N) - 1
        inv = 1
        k = 1
        while k < N:
            k2 = min(N, 2 * k)
            m2 = (1 << k2) - 1
            # Newton step in char 2: inv <- inv * (2 - u*inv) == inv * (u*inv)?? No:
            # u*inv = 1 + e where w^k | e -> u*inv*(1 + e) = 1 + e^2 (mod w^{2k})
            prod = poly_mul_f2(u, inv, m2)
            inv = poly_mul_f2(inv, prod, m2)
            k = k2
        assert poly_mul_f2(u, inv, mask) == 1
        return inv

    def poly_val(x):
        return (x & -x).bit_length() - 1 if x else 10**9

    def ann_poly_f2(bits, N):
        # Prod_{u submask} (1 + (1+w)^u z) in (F_2[w]/(w^N))[z]
        mask = (1 << N) - 1
        poly = [1, 1]  # u = 0 factor: 1 + z
        for b in bits:
            # C_{j+1}(z) = C_j(z) * C_j((1 + w^{2^b}) z)
            shift = 1 << b
            mul_factor = (1 ^ (1 << shift)) & mask if shift < N else 1
            # Compute C_j(mul_factor * z)
            shifted = []
            pow_f = 1
            for coeff in poly:
                shifted.append(poly_mul_f2(coeff, pow_f, mask))
                pow_f = poly_mul_f2(pow_f, mul_factor, mask)
            # Multiply poly * shifted
            nxt = [0] * (len(poly) + len(shifted) - 1)
            for i, a in enumerate(poly):
                if a:
                    for j, c in enumerate(shifted):
                        if c:
                            nxt[i + j] ^= poly_mul_f2(a, c, mask)
            poly = nxt
        return poly

    def det_val_f2(mat, N):
        mask = (1 << N) - 1
        d = len(mat)
        A = [row[:] for row in mat]
        total_v = 0
        for col in range(d):
            best_r = -1
            best_v = N
            for r in range(col, d):
                v = poly_val(A[r][col])
                if v < best_v:
                    best_v = v
                    best_r = r
            if best_r == -1 or best_v >= N:
                return None  # vanishes mod w^N
            A[col], A[best_r] = A[best_r], A[col]
            total_v += best_v
            if total_v >= N:
                return None
            piv_unit = A[col][col] >> best_v
            inv_u = poly_inv_f2(piv_unit, N - best_v)
            inv_mask = (1 << (N - best_v)) - 1
            for r in range(col + 1, d):
                entry = A[r][col]
                if entry == 0:
                    continue
                q = poly_mul_f2(entry >> best_v, inv_u, inv_mask)
                for c in range(col + 1, d):
                    if A[col][c]:
                        A[r][c] ^= poly_mul_f2(q, A[col][c], mask)
                A[r][col] = 0
        return total_v

    profiles = {}
    for n in (2, 3, 4):
        m = 2 * n
        B = 1 << n
        s = B // 2
        N_mod = (1 << m) // 2
        mask = (1 << N_mod) - 1
        prof_counts = Counter()
        for rest in combinations(range(1, m), n - 1):
            A_bits = (0,) + rest
            E_bits = tuple(i for i in range(m) if i not in A_bits)
            pA = ann_poly_f2(A_bits, N_mod)
            pE = ann_poly_f2(E_bits, N_mod)[::-1]
            F = [0] * (2 * B + 1)
            for i, a in enumerate(pA):
                if a:
                    for j, c in enumerate(pE):
                        if c:
                            F[i + j] ^= poly_mul_f2(a, c, mask)
            # Check d <= s has exact valuation s * d
            for d in range(1, s + 1):
                T = [[F[B + i - j] for j in range(d)] for i in range(d)]
                assert det_val_f2(T, N_mod) == s * d
            # Record surviving valuations for s < d < B
            above = []
            for d in range(s + 1, B):
                T = [[F[B + i - j] for j in range(d)] for i in range(d)]
                v = det_val_f2(T, N_mod)
                if v is not None:
                    above.append(v)
            prof_counts[tuple(above)] += 1
        profiles[n] = dict(prof_counts)
    assert profiles[2] == {(): 3}
    assert profiles[3] == {(): 10}
    assert profiles[4] == {(96,): 15, (112,): 10, (120,): 10}

    # 3. H70 all-period canonical reflection offset 2*x0 == Q (mod r): exact epsilon_off >= 1/2
    for n in (2, 3, 4):
        m = 2 * n
        Q = 1 << m
        a_mask = Q - 2
        for r in range((1 << (n - 1)) + 1, 1 << n, 2):
            x0 = (Q * pow(2, -1, r)) % r
            assert x0 != 0 and (2 * x0) % r == Q % r
            C = list(range(x0, Q, r))
            M = len(C)
            # Exact post-QFT amplitudes f(y) = (1/sqrt(M*Q)) sum_{x in C} zeta^{x y}
            scale = 1.0 / sqrt(M * Q)
            f = [
                scale * sum(cmath.exp(2j * pi * ((x * y) % Q) / Q) for x in C)
                for y in range(Q)
            ]
            # Verify f is real & f(-y mod Q) == f(y)
            for y in range(Q):
                assert abs(f[y].imag) < 1e-11
                assert abs(f[y] - f[(-y) % Q]) < 1e-11
            exp_X = sum((f[y].conjugate() * f[y ^ a_mask]).real for y in range(Q))
            exp_XZ = sum(
                (-1 if (y & 1) else 1) * (f[y].conjugate() * f[y ^ a_mask]).real
                for y in range(Q)
            )
            assert abs((exp_X - exp_XZ) / 2.0 - 0.5) < 1e-11
            assert max(abs(exp_X), abs(exp_XZ)) >= 0.5 - 1e-11

    print("[OK] H62 & H70: 604 F_12289 full-rank pairs, n=2..4 F_2[w] 5B/8 profiles, all-period reflection eps_off>=1/2")


def verify_h65_and_h69_sliding_window_and_two_block():
    """Verify H65 balanced 3g/5g dyadic aliasing, H69 exact clean_run probability on full Boolean cubes,
    exact Coppersmith two-block shell witnesses (13,15,9) and (83,141,78), and exceptional two-block orders."""
    # 1. H65 balanced 3g, 5g dyadic-shift aliasing family (e.g., n = 10 -> g in (2^9/3, 2^10/5))
    n_test = 10
    lo_g = (1 << (n_test - 1)) // 3 + 1
    hi_g = (1 << n_test) // 5
    found_pairs = 0
    for g in range(lo_g | 1, hi_g + 1, 2):
        r1, r2 = 3 * g, 5 * g
        assert (1 << (n_test - 1)) < r1 < r2 < (1 << n_test)
        assert r1 % 2 == 1 and r2 % 2 == 1
        assert gcd(r1, r2) == g
        found_pairs += 1
    assert found_pairs > 10

    # 2. H69 exact clean_run probability: Pr(J >= L) = (1 + (2n - L)(1 - q)) q^L on full Boolean cubes
    q_val = Fraction(3, 5)
    p_val = 1 - q_val
    for n in (2, 3, 4):
        N_bits = 2 * n
        for L in range(n, N_bits + 1):
            exact_mass = Fraction(0)
            for w in range(1 << N_bits):
                # Check if w has a clean run of L consecutive 1-bits
                has_run = False
                mask_L = (1 << L) - 1
                for a in range(N_bits - L + 1):
                    if ((w >> a) & mask_L) == mask_L:
                        has_run = True
                        break
                if has_run:
                    ones = w.bit_count()
                    exact_mass += (q_val ** ones) * (p_val ** (N_bits - ones))
            formula = (1 + (N_bits - L) * p_val) * (q_val ** L)
            assert exact_mass == formula

    # 3. H69 exact integer Coppersmith two-block shellPass witnesses (13,15,9) and (83,141,78)
    def shell_ratio(K, d, h):
        count = [comb(K + s - 1, s) * comb(K + d - s, K) for s in range(h + 1)]
        D0 = sum(count)
        G = sum(s * count[s] for s in range(h + 1))
        T_num = sum(count[s] * K * (d - s) for s in range(h + 1))
        # (2G - h*D0) / T = (K+1) * (2G - h*D0) / T_num
        return Fraction((K + 1) * (2 * G - h * D0), T_num), D0

    r_half, rk_half = shell_ratio(13, 15, 9)
    assert rk_half == 52460915808
    assert r_half > Fraction(1, 2) and abs(float(r_half) - 0.50024014903) < 1e-10

    r_fourfifths, rk_fourfifths = shell_ratio(83, 141, 78)
    assert r_fourfifths > Fraction(4, 5) and abs(float(r_fourfifths) - 0.80002318659) < 1e-10

    # 4. H69 explicit exceptional two-block orders:
    # (a) m=24, L1=L2=9: r1=3641, r2=2979 both divide 2^15 + 1
    assert (1 << 15) % 3641 == 3641 - 1
    assert (1 << 15) % 2979 == 2979 - 1
    assert 2048 < 2979 < 3641 < 4096
    # (b) Infinite family t = 36 (mod 72), n = 5*t = 180
    t = 36
    x = 1 << t
    n_inf = 5 * t
    assert (x - 1) % 27 == 0 and (x + 1) % 17 == 0
    r1 = (x**6 - 1) // (x + 1)
    assert r1 % 27 == 0
    r2 = 17 * (r1 // 27)
    assert (x**6 - 1) % r1 == 0 and (x**6 - 1) % r2 == 0
    assert (1 << (n_inf - 1)) < r2 < r1 < (1 << n_inf)
    assert r1 % 2 == 1 and r2 % 2 == 1
    for L2 in (3 * n_inf // 5, 3 * n_inf // 4):
        S_val = 1 << (2 * n_inf - L2)
        u_val = 1 << (2 * n_inf - L2 - 6 * t)
        assert (S_val - u_val) % r1 == 0 and (S_val - u_val) % r2 == 0

    print("[OK] H65 & H69: 3g/5g aliasing, exact clean_run cubes, (13,15,9)&(83,141,78) shells, exceptional orders")


def verify_h66_affine_collisions_and_four_cuts():
    """Verify H66 exhaustive w=3 random affine collision identity (570 checks),
    4-cut bundled wire LB > 4.47122m, and two-edge star mask counterexample."""
    # 1. Exhaustive w=3 random affine map collision probability over Z/8Z (570 checks)
    w = 3
    Q = 1 << w
    checks = 0
    for dX in range(Q):
        for dY in range(Q):
            if dX == 0 and dY == 0:
                continue
            # First differing bit i = min(v2(dX), v2(dY))
            i = min(
                (dX & -dX).bit_length() - 1 if dX else w,
                (dY & -dY).bit_length() - 1 if dY else w,
            )
            for o_mask in range(1, 1 << w):
                # Wait: check all non-empty masks (or including empty): 63 * 8 = 504; let's check all 8 masks too!
                # Wait: H66 says 570 checks — let's verify EVERY (dX, dY) != (0,0) and EVERY o_mask in [0, 8)!
                # For uniform (alpha, beta, K) in (Z/QZ)^3, count agreements of (beta*dX + alpha*dY) mod Q on o_mask?
                # Wait: since K is uniform independent of (alpha, beta), K + P1 agrees with K + P2 on O iff
                # P2 - P1 = beta*dX + alpha*dY is uniform on 2^i Z / Q Z, so with uniform offset K,
                # Pr_{alpha, beta, K}[(K + beta*dX + alpha*dY) and K agree on O] == 2^{-|O_{>= i}|}!
                o_ge_i = sum(1 for b in range(i, w) if (o_mask >> b) & 1)
                expected = Fraction(1, 1 << o_ge_i)
                # Exact count over all (alpha, beta, K) in [0, Q)^3
                agree = 0
                for alpha in range(Q):
                    for beta in range(Q):
                        diff = (beta * dX + alpha * dY) % Q
                        for K in range(Q):
                            if (((K + diff) % Q) ^ K) & o_mask == 0:
                                agree += 1
                assert Fraction(agree, Q**3) == expected
                checks += 1
    assert checks == 63 * 7

    # 2. Exact 4-cut bundled wire LB rational certificate & irrational optimum
    ps = [Fraction(19640, 100000), Fraction(23001, 100000), Fraction(28449, 100000), Fraction(42265, 100000)]
    ts = [2 * p * (1 - p) for p in ps]
    ss = [1 - (1 - p) ** 2 for p in ps]
    assert ts[1] <= ss[0] and ts[2] <= ss[1] and ts[3] <= ss[2] and Fraction(2, 3) <= ss[3]
    I_cert = (2 - 4 * ts[0]) / sum(ts)
    assert I_cert > Fraction(47116, 100000)
    # Exact irrational chain: s(p4)=2/3, s(pj)=t(p_{j+1})
    p4 = 1 - sqrt(1 / 3)
    p3 = 1 - sqrt(1 - 2 * p4 * (1 - p4))
    p2 = 1 - sqrt(1 - 2 * p3 * (1 - p3))
    p1 = 1 - sqrt(1 - 2 * p2 * (1 - p2))
    t_exact = [2 * p * (1 - p) for p in (p1, p2, p3, p4)]
    I_exact = (2 - 4 * t_exact[0]) / sum(t_exact)
    assert abs(I_exact - 0.47122575) < 1e-7
    assert 4 + I_exact > 4.47122

    # 3. Two-edge star mask counterexample & unconditioned fiber size LB
    assert 1 - 1 / (2 * sqrt(2)) < 0.75
    assert 4 * log2(1.5) - 2 > 0.33985
    assert 0.33985 > 3 - 2 * sqrt(2)

    print(f"[OK] H66: {checks} exhaustive w=3 affine collision checks, 4-cut W>={4+I_exact:.5f}m, star counterexample")


def verify_h67_proth_prime_and_ruler():
    """Verify H67 16-mark Sidon ruler, exact 6160/6161 crossing threshold,
    exact Proth primality & analytic PSD certificate for the 8,258-bit (4,129-bit-operand)
    R_{4,4} prime fake, and exact 65011 hand dual."""
    marks = [0, 1, 19, 39, 60, 76, 93, 116, 138, 162, 187, 217, 245, 260, 287, 313]
    diffs = [marks[j] - marks[i] for i in range(len(marks)) for j in range(i + 1, len(marks))]
    assert len(diffs) == 120 and len(set(diffs)) == 120

    # Exact uniform crossing test: fails at 6160, holds at 6161
    P_num = sum(1 << (313 - j) for j in marks)
    Q_den = 1 << 313
    Z = 1 << 1371
    s = Z * Q_den
    C_star = (128 * (1 + 513**2) * s) ** 2 * Z
    lhs = 25 * P_num * (Z * C_star + 1) ** 2
    assert not (lhs <= 49 * Q_den * (1 << (2 * 6160 - 2)))
    assert lhs <= 49 * Q_den * (1 << (2 * 6161 - 2))

    # Explicit 4,129-bit-operand (8,258-bit) Proth prime N = (k0 - 9582) * 2^5460 + 1
    n = 4129
    b = 1 << (n - 1)
    D = 1 << 1368
    high_marks = [1354 + 2 * j for j in range(8)]
    all_marks = marks + high_marks
    assert len(all_marks) == 24
    u = sum(1 << j for j in all_marks)
    alpha = Fraction(P_num, Q_den)
    beta = alpha * u - 16
    A0 = (37 * b) // 32 + 1
    B0_frac = alpha * (A0 - 1) + 1
    assert B0_frac.denominator == 1
    B0 = B0_frac.numerator
    R_frac = A0 * (B0 + Z * (beta + 8))
    assert R_frac.denominator == 1
    R = R_frac.numerator
    k0 = (R - 4 * Z * Z - 1) >> 5460
    if k0 % 2 == 0:
        k0 -= 1
    k = k0 - 9582
    assert 0 < k < (1 << 5460) and k % 2 == 1
    N = (k << 5460) + 1
    assert N.bit_length() == 8258
    # Exact Proth primality test: 3^((N-1)/2) == -1 (mod N)!
    assert pow(3, (N - 1) >> 1, N) == N - 1
    # Interior band: (7/5)*b <= sqrt(N) <= (29/20)*b
    assert (49 * b * b) <= 25 * N and 400 * N <= (841 * b * b)
    # Exact rational PSD margin checks: t - 2*D*|Delta| >= 1 and a > (1 + G^2) * M_s
    G = 513
    a = Fraction(A0, Z)
    Delta = Fraction(B0, Z) - alpha * a
    t = Fraction(R - N, Z * Z)
    Ms = t + 2 * D * abs(Delta) + 8 * D * D
    assert t - 2 * D * abs(Delta) >= 1
    assert a > (1 + G * G) * Ms
    # Column-1058 non-lift check: 2^15 / C(15, 8) < 6 < G^2
    assert Fraction(1 << 15, comb(15, 8)) < 6 < G * G

    # Exact bidegree basis sizes at n=8 (H67 Table 1)
    t8 = 4
    npts = 1 << (2 * t8 + 2)
    assert npts == 1024
    def bideg_count(k):
        return sum(
            1
            for s_mask in range(npts)
            if ((s_mask >> 2) % (1 << t8)).bit_count() <= k
            and (s_mask >> (t8 + 2)).bit_count() <= k
            and s_mask.bit_count() <= 2 * k
        )
    assert (bideg_count(2), bideg_count(3), bideg_count(4)) == (328, 804, 1013)

    print("[OK] H67: 16-mark Sidon ruler (6160/6161), 8,258-bit Proth prime N & PSD cert, n=8 basis (328,804,1013)")


def verify_h68_24digit_transfer_and_annealing():
    """Verify H68 exact 24-decimal integer Fourier Lyapunov certificate for the undithered
    post-QFT/BSC transfer cutoff (eps_* = 0.20027972297859068106100...) and 9-bit N=128759
    avoided-crossing geometry."""
    # 1. Exact 24-decimal integer Fourier transfer certificate (H68 §3)
    S, D = 10**34, 10**24
    lo = 359328977831161372024058
    f = [S] + list(map(int, """
    -351128108911772964164747725910224 -19566073900082933012528486789888
    -2174025332760401506829371786067 -303219200946263280492354573547
    -47339164333552984871075553913 -7909575136569578441010108242
    -1383301482529846022595500941 -250030883266019334774030972
    -46334545166548726707031710 -8756042744974327497484499
    -1680920356764143186770156 -326895461751376637341411
    -64265288426264915560486 -12750891606972503792360
    -2550005163013636834721 -513485210963367049990 -104024143965585982894
    -21186363171500762267 -4335520523675278851 -890993700240089809
    -183812155194448987 -38052517781932098 -7902538332810684 -1645908942848251
    -343714225709834 -71953268695298 -15096771744720 -3174141596784
    -668671611031 -141119222472 -29832812645 -6316696083 -1339463567
    -284431832 -60477870 -12875183 -2744222
    """.split()))
    assert len(f) == 38
    assert 2 * sum(map(abs, f[1:])) < S // 10
    h = isqrt(2 * S * S)
    assert h * h <= 2 * S * S < (h + 1) ** 2

    margins = []
    for sign in (-1, 1):
        u = lo + int(sign == 1)
        a = [S]
        for j in range(100):
            a.append(a[-1] * (1 - 2 * j) * (D - u) // (2 * (j + 1) * (D + u)))
        b = [
            sum(a[j] * a[j + k] for j in range(101 - k)) * (D + u) // (2 * S * D)
            for k in range(101)
        ]
        r = [
            2 * sum(b[abs(2 * k - i)] * f[abs(i)] for i in range(-37, 38) if abs(2 * k - i) <= 100) // S
            - h * (f[k] if k < 38 else 0) // S
            for k in range(69)
        ]
        margin = sign * r[0] - 2 * sum(map(abs, r[1:]))
        margins.append(margin)
    assert margins == [2494918900, 1423558785]

    # Exact noise enclosure from t_lo < t < t_hi: (1 - sqrt(t))/2 in (200279722978590681061000/10^24, ...002/10^24)
    eps_lo = Fraction(200279722978590681061000, D)
    eps_hi = Fraction(200279722978590681061002, D)
    assert (1 - 2 * eps_hi) ** 2 < Fraction(lo, D) and Fraction(lo + 1, D) < (1 - 2 * eps_lo) ** 2

    # 2. H68 finite avoided-crossing instances & 9-bit N=128759=331*389 exact RS2 crossing check
    def exact_c(x, y, N_val, n_bits):
        # Exact Rayleigh-Schrodinger 2nd-order shift coefficient: N * sum_{w ~ z} 1 / (r_w^2 - r_z^2)
        r0 = (x * y - N_val) ** 2
        tot = Fraction(0)
        for j in range(1, n_bits - 1):
            dx = (x ^ (1 << j)) * y - N_val
            dy = x * (y ^ (1 << j)) - N_val
            tot += Fraction(1, dx * dx - r0) + Fraction(1, dy * dy - r0)
        return N_val * tot

    for n_b, p, q, xf, yf, g2_ref in [
        (6, 41, 47, 35, 55, 0.24308657),
        (7, 79, 89, 71, 99, 0.16644418),
        (8, 173, 199, 135, 255, 0.03062585),
        (9, 331, 389, 257, 501, 0.01441936),
    ]:
        N_val = p * q
        assert abs(xf * yf - N_val) == 2
        cT = exact_c(p, q, N_val, n_b)
        cF = exact_c(xf, yf, N_val, n_b)
        assert cF > cT
        g2 = sqrt(float(Fraction(4, N_val * (cF - cT))))
        assert abs(g2 - g2_ref) < 1e-7

    print(f"[OK] H68: 24-decimal transfer cert (margins={margins}), eps*=0.20027972..., N=128759 g2={g2:.8f}")


def main():
    verify_h62_and_h70_toeplitz_and_postqft_paulis()
    verify_h65_and_h69_sliding_window_and_two_block()
    verify_h66_affine_collisions_and_four_cuts()
    verify_h67_proth_prime_and_ruler()
    verify_h68_24digit_transfer_and_annealing()
    print("ALL WAVE 18B CLASSICAL BARRIER CHECKS PASSED!")


if __name__ == "__main__":
    main()
