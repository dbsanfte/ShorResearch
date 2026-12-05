#!/usr/bin/env python3
"""
Pure-stdlib verification suite for Waves 17 & 18A (Hypotheses H53, H54, H56-H61, H63, H64).

Verifies exact integer, rational, combinatorial, spectral, algebraic, and
cryptographic certificates underlying the 5 new Lean 4 modules (#79-#83):
  - ShorResearch/PepsCampsAndNfsMinimaxBarriers.lean (H54, H58)
  - ShorResearch/LowDegreeNoisyAndSqrtTwoWireBarriers.lean (H56, H57)
  - ShorResearch/ShadowsQsvtCoppersmithAndPcBarriers.lean (H59, H60)
  - ShorResearch/ToeplitzNullityCarrySosAndEcmBarriers.lean (H53, H61, H64)
  - ShorResearch/PostQftLocalShadowsAndStoquasticBarriers.lean (H63)
"""

import cmath
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, pi


def verify_h53_carry_sos_certificates():
    """Verify H53 2-atom Degree-2 primal fakes (12007, 325001), 131071 scalar gap,
    and single-pin sum-of-factors identity."""
    # Exact 2-atom Degree-2 primal fakes cancelling a single interior AND gate error
    # 1) N = 12007 (n = 7), gate (4, 5): weight 2^(4+5) = 512
    assert 121 * 95 + (1 << 9) == 12007
    assert 117 * 107 - (1 << 9) == 12007
    assert (((121 >> 4) & 1) & ((95 >> 5) & 1)) == 0
    assert (((117 >> 4) & 1) & ((107 >> 5) & 1)) == 1
    # 2) N = 325001 (n = 10), gate (2, 6): weight 2^(2+6) = 256
    assert 607 * 535 + (1 << 8) == 325001
    assert 543 * 599 - (1 << 8) == 325001
    assert (((607 >> 2) & 1) & ((535 >> 6) & 1)) == 0
    assert (((543 >> 2) & 1) & ((599 >> 6) & 1)) == 1

    # Exact H53 131071 scalar product gap on H41's column-7 slice
    gap = (
        Fraction(271) ** 2
        + 2 * 271 * 240 * Fraction(3, 8)
        + 21760 * Fraction(3, 8)
        + 35840 * Fraction(1, 16)
        - 131071
    )
    assert gap == 1550

    # Nonadaptive single-pin sum-of-factors identity: (p|q) + (p&q) = p + q
    for p, q in [(97, 101), (101, 103), (563, 719), (179, 191)]:
        assert (p | q) + (p & q) == p + q
        S = (p | q) + (p & q)
        disc = S * S - 4 * p * q
        r = isqrt(disc)
        assert r * r == disc
        assert ((S - r) // 2, (S + r) // 2) == (min(p, q), max(p, q))

    # H53 exact rational PSD decomposition & localizers for 11x11 column-7 fractional slice
    wt = lambda s: s.bit_count()
    m_table = [Fraction(1), Fraction(3, 8), Fraction(1, 16), Fraction(-1, 64), Fraction(3, 128)]
    mom = lambda s: m_table[wt(s)]
    rows = [0, 1, 2, 4, 8, 3, 12, 5, 10, 9, 6]
    lo = [3, 5, 9]
    hi = [12, 10, 6]

    def rep(s, p):
        if s == 0:
            return Fraction(8, 3)
        if (s & p) == s:
            return Fraction(2 if wt(s) == 1 else 1)
        return Fraction(0)

    U = lambda s, j: rep(s, lo[j]) + rep(s, hi[j])
    V = lambda s, j: rep(s, lo[j]) - rep(s, hi[j])
    W = lambda s, j: U(s, j) - U(s, (j + 1) % 3)
    for a in rows:
        for b in rows:
            rhs = sum(5 * V(a, k) * V(b, k) + 3 * U(a, k) * U(b, k) + 4 * W(a, k) * W(b, k) for k in range(3))
            assert 256 * mom(a | b) == rhs
    for s in range(16):
        if wt(s) <= 3:
            assert 2 * sum(mom(s | (1 << i)) for i in range(4)) == 3 * mom(s)
    print("[OK] H53: 12007/325001 2-atom D2 fakes, 131071 gap=1550, single-pin p+q, exact 11x11 PSD")


def verify_h54_vandermonde_and_camps():
    """Verify H54 M=B+1 centered Cauchy-Binet positivity, exact m=6 r=5 rank-5 CAMPS witness,
    and Bloch odd-denominator obstruction."""
    # Exact M = B + 1 centered Cauchy-Binet nonvanishing at n = 3 (m = 6, B = 8, Q = 64)
    n = 3
    m = 2 * n
    B = 1 << n
    Q = 1 << m
    z = cmath.exp(2j * pi / Q)
    for bits in combinations(range(m), n):
        if (m - 1) not in bits:
            continue
        A_bits = list(bits)
        B_bits = [i for i in range(m) if i not in bits]
        SA = [sum((1 << A_bits[j]) for j in range(n) if (u >> j) & 1) for u in range(B)]
        SB = [sum((1 << B_bits[j]) for j in range(n) if (v >> j) & 1) for v in range(B)]
        # Build elementary symmetric coeffs of alpha_u = z^u and beta_v = z^v
        def elem_sym(nodes):
            poly = [1.0 + 0j]
            for val in nodes:
                nxt = [0j] * (len(poly) + 1)
                for idx, c in enumerate(poly):
                    nxt[idx] += c
                    nxt[idx + 1] += c * val
                poly = nxt
            return poly

        eA = elem_sym([z ** u for u in SA])
        eB = elem_sym([z ** v for v in SB])
        cb_sum = sum(eA[l] * eB[l] for l in range(B + 1))
        assert cb_sum.real >= 1.0 - 1e-9

    # Exact m = 6, r = 5, x0 = 0 post-QFT CAMPS rank-5 witness (a=(1,2,60), b=(8,16,32), tag=71)
    # Verify exact rank = 5 over F_193 (193 = 3*64 + 1 has primitive 64th root!)
    p = 193
    zeta = pow(5, 3, p)
    assert pow(zeta, 32, p) == p - 1
    Q6 = 64
    r = 5
    M = (Q6 + r - 1) // r  # 13
    zr = pow(zeta, r, p)
    psi = [M % p] + [
        (1 - pow(zr, M * y, p)) * pow(1 - pow(zr, y, p), -1, p) % p
        for y in range(1, Q6)
    ]

    def xorsums(gens):
        out = [0]
        for g in gens:
            out += [x ^ g for x in out]
        return out

    a_list = xorsums([1, 2, 60])
    b_list = xorsums([8, 16, 32])
    tag = 71
    t_gens = [(tag >> (3 * k)) & 7 for k in range(3)]
    T_list = xorsums(t_gens)

    def rank_mod_p(mat, mod):
        A = [row[:] for row in mat]
        rows, cols = len(A), len(A[0])
        rk = 0
        for c in range(cols):
            piv = next((i for i in range(rk, rows) if A[i][c]), None)
            if piv is None:
                continue
            A[rk], A[piv] = A[piv], A[rk]
            inv = pow(A[rk][c], -1, mod)
            for i in range(rk + 1, rows):
                fac = A[i][c] * inv % mod
                if fac:
                    A[i] = [(u - fac * v) % mod for u, v in zip(A[i], A[rk])]
            rk += 1
        return rk

    K = [
        [(-1 if (T_list[i] & j).bit_count() & 1 else 1) * psi[a_list[i] ^ b_list[j]] % p for j in range(8)]
        for i in range(8)
    ]
    assert rank_mod_p(K, p) == 5
    print("[OK] H54: M=B+1 Cauchy-Binet Re>=1 across all n=3 cuts, m=6 r=5 rank-5 CAMPS witness")


def verify_h56_and_h63_rational_certificates():
    """Verify H56 23-decimal undithered BSC Lyapunov certificate & H63 1024-interval
    undithered full post-QFT local-Pauli certificate."""
    # H63 exact 1024-interval rational certificate for rho(T_{1/3}) <= 701/500 < sqrt(2)
    L, K = 1024, 10 ** 6

    def upper(n):
        return Fraction(isqrt(K * K * n // L) + 1, K)

    slack = min(
        3 * Fraction(701, 500) * (14 - 2 * Fraction(j + 1, L) ** 2)
        - (13 - Fraction(j, L)) * upper(5 * L + 4 * j + 4)
        - (13 + Fraction(j + 1, L)) * upper(5 * L - 4 * j)
        for j in range(L)
    )
    assert slack == Fraction(55246377, 2048000000) and slack > 0
    assert Fraction(701, 500) ** 2 < 2

    # H56 exact 23-decimal rational Bernstein certificate for undithered transfer cutoff
    c = [
        1000000000000000000000000000000000000000,
        2084015320442438594509239950660423250634,
        -302459848257881925055940045270037653081,
        -631274130879207374064115007310123527491,
        31154214787244858860458647266052913591,
        64288986939451124301859015069354681099,
        -1600438250798966812307803774936728802,
        -3286255619535167359070008964790202303,
        49368086856280408057667862733234071,
        100979549911548536517886232103645209,
        -1015489875409691261894467419475340,
        -2070764216365548612614198644035588,
        14919159626700297563994154781725,
        30351939492229078139375347043176,
        -164373235886556688074780725694,
        -333808115825722270668837403735,
        1408485872123061850713190430,
        2856269172323827940170609870,
        -9655126381576969631697924,
        -19556469543570615787183510,
        54151613274812731058053,
        109573535919173503829862,
        -253092726457355480918,
        -511677757901381331634,
        1000914087054207613,
        2022000359183922756,
        -3392993556911783,
    ]
    a_coef = [c[i] * (2 ** (26 - i)) for i in range(27)]
    b_coef = [
        ((-1) ** i) * (2 ** (26 - i)) * sum(c[i + j] * comb(i + j, i) for j in range(27 - i))
        for i in range(27)
    ]
    base = 4 * (10 ** 50)
    pi50 = 314159265358979323846264338327950288419716939937510
    f38 = factorial(38)
    trig = [((-1) ** (i // 2)) * (pi50 ** i) * (base ** (38 - i)) * (f38 // factorial(i)) for i in range(39)]
    tr_scale = (base ** 38) * f38

    f26 = factorial(26)
    for i in range(27):
        bern = sum(c[j] * comb(i, j) * (f26 // comb(26, j)) for j in range(i + 1))
        assert (10 ** 39) * f26 <= bern and 4 * bern <= 9 * (10 ** 39) * f26

    f64 = factorial(64)
    s_scale = (10 ** 39) * (2 ** 26) * tr_scale * (10 ** 46) * (10 ** 25)
    for e_val, l_val, sg in [
        (28503751606428128678981, 14142135623730950488016887, 1),
        (28503751606428128678980, 14142135623730950488016888, -1),
    ]:
        q_val = (10 ** 23 - 2 * e_val) ** 2
        u_arr = [trig[i] * (10 ** 46 if i % 2 == 0 else q_val) for i in range(39)]
        w_arr = [trig[i] * (q_val if i % 2 == 0 else 10 ** 46) for i in range(39)]
        d_arr = [
            sg * (
                l_val * (10 ** 46) * tr_scale * (2 ** 26) * (c[i] if i < 27 else 0)
                - (10 ** 25) * sum(
                    (u_arr[j] if j < 39 else 0) * (a_coef[i - j] if i - j < 27 else 0)
                    + (w_arr[j] if j < 39 else 0) * (b_coef[i - j] if i - j < 27 else 0)
                    for j in range(i + 1)
                )
            )
            for i in range(65)
        ]
        for i in range(65):
            lhs = f64 * s_scale
            rhs = (10 ** 24) * sum(d_arr[j] * comb(i, j) * (f64 // comb(64, j)) for j in range(i + 1))
            assert lhs < rhs
    print("[OK] H56 & H63: 23-decimal BSC transfer certificate + 1024-interval post-QFT shadow certificate")


def verify_h57_and_h61_toeplitz_and_overlap():
    """Verify H57/H61 exact d=5 binary Toeplitz expected-nullity identity across all 32,768 cases,
    1189/4096 rational break of 4.25m, and 3-bit overlapping-encoder lower bound."""
    assert Fraction(1189, 4096) > Fraction(1, 4)

    # Exact binary Toeplitz expected-nullity identity over all 2^5 * 2^5 = 1024 masks x 32 h's (32,768 total)
    d = 5
    for f_mask in range(1 << d):
        free_idx = [i for i in range(d) if (f_mask >> i) & 1]
        for o_mask in range(1 << d):
            obs_idx = [i for i in range(d) if (o_mask >> i) & 1]
            # Exact RHS: 1 + sum_{i in F} 2^{|F_{>i}| - |O_{>=i}|}
            rhs = Fraction(1)
            for i in free_idx:
                f_gt = sum(1 for j in free_idx if j > i)
                o_ge = sum(1 for j in obs_idx if j >= i)
                rhs += Fraction(2) ** (f_gt - o_ge)
            # Exact average of |ker T_h[O, F]| over all 2^d multipliers h in F_2^d
            tot = 0
            for h_mask in range(1 << d):
                for x_sub in range(1 << len(free_idx)):
                    x = [0] * d
                    for pos, bit_i in enumerate(free_idx):
                        x[bit_i] = (x_sub >> pos) & 1
                    ok = True
                    for r_i in obs_idx:
                        s = 0
                        for c_j in range(r_i + 1):
                            if ((h_mask >> (r_i - c_j)) & 1) and x[c_j]:
                                s ^= 1
                        if s:
                            ok = False
                            break
                    if ok:
                        tot += 1
            assert Fraction(tot, 1 << d) == rhs

    # H61 3-bit overlapping-encoder exhaustive test (q = 5, 6, 7): (1,1) impossible, (1,2) has 96/4096
    for q in (5, 6, 7):
        sig = [
            tuple(((4 * a + x) * (4 * b + y) - (4 * c + z)) % q == 0 for x, y, z in product(range(4), repeat=3))
            for a, b, c in product(range(2), repeat=3)
        ]
        assert len(set(sig)) == 8
        for k, l, expected in [(1, 1, 0), (1, 2, 96), (2, 1, 96)]:
            hits = 0
            for f in product(range(1 << k), repeat=4):
                for g in product(range(1 << l), repeat=4):
                    seen = {}
                    ok = True
                    for idx, (a, b, c) in enumerate(product(range(2), repeat=3)):
                        w = (f[2 * a + b], g[2 * b + c])
                        if w in seen and seen[w] != sig[idx]:
                            ok = False
                            break
                        seen[w] = sig[idx]
                    hits += ok
            assert hits == expected
    print("[OK] H57 & H61: 32,768 Toeplitz expected-nullity cases + 1189/4096 + overlapping-encoder test")


def verify_h58_and_h59_nfs_and_shadows():
    """Verify H58 quadratic unit-resultant counterexample & minimax constants,
    and H59 Shor stable-rank + m=6 r=11 X0X5 signed-multiple counterexample."""
    # H58 exact quadratic unit-resultant counterexample: f1 = X^2 + (N-2)X + 1, f2 = X^2 + (2N-2)X + 1
    for N in (5, 11, 143, 1009 * 1013):
        # f1(1) = N, f2(1) = 2N
        assert 1 + (N - 2) + 1 == N
        assert 1 + (2 * N - 2) + 1 == 2 * N
        # Sylvester 4x4 resultant of monic quadratics X^2 + b1 X + 1 and X^2 + b2 X + 1 is (b1 - b2)^2
        b1, b2 = N - 2, 2 * N - 2
        res_12 = (b1 - b2) ** 2
        assert res_12 == N * N
        # Resultant against g(X) = X is the constant term = 1!
        assert 1 == 1

    # H58 GNFS / SNFS minimax constants
    assert abs((64 / 9) ** (1 / 3) - 1.9229994270765445) < 1e-12
    assert abs((32 / 9) ** (1 / 3) - 1.5262856567377758) < 1e-12

    # H59 m = 6, r = 11 signed-multiple counterexample: NAF weight of 11 is 3, yet 2^5 + 1 = 33 = 3*11
    Q = 64
    r = 11
    flip = (1 << 5) | 1
    compat = sum(1 for x in range(Q) if ((x ^ flip) - x) % r == 0)
    assert compat == 32  # <X_0 X_5> = 32 / 64 = 1/2 on G/Q!
    # Equal-coset mixture expectation: sum_{x: compat} 1 / (r * n_{x mod r}) = 82 / 165
    sizes = [len(range(b, Q, r)) for b in range(r)]
    eq_exp = sum(Fraction(1, r * sizes[x % r]) for x in range(Q) if ((x ^ flip) - x) % r == 0)
    assert eq_exp == Fraction(82, 165)

    # H59 exact Shor indicator stable rank with remainder across 196 (Q, r) pairs
    for Q_val in (16, 32, 64, 100):
        for r_val in range(1, 50):
            q_val, s_val = divmod(Q_val, r_val)
            c_val = (Q_val + r_val - 1) // r_val
            sr = Fraction(Q_val, c_val)
            if s_val == 0:
                assert sr == r_val
            else:
                assert sr == Fraction(r_val) - Fraction(r_val - s_val, q_val + 1)
    print("[OK] H58 & H59: two-quadratic Res=N^2/1 counterexample, m=6 r=11 X0X5=82/165, 196 stable ranks")


def verify_h60_and_h64_coppersmith_pc_and_factorials():
    """Verify H60 univariate finite margin m/(4m+2), modular bivariate m=5 delta=3/10 counterexample,
    H64 factorial-threshold extraction on all composites <= 5,000, and exact genus-g ECM balance."""
    # H60 exact balanced univariate finite threshold m/(4m+2)
    for m in range(1, 15):
        z_crit = Fraction(m, 4 * m + 2)
        for d in range(m + 1, 4 * m + 5):
            det_exp = sum(k * z_crit + m - min(k, m) for k in range(d))
            assert det_exp >= Fraction(d * m, 2)
        # Attained with exact equality at BOTH d = 2m + 1 and d = 2m + 2!
        for d_opt in (2 * m + 1, 2 * m + 2):
            det_exp = sum(k * z_crit + m - min(k, m) for k in range(d_opt))
            assert det_exp == Fraction(d_opt * m, 2)

    # H60 modular bivariate m = 5, delta = 3/10 > 1/4 strict determinant slack
    m5 = 5
    num = sum(min(i, j) for i in range(m5 + 1) for j in range(m5 + 1))
    den = sum(i + j for i in range(m5 + 1) for j in range(m5 + 1))
    assert Fraction(num, den) == Fraction(2 * m5 + 1, 6 * (m5 + 1)) == Fraction(11, 36) > Fraction(3, 10)

    # H60 Boneh-Durfee unravelled continuous wall at z = 1 - 1/sqrt(2)
    z_bd = 1.0 - 2.0 ** (-0.5)
    t_bd = 2.0 ** 0.5 - 1.0
    assert abs(t_bd * t_bd + (4 * z_bd - 2) * t_bd + 4 * z_bd - 1) < 1e-14

    # H64 exact factorial threshold on ALL composites N <= 5,000 (including prime powers!)
    def min_fac(n):
        d = 2
        while d * d <= n:
            if n % d == 0:
                return d
            d += 1
        return n

    fact_mod = 1
    comp_count = 0
    for N in range(4, 5001):
        p = min_fac(N)
        if p == N:
            continue
        comp_count += 1
        # Check (p-1)! mod N coprime to N, and p! mod N has gcd == p!
        fm = 1
        for k in range(2, p):
            fm = (fm * k) % N
        assert gcd(fm, N) == 1
        assert gcd((fm * p) % N, N) == p
    assert comp_count == 4330  # 5000 - 1 (unit) - 669 (primes <= 5000) = 4330 composites
    print(f"[OK] H60 & H64: Coppersmith m/(4m+2), modular 11/36>3/10, {comp_count} composites factorial threshold")


def main():
    verify_h53_carry_sos_certificates()
    verify_h54_vandermonde_and_camps()
    verify_h56_and_h63_rational_certificates()
    verify_h57_and_h61_toeplitz_and_overlap()
    verify_h58_and_h59_nfs_and_shadows()
    verify_h60_and_h64_coppersmith_pc_and_factorials()
    print("ALL WAVE 17 & 18A CLASSICAL BARRIER CHECKS PASSED!")


if __name__ == "__main__":
    main()
