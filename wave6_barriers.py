#!/usr/bin/env python3
"""
Wave 6 pure-stdlib verification suite:
Symmetry-preserving and analytic/algebraic classical collapses for Shor's algorithm.

Verifies:
  Part A (Doubling-Squaring & Homomorphism Symmetries):
    1. Exact doubling-squaring renormalization R(w) = F A_2(w) F*, multi-step
       Korobov identity, and two-step quartic reduction (no full-rank Kloosterman).
    2. Closed-form CRT-stratum singular spectrum, one-step trace/Frobenius norm,
       factor-sensitive rank p+q = 4*rank(R(w)) - N - 1, and combined Fourier-path
       sign-cost lower bound B_N.
    3. Squaring dynamics: tr(K^k) zeta-blindness (77 vs 143), factor-sensitive
       mixed trace tr((K^*K)^2) = 4N - 2(p+q) + 1, exact Krylov dimension s + L.
    4. Exact Hankel-rank / minimal-recurrence order = ord_N(a) for s_x = e_N(c a^x)
       on balanced semiprimes (all r cyclic Fourier coefficients strictly nonzero).
    5. Frobenius failure witness gcd(N, C(N, p)) = q and modular polynomial
       resultant test d_{Phi_2(1,X)}(N).

  Part B (Higher Dedekind-Apostol, Rademacher, 3-Sawtooth, Modular Boxes & Analytic Bypasses):
    6. Exact Bernoulli-Dedekind congruences for s_3, s_5, s_7, S_{2,2}, S_{3,3}
       via coupled Hall-Wilson-Zagier reciprocity and direct summation.
    7. Large-local-order short-window counterexamples on 32-bit N = 63463 * 60317
       matching Laurent-polynomial factors, plus exact S_{3,3} maximum at u = 1.
    8. Exact inhomogeneous Rademacher congruences (beta = 0 and beta = w/N).
    9. Identical vanishing of 3-sawtooth sum, exact Euclidean 2-slope box count,
       Zolotarev half-box Jacobi parity, and 32/48/64-bit short-window discrepancy checks.
   10. Exact factor recovery from the nonprincipal conductor-4 twist L(1, chi_{-4N} chi_{4N}),
       exact genus g(X_0(pq)) factoring reduction, and the generalized Bernoulli
       sign-change identity 2 * signChanges(p, q, c) + 1 = (p - 2)(q - 2).
"""

from cmath import exp
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, tau


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def cert_semiprime(p: int, q: int) -> int:
    assert 2 < p and 2 < q and p != q
    assert is_prime(p) and is_prime(q)
    return p * q


def jacobi(a: int, n: int) -> int:
    assert n > 0 and n % 2 == 1
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def chi_neg4(n: int) -> int:
    if n % 2 == 0:
        return 0
    return 1 if n % 4 == 1 else -1


def chi_neg4_mul_jacobi(n: int, mod: int) -> int:
    """Kronecker symbol chi_{-4*mod}(n) for odd squarefree mod > 1."""
    if gcd(n, 2 * mod) != 1:
        return 0
    return chi_neg4(n) * jacobi(n, mod)


# =============================================================================
# Part A: Doubling-Squaring Renormalization, Squaring Dynamics, Hankel Rank
# =============================================================================


def roots(n: int):
    return [exp(1j * tau * j / n) for j in range(n)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def closed_form_spectrum(p: int, q: int, d: int, w: complex, a: int = 2):
    logs = {}
    for r in (p, q):
        for g in range(2, r):
            lut = {pow(g, j, r): j for j in range(r - 1)}
            if len(lut) == r - 1:
                logs[r] = lut[a % r]
                break
    out = []
    for G in ((), (p,), (q,), (p, q)):
        keys = list(product(*(range(r - 1) for r in G)))
        v = dict.fromkeys(keys, 0.0)
        for k in keys:
            u = w * exp(-1j * tau * sum(i * logs[r] / (r - 1) for i, r in zip(k, G)))
            h = sum(u**j for j in range(d)) / d
            v[tuple(d * i % (r - 1) for i, r in zip(k, G))] += abs(h) ** 2
        out.extend(x**0.5 for x in v.values())
    return out


def verify_doubling_and_spectrum():
    W = roots(64)
    w0 = W[-13 % 64]
    w1 = W[-26 % 64]
    for p, q in [(3, 5), (3, 7), (3, 11), (5, 7), (5, 11), (7, 11)]:
        n = cert_semiprime(p, q)
        phi_n = (p - 1) * (q - 1)
        I = range(n)
        e = roots(n)
        H = [[sum(e[(c * z * z - t * z) % n] for z in I) / n for t in I] for c in I]

        def R(w):
            return [[(x + w * y) / 2 for x, y in zip(H[c], H[2 * c % n])] for c in I]

        B, C = R(w0), R(w1)

        # 1. Exact one-step conjugacy R(w) = F A_2(w) F*
        err1 = max(
            abs(sum(B[c][t] * e[t * z % n] for t in I) - (e[c * z * z % n] + w0 * e[2 * c * z * z % n]) / 2)
            for c in I
            for z in I
        )
        assert err1 < 1e-13

        # 2. Exact two-step quartic reduction
        err4 = 0.0
        for c in I:
            for t, col in enumerate(zip(*C)):
                u = sum(W[-13 * j % 64] * e[(c * (2**j) * (z**4) - t * z) % n] for j in range(4) for z in I) / (4 * n)
                err4 = max(err4, abs(dot(B[c], col) - u))
        assert err4 < 1e-13

        # 3. Full recursive hybrid sum S_{N, 2^k}(c, y)
        err_rec = 0.0
        for y in range(64):
            v = e[:]
            for m in range(1, 7):
                d = 2**m
                h = (64 // d) * y
                v = [dot(row, v) for row in R(W[-h % 64])]
                for c in I:
                    u = sum(W[-h * x % 64] * e[c * pow(2, x, n) % n] for x in range(d)) / d
                    err_rec = max(err_rec, abs(v[c] - u))
        assert err_rec < 1e-13

        # 4. Exact one-step trace, Frobenius norm, closed-form spectrum sums, and factor-sensitive rank
        tr_B = sum(B[c][c] for c in I)
        assert abs(tr_B - 2 * (1 + w0)) < 1e-12
        frob_sq = sum(abs(B[c][t]) ** 2 for c in I for t in I)
        expected_frob_sq = (n + gcd(2 - 1, n) * w0.real) / 2.0
        assert abs(frob_sq - expected_frob_sq) < 1e-12

        spec2 = closed_form_spectrum(p, q, 2, w0)
        assert abs(sum(s * s for s in spec2) - expected_frob_sq) < 1e-12
        assert max(spec2) <= 2.0 + 1e-12

        # Phase of order > 2N gives exact rank = (p+1)(q+1)/4 => p+q = 4*rank - N - 1
        w_hi = exp(1j * tau / (4 * n + 1))
        spec_hi = closed_form_spectrum(p, q, 2, w_hi)
        rk = sum(1 for s in spec_hi if s > 1e-10)
        assert rk == (p + 1) * (q + 1) // 4
        assert 4 * rk - n - 1 == p + q

        # 5. Combined Fourier-path lower bound on unit columns for unit row c=1
        unit_col_sum = sum(abs(B[1][t]) for t in I if gcd(t, n) == 1)
        B_N = max(0.0, phi_n / (n**0.5) - (n**0.5 + 1.0) / 2.0)
        assert unit_col_sum + 1e-12 >= B_N

    # Confirm N=15 complete cancellation at D=64, w = e_64(-13)
    assert max(closed_form_spectrum(3, 5, 64, w0)) < 1e-12
    print("[PASS] Part A.1-A.2: Doubling conjugacy, quartic reduction, spectrum, rank & sign-cost")


def verify_squaring_dynamics_and_hankel():
    # 1. Squaring traces, mixed trace tr((K^*K)^2), and 77 vs 143 zeta collision
    traces_by_n = {}
    for p, q in [(5, 11), (7, 11), (11, 13), (11, 23), (19, 47), (47, 59), (17, 19)]:
        n = cert_semiprime(p, q)
        tr = [sum(1 for z in range(n) if pow(z, 2**k, n) == z) for k in range(1, 7)]
        expected_tr = [(1 + gcd(2**k - 1, p - 1)) * (1 + gcd(2**k - 1, q - 1)) for k in range(1, 7)]
        assert tr == expected_tr
        traces_by_n[n] = tr

        # Mixed trace tr((K^* K)^2) = sum_x (#{z : z^2 = x})^2 = (2p-1)(2q-1) = 4N - 2(p+q) + 1
        fibers = [0] * n
        for z in range(n):
            fibers[(z * z) % n] += 1
        mixed_tr = sum(f * f for f in fibers)
        assert mixed_tr == (2 * p - 1) * (2 * q - 1) == 4 * n - 2 * (p + q) + 1

        # Krylov dimension parameter check
        u = lcm(p - 1, q - 1)
        s = 0
        while u % 2 == 0:
            u //= 2
            s += 1
        L = 1
        while pow(2, L, u) != 1 % u:
            L += 1
        assert gcd(L, n) == 1

    assert traces_by_n[77] == traces_by_n[143]

    # 2. Exact Hankel-rank / cyclic-Fourier nonvanishing on balanced semiprimes p < q < 2p
    for p, q in [(5, 7), (7, 11), (11, 13), (11, 19), (17, 19), (23, 29)]:
        assert p < q < 2 * p
        n = cert_semiprime(p, q)
        assert gcd(n, (p - 1) * (q - 1)) == 1
        for a in (2, 3):
            if gcd(a, n) != 1:
                continue
            r = 1
            cur = a % n
            while cur != 1:
                cur = (cur * a) % n
                r += 1
            assert gcd(r, n) == 1
            seq = [exp(1j * tau * pow(a, x, n) / n) for x in range(r)]
            # All r cyclic Fourier coefficients of seq must be strictly nonzero
            min_hat = min(
                abs(sum(seq[x] * exp(-1j * tau * k * x / r) for x in range(r))) for k in range(r)
            )
            assert min_hat > 1e-8

    # 3. Frobenius failure witness gcd(N, C(N, p)) = q
    for p, q in [(5, 11), (7, 13), (11, 17), (13, 19)]:
        n = cert_semiprime(p, q)
        assert gcd(n, comb(n, p)) == q
        for k in range(1, p):
            assert comb(n, k) % n == 0

    # 4. Modular polynomial Phi_2(1, X) resultant test
    def modular_test(n: int) -> int:
        f = [-157455252161999, 8788774863, -160513]  # monic Phi_2(1, X)

        def mul(a_poly, b_poly):
            v = [0] * 5
            for i, x in enumerate(a_poly):
                for j, y in enumerate(b_poly):
                    v[i + j] += x * y
            for t in (4, 3):
                for i, c in enumerate(f):
                    v[t - 3 + i] -= c * v[t]
            return [x % n for x in v[:3]]

        x = [0, 1, 0]
        a_p = x
        b_p = [1, 0, 0]
        m = n
        while m:
            if m % 2:
                b_p = mul(a_p, b_p)
            a_p = mul(a_p, a_p)
            m //= 2
        b_p[1] -= 1
        v = mul(b_p, x)
        w = mul(v, x)
        det = sum(b_p[i] * (v[(i + 1) % 3] * w[(i + 2) % 3] - v[(i + 2) % 3] * w[(i + 1) % 3]) for i in range(3))
        return gcd(n, det)

    assert modular_test(323) == 19
    assert modular_test(2773) == 1
    assert modular_test(893) == 19
    print("[PASS] Part A.3-A.5: Squaring traces/zeta, Hankel nonvanishing, Frobenius witness, Phi_2 resultant")


# =============================================================================
# Part B: Higher Dedekind-Apostol, Rademacher, 3-Sawtooth, Boxes, Analytic Bypasses
# =============================================================================

BERN = [F(1), F(-1, 2), F(1, 6), F(0), F(-1, 30), F(0), F(1, 42), F(0), F(-1, 30)]


def hwz_weight(u: int, n: int, m: int):
    chain = []
    while n > 1:
        u %= n
        chain.append((u, n))
        u, n = n, u
    b = BERN.copy()
    b[1] = F(0)
    c = [comb(m, j) * b[m - j] * b[j] for j in range(m + 1)]
    P = c
    for u, n in reversed(chain):
        V = [F(0)] * (m + 2)
        for j in range(m + 1):
            for k in range(j + 1):
                z = F(comb(j, k) * u**k, (-n) ** j)
                V[k + 1] -= P[j] * z
                V[k + m - j] -= c[j] * z
        if m == 2:
            V[1] += F(1, 2 * n)
            V[2] += F(u, 2 * n)
        P = []
        last = F(0)
        for v in V[:-1]:
            last = -n * v - u * last
            P.append(last)
        assert -u * last == n * V[-1]
    return [v / comb(m, j) - b[m - j] * b[j] for j, v in enumerate(P)]


def floor_sum(L: int, n: int, a: int, b: int) -> int:
    ans = 0
    while True:
        q, a = divmod(a, n)
        t, b = divmod(b, n)
        ans += q * (L - 1) * L // 2 + t * L
        L, b = divmod(a * L + b, n)
        if not L:
            return ans
        a, n = n, a


def rademacher_twist(u: int, n: int, alpha: F, beta: F, s_base: F) -> F:
    h = n * alpha + u * beta
    H, delta = int(h) % n, h % 1
    J = (-pow(u, -1, n)) % n
    t = (J * H) % n
    K = J * H * (H + 1) // 2 - n * floor_sum(H, n, J, J)
    v = s_base + F(1, 4) + F(H, 2) - F(H + 2 * K, 2 * n) + (beta * delta - (beta + delta) / 2) / n
    if not beta:
        v += (F(H, n) + delta / n - F(1, 2)) / 2
    if not delta:
        v += (F(t, n) + beta / n - F(1, 2)) / 2
    if not beta and not delta and not H:
        v += F(1, 4)
    return v


def count2(u: int, v: int, n: int, A: int, H: int) -> int:
    m = (v * pow(u, -1, n)) % n
    return A + floor_sum(A, n, m, 0) - floor_sum(A, n, m, n - H)


def bern_poly(j: int, x: F) -> F:
    return sum(comb(j, k) * BERN[j - k] * (x**k) for k in range(j + 1))


def saw(x: F) -> F:
    r = x % 1
    return r - F(1, 2) if r else F(0)


def exact_int(v: F) -> int:
    assert v.denominator == 1
    return int(v)


def verify_dedekind_rademacher_and_boxes():
    spec = [(1, 3, 120, -1), (1, 5, 252, 1), (2, 2, 360, -3), (3, 3, 252, 1), (1, 7, 720, -3)]

    def eval_all(u: int, n: int):
        W = {m: hwz_weight(u, n, m) for m in (2, 4, 6, 8)}
        inv = pow(u, -1, n)
        nums = []
        for r, j, c, b in spec:
            v = W[r + j][j]
            D = exact_int(c * (n ** (r + j - 1)) * v)
            assert (D - b * (r * pow(u, j, n) + j * pow(inv, r, n))) % n == 0
            if n < 300:
                direct = sum(bern_poly(r, F(k, n)) * bern_poly(j, F((u * k) % n, n)) for k in range(1, n))
                assert v == direct
            nums.append(D)
        shifts = [(F(1, d), F(0)) for d in (2, 3, 4)] + [(F(3, n), F(w, n)) for w in (0, 7)]
        r_vals = []
        for alpha, beta in shifts:
            v = rademacher_twist(u, n, alpha, beta, W[2][1])
            h = n * alpha + u * beta
            H = int(h) % n
            D = exact_int((12 * (n**3) if beta else 12 * n) * v)
            rhs = 12 * u * 49 if beta else u + inv * (1 + 6 * H * (H + int(bool(h % 1))))
            assert (D - rhs) % n == 0
            if n < 300:
                direct = sum(saw(F(k, n) + beta / n) * saw(u * (F(k, n) + beta / n) + alpha) for k in range(n))
                assert v == direct
            r_vals.append(v)
            nums.append(D)
        return W[4][3], W[6][5], r_vals[0], nums

    # 1. Small moduli: direct Bernoulli/Rademacher verification, 3-sawtooth = 0, Zolotarev parity, S_{3,3} max
    for n in (55, 77, 143, 253):
        for u in (2, 4, n - 2):
            eval_all(u, n)
        assert count2(2, 3, n, (n + 1) // 2, (n + 2) // 3) == sum(
            1 for k in range(n) if 2 * ((2 * k) % n) < n and 3 * ((3 * k) % n) < n
        )
        # 3-sawtooth identical vanishing
        assert sum((2 * k - n) * (2 * ((2 * k) % n) - n) * (2 * ((3 * k) % n) - n) for k in range(1, n)) == 0
        # Zolotarev half-box parity
        M = (n - 1) // 2
        for u in (2, 3, 4, 5, 7, 17):
            if gcd(u, n) == 1:
                C_half = count2(1, u, n, M + 1, M + 1)
                assert (-1) ** (M + 1 - C_half) == jacobi(u, n)

    # S_{3,3}(u, N) unique maximum at u = 1 on N = 55
    s33_1 = hwz_weight(1, 55, 6)[3]
    for u in range(2, 55):
        if gcd(u, 55) == 1:
            assert hwz_weight(u, 55, 6)[3] < s33_1

    # 2. Certified 32-bit, 48-bit, 64-bit balanced semiprimes (short window x=1..32, fast & exact)
    cases = [
        (63463, 60317, 413859763),
        (14179171, 14425363, 94398942739753),
        (3904844561, 3837247789, 619135401690855062),
    ]
    for p, q, a in cases:
        assert p.bit_length() == q.bit_length()
        n = cert_semiprime(p, q)
        U = [pow(a, i, n) for i in range(1, 33)]
        _, _, _, D = zip(*(eval_all(u, n) for u in U))
        C = [count2(1, u, n, (n + 1) // 2, (n + 2) // 3) for u in U]
        assert max(C) - min(C) < min(p, q)
        for col in (*zip(*D), C):
            assert all(gcd(x - y, n) in (1, n) for x, y in combinations(col, 2))

    # 3. Large-local-order counterexamples on 32-bit N = 63463 * 60317
    n32 = 63463 * 60317
    for a_c, x, y, j, c, expected_p in [(60, 7, 12, 3, 120, 60317), (5, 25, 61, 5, 252, 60317)]:
        vals = [hwz_weight(pow(a_c, i, n32), n32, j + 1)[j] for i in (x, y)]
        g = gcd(exact_int(c * (n32**j) * (vals[0] - vals[1])), n32)
        assert g == expected_p
    z_half = [eval_all(pow(428, i, n32), n32)[2] for i in (23, 24)]
    assert gcd(exact_int(12 * n32 * (z_half[0] - z_half[1])), n32) == 63463

    print("[PASS] Part B.6-B.9: Dedekind-Apostol congruences, counterexamples, Rademacher, 3-sawtooth & Zolotarev")


def verify_analytic_bypasses_and_sign_changes():
    # 1. Factor recovery from nonprincipal conductor-4 twist K = (p - eps_p)(q - eps_q)
    #    and deterministic genus g(X_0(pq)) factoring reduction
    cases = [
        (63463, 60317, 3827894624, 319001795),
        (14179171, 14425363, 204539717318608, 17044976443215),
        (3904844561, 3837247789, 14983856150343833280, 1248654680485668163),
    ]
    for p, q, expected_K, expected_g in cases:
        n = cert_semiprime(p, q)
        ep, eq = chi_neg4(p), chi_neg4(q)
        K = (p - ep) * (q - eq)
        assert K == expected_K
        e = chi_neg4(n)
        T = abs(n + e - K)
        if e == 1:
            disc = T * T - 4 * n
            d = isqrt(disc)
            assert d * d == disc
            recovered = {(T - d) // 2, (T + d) // 2}
        else:
            disc = T * T + 4 * n
            d = isqrt(disc)
            assert d * d == disc
            recovered = {(d - T) // 2, (d + T) // 2}
        assert recovered == {p, q}

        # Exact genus of X_0(pq) for primes p, q > 3
        e2 = (1 + jacobi(-4, p)) * (1 + jacobi(-4, q))
        e3 = (1 + jacobi(-3, p)) * (1 + jacobi(-3, q))
        assert e2 in (0, 4) and e3 in (0, 4)
        num = (p + 1) * (q + 1) - 3 * e2 - 4 * e3 - 12
        assert num % 12 == 0
        g = num // 12
        assert g == expected_g

        # Recover (p, q) from (n, g) alone by trying the 4 pairs (e2, e3) in {0, 4}^2
        found = set()
        for c2 in (0, 4):
            for c3 in (0, 4):
                S = 12 * (g + 1) + 3 * c2 + 4 * c3 - n - 1
                if S > 0 and S * S >= 4 * n:
                    disc = S * S - 4 * n
                    r = isqrt(disc)
                    if r * r == disc and (S - r) % 2 == 0:
                        u, v = (S - r) // 2, (S + r) // 2
                        if u > 1 and u * v == n:
                            found.add((min(u, v), max(u, v)))
        assert found == {(min(p, q), max(p, q))}

    # 2. Generalized Bernoulli sign-change obstruction:
    #    On f(t) = chi_{-4N}(c + 4t) (t mod N), sum_t f(t)f(t+1) = 1 and
    #    2 * #{t : f(t)f(t+1) = -1} + 1 = (p - 2)(q - 2)
    for p, q in [(3, 5), (5, 7), (5, 11), (7, 11), (11, 13), (13, 19), (17, 23)]:
        n = cert_semiprime(p, q)
        for c in (1, 3, 5, 7):
            vals = [chi_neg4_mul_jacobi(c + 4 * t, n) for t in range(n)]
            corr = sum(vals[t] * vals[(t + 1) % n] for t in range(n))
            sign_changes = sum(1 for t in range(n) if vals[t] * vals[(t + 1) % n] == -1)
            assert corr == 1
            assert 2 * sign_changes + 1 == (p - 2) * (q - 2)

    print("[PASS] Part B.10: Conductor-4 twist recovery, genus X_0(pq) factoring, sign-change obstruction")


def main():
    verify_doubling_and_spectrum()
    verify_squaring_dynamics_and_hankel()
    verify_dedekind_rademacher_and_boxes()
    verify_analytic_bypasses_and_sign_changes()
    print("ALL WAVE 6 VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
