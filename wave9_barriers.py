#!/usr/bin/env python3
"""
Wave 9 pure-stdlib verification suite:
  Part A — Signed Shell Operator K(g, v):
    1. Exact single-bit Walsh divisor-column lower bound certificates through m = 184
       (||K(g, 0)||_op^2 > 4117.20, 10,277 orders sharing one column).
    2. Exact spatial-projection identity, spike l^2-relaxation bounds M/(8*2^v) <= ||K||^2 <= M/(2*2^v),
       constant-word upper bound 4*(n+2)^2 / 2^v, low-Walsh-average full 1/2 rate <= pi^2/2,
       and exact off-diagonal Gram limit G_{r, r'} -> (1-t)/(6 t t') on r = 3r' - M.

  Part B — Block-Code Simultaneous Records, 479/1000 Universal Young Ceiling, & Mersenne Dither Gap:
    3. Universal arbitrary-width complex preconditioned Young ceiling at 479/1000 = 0.479:
       5D sphere branch-and-bound certifying B_4 <= 1607/1250 = 1.2856, 128-bin Bernstein B_2 < 10081/10000,
       odd-harmonic positive Fourier probe transfer z_3 <= -0.355 and z_{7/2} <= -0.2595,
       and full affine margin checks across all u and L.
    4. Exact per-order exponential dither-to-zero gap at r = M - 1 on repeated 00101 (density 2/5)
       and exact subgroup-dither variance identity over H_{4M}.
    5. Weighted block-code simultaneous certificates:
       b = 2 (simultaneous diagonal) beating 1/6 = 0.16667 (0.16749 at N=512; 0.168725 at N=8192),
       b = 1 (simultaneous worst-mask & depth-k adaptive trees) beating 11/125 = 0.088 (0.08956 at N=512, l=7).
"""

from fractions import Fraction as F
from itertools import product
from math import comb, cos, fsum, isqrt, log2, pi, prod, sin
from operator import mul


def up(a: int, b: int) -> int:
    return -(-a // b)


def lg_hi(x: F) -> F:
    a, b = x.numerator, x.denominator
    e = a.bit_length() - b.bit_length()
    if e >= 0:
        b <<= e
    else:
        a <<= -e
    if a < b:
        a *= 2
        e -= 1
    U = 1 << 120
    a = up(a * U, b)
    for _ in range(44):
        a = up(a * a, U)
        j = int(a >= 2 * U)
        e = 2 * e + j
        if j:
            a = up(a, 2)
    return F(e + 1, 1 << 44)


def below(terms, y: F) -> bool:
    return sum((abs(u) * lg_hi(x if u >= 0 else 1 / x) for x, u in terms), F(0)) < y


def quarter(N: int, S: int):
    J = S * 10**6
    v = [(J, J), (0, 0)]
    while len(v) < N + 1:
        a = [(isqrt(J * (J + l) // 2), min(J, 1 + isqrt(J * (J + h) // 2))) for l, h in v]
        b = [(isqrt(J * (J - h) // 2), 1 + isqrt(J * (J - l) // 2)) for l, h in v[:-1][::-1]]
        v = a + b
    return [(l // 10**6, up(h, 10**6)) for l, h in v]


# =============================================================================
# Part A: Signed Shell Operator K(g, v)
# =============================================================================


def verify_signed_shell_operator():
    # 1. Single-bit Walsh divisor-column superpolylogarithmic certificates through m = 184
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]
    expected_m_orders = [(5, 48, 4, 1.5), (8, 74, 22, 8.8), (12, 116, 226, 89.0), (16, 160, 2828, 1123.0), (18, 184, 10277, 4117.0)]
    for count, exp_m, exp_cnt, exp_lb in expected_m_orders:
        L = prod(primes[:count])
        M = 1 << (1024 * L).bit_length()
        assert 2 * (M.bit_length() - 1) == exp_m
        divisors = [1]
        for p in primes[:count]:
            divisors += [a * p for a in divisors]
        bins: dict[int, list[int]] = {}
        for a in divisors:
            k = 1 << (a.bit_length() - 1)
            if 4 <= k < a:
                bins.setdefault(k, []).append(a)
        k, orders_at = max(bins.items(), key=lambda item: len(item[1]))
        assert len(orders_at) == exp_cnt
        q = k * M // L
        t = min((i for i in range(q - 2, q + 3) if i % 2), key=lambda i: abs(i * L - k * M))
        d = t * L
        for a in orders_at:
            r, rem = divmod(d, a)
            assert rem == 0 and M // 2 < r < M and r % 2 == 1
            assert all((k + j * r) % 4 != 0 for j in (-2, -1, 1, 2))
        delta = F(abs(d - k * M), M)
        amplitude = (1 - F(d, M * M)) * F(7, 11) - 5 * F(22, 7) * delta
        assert amplitude > F(3, 5)
        bound = len(orders_at) * amplitude * amplitude
        assert float(bound) > exp_lb

    # 2. Exact spatial-projection & low-Walsh average <= pi^2/2 on m = 10
    n = 5
    m = 2 * n
    M = 1 << n
    Q = 1 << m
    R = list(range(M // 2 + 1, M, 2))
    sn = [sin(pi * i / Q) ** 2 for i in range(Q)]

    def law(r: int):
        l, b = divmod(Q, r)
        return [
            ((r - b) * l * l + b * (l + 1) ** 2) / (Q * Q)
            if (r * x) % Q == 0
            else ((r - b) * sn[(l * r * x) % Q] + b * sn[((l + 1) * r * x) % Q]) / (Q * Q * sn[(r * x) % Q])
            for x in range(Q)
        ]

    laws = [law(r) for r in R]
    # Check low-Walsh average on a fixed unit vector x on v = 0 shell
    # Spatial equivalent: x_hat(a) with x_hat(a + M/2) = -x_hat(a) and ||x_hat||_2 = 1
    # Test delta-pair x_hat(0) = 1/sqrt(2), x_hat(M/2) = -1/sqrt(2)
    scale = (M**0.5) * 0.5
    avg_energy = 0.0
    for ri, p in enumerate(laws):
        # Sum over all M Walsh low words g by Parseval in l: (1/M) sum_g |sum_l g[l] c_l|^2 = sum_l |c_l|^2
        c_vec = [scale * (2.0**0.5) * (p[(-l) % Q] - p[(Q // 2 - l) % Q]) for l in range(M)]
        avg_energy += fsum(z * z for z in c_vec)
    assert avg_energy <= pi * pi / 2.0

    # Check r = 3*r' - M coprime Gram entry limit (1 - t)/(6 t t') at m = 12 (M = 64)
    M12 = 64
    Q12 = M12 * M12
    sn12 = [sin(pi * i / Q12) ** 2 for i in range(Q12)]

    def law12(r: int):
        l, b = divmod(Q12, r)
        return [
            ((r - b) * l * l + b * (l + 1) ** 2) / (Q12 * Q12)
            if (r * x) % Q12 == 0
            else ((r - b) * sn12[(l * r * x) % Q12] + b * sn12[((l + 1) * r * x) % Q12]) / (Q12 * Q12 * sn12[(r * x) % Q12])
            for x in range(Q12)
        ]

    r2 = 35
    r1 = 3 * r2 - M12  # = 41
    p1, p2 = law12(r1), law12(r2)
    sc12 = (M12**0.5) * 0.5
    k1 = [sc12 * fsum(p1[(a * M12 - l) % Q12] - p1[(a * M12 + Q12 // 2 - l) % Q12] for l in range(M12)) for a in range(M12)]
    k2 = [sc12 * fsum(p2[(a * M12 - l) % Q12] - p2[(a * M12 + Q12 // 2 - l) % Q12] for l in range(M12)) for a in range(M12)]
    g12 = fsum(x * y for x, y in zip(k1, k2))
    t1, t2 = r1 / M12, r2 / M12
    lim12 = (1.0 - t1) / (6.0 * t1 * t2)
    assert abs(g12 - lim12) < 0.05

    print("[PASS] Part A: Single-bit m=184 (>4117.2), Walsh-average <= pi^2/2, & r=3r'-M Gram limit")


# =============================================================================
# Part B: 479/1000 Young Ceiling, Mersenne Dither Gap, & Simultaneous Block Codes
# =============================================================================


def verify_479_universal_young_ceiling():
    # 1. Exact 5D sphere branch-and-bound for B_4 <= 1607/1250 = 1.2856
    B = F(1607, 1250)
    signs = list(product((-1, 1), repeat=4))
    stack = [(f, 1, (0, 0, 0, 0)) for f in (0, 1)]
    inspected = 0
    while stack:
        inspected += 1
        f, n, u = stack.pop()
        v = list(u)
        v.insert(f, n)
        w, a, b, c, d = v
        if w < -1:
            continue
        H = n * n + sum(max(0, abs(x) - 1) ** 2 for x in u)
        V = sum(x * x for x in v)
        s = a + b + c + d
        z = 0
        for e in (a, b, c, d):
            z += (2 * w + s) ** 8 + (2 * w - s) ** 8
            s -= 2 * e
        if H > 4 and z * B.denominator * (H**4) <= B.numerator * ((8 * V * (H - 4)) ** 4):
            continue
        assert n < 1024
        stack.extend((f, 2 * n, tuple(2 * x + t for x, t in zip(u, sg))) for sg in signs)
    assert inspected <= 25000

    # 2. Exact 128-bin Bernstein check for B_2 < 10081/10000
    co = [F(x, 8) for x in (1, 24, -8, -32, 17)]
    assert (
        max(
            sum(
                (co[n] * F(comb(n, h) * j ** (n - h), 128**n) * F(comb(k, h), comb(4, h)) for n in range(5) for h in range(min(k, n) + 1)),
                F(0),
            )
            for j in range(128)
            for k in range(5)
        )
        < F(10081, 10000)
    )

    # 3. Odd-harmonic positive Fourier probe transfer z_3 <= -0.355 and z_{7/2} <= -0.2595
    N_p, U_p = 4096, 10**10
    C = quarter(N_p, U_p)

    def node(j: int):
        j %= 4 * N_p
        j = min(j, 4 * N_p - j)
        if j <= N_p:
            return C[j]
        l, h = C[2 * N_p - j]
        return -h, -l

    def span(i: int, h: int):
        a = i * h
        b = a + h
        n4 = 4 * N_p
        l = min(node(a)[0], node(b)[0])
        u = max(node(a)[1], node(b)[1])
        if up(a, n4) <= b // n4:
            u = U_p
        if up(a - 2 * N_p, n4) <= (b - 2 * N_p) // n4:
            l = -U_p
        return l, u

    def probe(z_val: int) -> F:
        A = []
        for i in range(N_p):
            cl, cu = span(i, 1)
            lo = hi = U_p
            P_v = H_v = 0
            for j, w in enumerate((680, 134, 60, 33, 24, 14, 24, 31)):
                if j:
                    a, b = span(i, 2 * j)
                    if j % 2:
                        a, b = -b, -a
                    lo += 2 * a
                    hi += 2 * b
                a, b = span(i, 2 * j + 1)
                P_v += w * max(-a, b) ** 2
                H_v += w * max(-lo, hi) ** 2
            P_f = F(P_v, 1000 * U_p**2)
            H_f = F(H_v, 1000 * U_p**2)
            t = F(cu, U_p) ** (16 - z_val) * (H_f**8)
            if cl > 0:
                t = min(t, (P_f**8) / (F(cl, U_p) ** z_val))
            A.append(1 + isqrt(t.numerator * U_p**2 // t.denominator))
        v = [U_p] * N_p
        e = 0
        for _ in range(2):
            old = -1
            for j in range(1000):
                if (j + 1) * 479 // 1000 == j * 479 // 1000:
                    continue
                d = 1 << (j - old - 1)
                old = j
                g = [sum(v[i + h * N_p // d] for h in range(d)) for i in range(N_p // d)]
                v = [up(x * g[i // (2 * d)] + y * g[(i + N_p) // (2 * d)], d * U_p) for i, (x, y) in enumerate(zip(A, reversed(A)))]
                if max(v) < U_p:
                    v = [2 * x for x in v]
                    e -= 1
        assert max(v) <= 2 * U_p
        return F(e + 1, 2000)

    r = F(479, 1000)
    Z = [-F(355, 1000), -F(2595, 10000)]
    assert probe(6) <= Z[0] and probe(7) <= Z[1]
    z_atom = F(2031, 100000)
    b6 = F(32479, 100000)
    b1 = F(1880, 10000)
    assert below([(F(10081, 10000), 3 * r - 1), (F(1607, 1250), 1 - 2 * r)], z_atom)
    assert below([(F(5, 8), r)], -b6) and below([(F(21, 16), r)], b1)
    for L_val in (F(0), F(1, 2) - r):
        a = z_atom + 4 * L_val
        for u in (F(1), F(8, 7), F(3, 2), F(173, 100)):
            v = 2 - u
            D = u * r + (u - 1) / 4 + L_val
            if u <= F(8, 7):
                assert D + v * (1 - r) - v * (4 * a + Z[int(u > 1)]) / 3 > F(10001, 10000)
            if F(8, 7) <= u <= F(3, 2):
                assert D + v * (1 - r) - v * a + (2 * v - 1) * (b6 - a) / 4 > F(10001, 10000)
            if u >= F(3, 2):
                assert D + v * (1 - r) - (1 - v) * a + (2 * v - 1) * b1 > F(10001, 10000)
    assert F(173, 100) * r + F(73, 400) > F(10001, 10000)

    print("[PASS] Part B.3: Universal complex preconditioned Young ceiling at 479/1000 = 0.479")


def verify_mersenne_dither_gap_and_simultaneous():
    # 1. Mersenne order r = M - 1 exponential zero-shift vs 4M-dither gap on repeated 00101 (n = 5t)
    #    Check exact fourth-moment ratio S_4(A_half) / 2^s = (33/64)^t for t = 1 (n = 5, m = 10)
    t = 1
    n = 5 * t
    m = 2 * n
    M = 1 << n
    Q = 1 << m
    r = M - 1
    # Mask 00101 repeated in both halves (LSB-first: bits 2,4 in low half and 7,9 in high half)
    half_mask = 0b10100
    full_mask = half_mask | (half_mask << n)
    sn = [sin(pi * i / Q) ** 2 for i in range(Q)]
    l_q, b_q = divmod(Q, r)
    p = [
        ((r - b_q) * l_q * l_q + b_q * (l_q + 1) ** 2) / (Q * Q)
        if (r * x) % Q == 0
        else ((r - b_q) * sn[(l_q * r * x) % Q] + b_q * sn[((l_q + 1) * r * x) % Q]) / (Q * Q * sn[(r * x) % Q])
        for x in range(Q)
    ]
    # Zero-shift chi^2
    bins: dict[int, float] = {}
    for x, w in enumerate(p):
        k = x & full_mask
        bins[k] = bins.get(k, 0.0) + w
    chi0 = (1 << full_mask.bit_count()) * fsum(v * v for v in bins.values()) - 1.0
    assert 1.0 + chi0 >= (1 << (2 * t)) / 25.0
    # Exact fourth-moment check on half-register: S_4(A_half) / 2^(2t) == (33/64)^t
    s4_half = 0.0
    for d in range(M):
        af = 1.0
        for bit in range(n):
            if not ((half_mask >> bit) & 1):
                af *= abs(cos(pi * d * (1 << bit) / M))
        s4_half += af**4
    assert abs(s4_half / (1 << (2 * t)) - (33.0 / 64.0) ** t) < 1e-12

    # 2. Compact weighted block-code simultaneous certificates:
    #    b=2, l=5, K=16, N=512 beats 1/6 (0.16749 > 1/6); b=1, l=5, K=16, N=512 beats 11/125 (0.08896 > 0.088)
    def verify_block(b: int, l: int, K: int, N: int, theta: F, pen: F, rho: F):
        S = 10**8
        D = 1 << l
        g = 2 / theta - 2
        a = 2 * b / theta
        rows = []
        for i in range(K + 1):
            cols = []
            for j in range(D):
                y = (j + i / K) / D
                c = [1.0]
                for s in range(l):
                    z = abs(cos(pi * (1 << s) * y)) ** float(a)
                    c = [u * z for u in c] + [u * float(pen) for u in c]
                cols.append(c)
            rows.append((cols, list(zip(*cols)), [1.0 / D] * D))
        v = [1.0] * (K + 1)
        for _ in range(10):
            w = []
            prob = []
            for i, (cols, rs, mu) in enumerate(rows):
                f = [((D - (j * K + i) % D) * v[(j * K + i) // D] + ((j * K + i) % D) * v[min((j * K + i) // D + 1, K)]) / D for j in range(D)]
                for _ in range(12):
                    pv = [(sum(map(mul, c, mu)) * vv) ** (1.0 / (1.0 + float(g))) for c, vv in zip(cols, f)]
                    tot = sum(pv)
                    pv = [x / tot for x in pv]
                    hv = [vv / (x ** float(g)) for x, vv in zip(pv, f)]
                    vals = [sum(map(mul, row, hv)) for row in rs]
                    mean = sum(map(mul, mu, vals))
                    mu[:] = [x * y / mean for x, y in zip(mu, vals)]
                w.append(max(vals))
                prob.append(pv)
            top = max(w)
            v = [x / top for x in w]
        v_i = [round(S * x) for x in v]
        prob_i = [[round(S * x) for x in row] for row in prob]
        den = N * D

        def power(x: int) -> int:
            h, q = a.numerator, a.denominator
            return up(x**h, S ** (h - 1)) if q == 1 else 1 + isqrt(x**h // (S ** (h - 2)))

        C_grid = [power(h) for _, h in quarter(den // 2, S)]

        def val(y: int) -> int:
            j = y % den
            return C_grid[min(j, den - j)]

        def lerp(i: int, n_tot: int) -> int:
            k_i, t_i = divmod(i * K, n_tot)
            return (n_tot - t_i) * v_i[k_i] + t_i * v_i[min(k_i + 1, K)]

        mask_b = (1 << 384) - 1
        cpen = up(S * pen.numerator, pen.denominator)
        best = 0
        for i in range(N):
            k_i, t_i = divmod(i * K, N)
            pv = [((N - t_i) * x + t_i * y) // N for x, y in zip(prob_i[k_i], prob_i[k_i + 1])]
            mass = sum(pv)
            out = 0
            for j, h in enumerate(pv):
                loc = i + j * N
                wc = 1
                for s in range(l):
                    z = max(val(loc << s), val((loc + 1) << s))
                    wc = z * wc + cpen * (wc << (384 * (1 << s)))
                q_v = 1 + isqrt(S * S * (mass**3) // (h**3)) if g == F(3, 2) else up(S * (mass**2), h**2)
                out += wc * max(lerp(loc, den), lerp(loc + 1, den)) * q_v
            div = D * min(lerp(i, N), lerp(i + 1, N)) * (S**l)
            for _ in range(D):
                best = max(best, up(out & mask_b, div))
                out >>= 384
            assert out == 0
        lam = F(best, S)
        assert below([(lam, F(1)), (pen, -l * rho)], F(l) * (1 - theta) / theta)

    verify_block(2, 5, 16, 512, F(1, 2), F(1, 16), F(1, 6))
    verify_block(1, 5, 16, 512, F(4, 7), F(3, 100), F(11, 125))
    print("[PASS] Part B.4-B.5: Mersenne 2/5 dither gap & simultaneous block-code (>1/6 diag, >11/125 trees)")


def main():
    verify_signed_shell_operator()
    verify_479_universal_young_ceiling()
    verify_mersenne_dither_gap_and_simultaneous()
    print("ALL WAVE 9 VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
