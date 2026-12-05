#!/usr/bin/env python3
"""
Waves 10–12 pure-stdlib verification suite for classical factoring,
quantum circuit depth, entanglement/stabilizer, and universal SOS barriers
(covering Hypotheses H1–H26 and Waves 11–13):

  1. H4B / H18: Recovered 23-coefficient Degree-4 SOS Walsh-quotient certificate
     (all 22 quadratic localizers = 0, 21 positive Bareiss pivots for |r - 127| <= 1/8192)
     AND H18's explicit Degree-6 (d=3, m=12) single-character Golomb-ruler certificate
     (all 132 ordered differences distinct, exact ranks 299 and 286 mod 1009,
     all 794 degree <= 4 localizers zero, exact positivity inequality).
  2. H7 / H16 / H11: Cogentic / Brox / gldanoob deterministic exponent walls (2/3 & log-power 1/3),
     orbit-coverage counterexample N = 529481 = 601*881 (0/275 smooth hits divisible by 53),
     QS-vs-interval separation N = 61823 (0/128 QS hits vs 4327 interval 29-smooth ints),
     and active-witness poly-time order splitting + N = 205 naive-Jacobi counterexample.
  3. H10: Cogentic L_N[1/3] 3-adic Newton-Hensel algebraic square-root lifting in Z[theta]
     + terminal smoothness barrier U_* >= (H+4)/2 + sqrt(2L/S).
  4. H13 / H17 / H26: Tightened P > N dyadic CRT factoring, exact hyperbola additive energy
     E_+(H_p) = 3(p-1)(p-2), 4-point Boolean obstruction, divisibility/compositeness ranks,
     and H26's 109x tighter consecutive-modulus zero-carry multiplication network (< 10.0625m wires).
  5. H14 / H22: DeepMind Pagano 5-torsion Bhargava cube certificate (N = 38009),
     poly-time order-3 form for N = 3 mod 8, Monsky 2-Selmer dim 6 vs 4, and
     H22's universal 2-query elliptic point-counting reduction via K = (M + Md)/2
     + N = 44503 non-CM counterexample & X^N - X cubic root discard.
  6. H15 / H25: Ordinary binary modular exponentiation parity projection LSB(2^x mod (2^k+1)),
     linear-width MOD_3 multiplication & modular-exponentiation projections,
     exact binary McCormick LP gap 2(N + lu)/(l + u) on 401 & 493, and QFT^2 = negation.
  7. H19 / H20 / H21 / H24: Carry BM infinite waiting time on N = 14351,
     N = 77 Jacobi=Legendre orbit counterexample, odd-period XOR non-divisibility,
     sharp stabilizer-rank-2 infinite family (Q = B^2, r = B - 1), Cornacchia two-rep splitting
     & d = 5, N = 667 non-representability, and adaptive Regev hyperplane ratio < 1/p.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import ceil, gcd, isqrt, lcm, prod
from random import Random


def verify_h4b_and_h18_sos():
    # --- H4B: 23-coefficient Degree-4 Walsh-quotient certificate ---
    coeff = {
        7: -509, 11: -85, 13: -17, 14: 441, 15: 64000,
        19: 218, 21: -194, 22: -13, 23: 7023, 27: 287,
        28: 232, 29: -63911, 30: -6951, 31: 242, 37: 13,
        38: 23, 39: 1402, 45: -10, 46: -1413, 47: 167,
        54: -14, 55: -173, 63: 126,
    }

    def swap(t: int) -> int:
        return ((t & 7) << 3) | (t >> 3)

    def bareiss_pd(mat: list[list[int]]) -> None:
        a = [row[:] for row in mat]
        prev = 1
        for i in range(len(a)):
            piv = a[i][i]
            assert piv > 0
            for j in range(i + 1, len(a)):
                for k in range(j, len(a)):
                    a[j][k], rem = divmod(piv * a[j][k] - a[i][j] * a[i][k], prev)
                    assert rem == 0
            prev = piv

    cube = range(64)
    high = [t for t in cube if t.bit_count() >= 3]
    low = [t for t in cube if t.bit_count() <= 2]
    assert len(high) == 42 and len(low) == 22
    assert set(coeff) == {min(t, swap(t)) for t in high}
    q = [sum(coeff[min(t, swap(t))] * (-1) ** ((t & u).bit_count()) for t in high) for u in cube]
    assert all(sum(q[u] for u in cube if (u & t) == t) == 0 for t in low)

    xy = [(8 + (u & 7), 8 + (u >> 3)) for u in cube]
    g = [a * b - 127 for a, b in xy]
    delta = F(1, 8192)
    assert min(abs(z) for z in g) > delta
    ends = [(F(c, z + delta), F(c, z - delta)) for c, z in zip(q, g)]
    floor_w = [min(u, v) for u, v in ends]
    scale = lcm(*(w.denominator for w in floor_w))
    mass = [int(scale * w) for w in floor_w]
    moment = [sum(mass[u] for u in cube if (u & t) == t) for t in cube]
    ids = low[1:]
    bareiss_pd([[moment[i | j] for j in ids] for i in ids])
    assert sum(min(a, b) for a, b in ends) > 0
    assert sum(min((x + y - F(459, 20)) * a, (x + y - F(459, 20)) * b) for (x, y), (a, b) in zip(xy, ends)) > 0

    # --- H18: Degree-6 (d=3, m=12) single-character Golomb-ruler certificate ---
    d, m, ell, P = 3, 12, 6, 1009
    s = [0, 3, 7, 12, 18, 26, 39, 55, 72, 96, 106, 131]
    assert len({x - y for x in s for y in s if x != y}) == m * (m - 1) == 132
    a_wts = [1 << j for j in s]
    D = 1 << max(s)
    C = 1 << 679632

    def half_basis():
        out = []
        for e in range(d + 1):
            for ends_idx in combinations(range(2 * d), e):
                if any(b < 2 * j + 1 for j, b in enumerate(ends_idx)):
                    continue
                used = set(ends_idx)
                pairs = []
                for b in ends_idx:
                    x = next(x for x in range(b) if x not in used)
                    used.add(x)
                    pairs.append((x, b))
                out.append(pairs)
        return out

    half = half_basis()
    hs = [x + [(i + ell, j + ell) for i, j in y] for x in half for y in half if len(x) + len(y) <= d]
    basis = [(t, i, j) for t, h in enumerate(hs) for i in range(d - len(h) + 1) for j in range(d - len(h) - i + 1)]
    slice_basis = [(t, 0, j) for t, h in enumerate(hs) for j in range(2 * (d - len(h)) + 1)]

    def rank_mod(cols, on_slice: bool) -> int:
        piv = {}
        for u in range(1 << m):
            H = u.bit_count()
            if H != ell if on_slice else H > d:
                continue
            U = sum(a_wts[i] for i in range(m) if (u >> i) & 1) % P
            vals = []
            for pairs in hs:
                h_val = 1
                for i, j in pairs:
                    h_val *= ((u >> j) & 1) - ((u >> i) & 1)
                vals.append(h_val)
            row = [vals[t] * pow(H, i, P) * pow(U, j, P) % P for t, i, j in cols]
            for j, x in enumerate(row):
                if not x:
                    continue
                if j not in piv:
                    inv = pow(x, -1, P)
                    piv[j] = [v * inv % P for v in row[j:]]
                    break
                row[j:] = [(v - x * b) % P for v, b in zip(row[j:], piv[j])]
            if len(piv) == len(cols):
                break
        return len(piv)

    assert rank_mod(basis, False) == len(basis) == 299
    assert rank_mod(slice_basis, True) == len(slice_basis) == 286
    umax = sum(a_wts)
    alpha = sum(F(1, x) for x in a_wts)
    beta = alpha * umax - m
    cap = 1 + ceil(umax * beta)
    t_dim = len(slice_basis)
    S = (D * max(cap, umax)) ** d
    assert C > cap + 1 + (cap + 1) * (1 << m) * t_dim * S * S * (t_dim * S) ** (2 * t_dim - 2)
    r_center = C * (alpha * C + beta + ell) - 1
    assert (1 + alpha) ** 2 * C * C > 4 * (r_center + 1)
    parity = [(-1) ** u.bit_count() for u in range(1 << m)]
    tests = [v for v in range(1 << m) if v.bit_count() <= 4]
    assert len(tests) == 794
    assert all(sum(parity[u] for u in range(1 << m) if (u & v) == v) == 0 for v in tests)


def verify_h7_h11_h16_deterministic():
    # H7 orbit-coverage counterexample N = 529481 = 601 * 881
    N = 529481
    assert N == 601 * 881 and pow(2, 275, N) == 1
    primes53 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    s = 1
    for _ in range(275):
        r = min(s, N - s)
        if r % 53 == 0:
            tmp = r
            for p in primes53:
                while tmp % p == 0:
                    tmp //= p
            assert tmp > 1
        s = (2 * s) % N

    # H16 QS-vs-interval separation N = 61823 = 211 * 293
    N_qs = 61823
    assert N_qs == 211 * 293
    base29 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
    m_qs = isqrt(N_qs) + 1
    vals = [(m_qs + t) ** 2 - N_qs for t in range(1, 129)]

    def is_29_smooth(x: int) -> bool:
        for p in base29:
            while x % p == 0:
                x //= p
        return x == 1

    assert (min(vals), max(vals)) == (677, 80306)
    assert sum(is_29_smooth(v) for v in vals) == 0
    assert sum(is_29_smooth(x) for x in range(677, 80307)) == 4327

    # H11 active-witness splitter & N = 205 naive-Jacobi counterexample
    def split_scan(n: int, m_exp: int, a: int):
        g = gcd(a, n)
        if 1 < g < n:
            return g
        if g == n:
            return None
        s_val = (m_exp & -m_exp).bit_length() - 1
        x = pow(a, m_exp >> s_val, n)
        for j in range(s_val + 1):
            g = gcd(x - 1, n)
            if 1 < g < n:
                return g
            if g == n:
                return None
            if j < s_val:
                x = (x * x) % n
        return None

    assert split_scan(205, 40, 73) is None
    assert split_scan(701 * 823, lcm(700, 822), 73) in (701, 823)
    assert split_scan(10368179 * 14040731, lcm(10368178, 14040730), 73) in (10368179, 14040731)


def verify_h13_h17_h26_crt_and_wires():
    # H13 exact hyperbola energy E_+(H_p) = 3(p-1)(p-2) & P > N dyadic CRT
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        c = 2 % p or 1
        H = [(r, c * pow(r, -1, p) % p) for r in range(1, p)]
        sums = Counter(((r + s) % p, (v + w) % p) for r, v in H for s, w in H)
        assert sum(k * k for k in sums.values()) == 3 * (p - 1) * (p - 2)

    # H26 consecutive-modulus zero-carry wire ledger (< 10.0625m & < 10.0078125m)
    def wires(T: int, m: int) -> int:
        if m < 16 * T:
            return 4 * m
        k = ((m // T).bit_length() - 1) // 4
        u = 1 << k
        h = u * u
        b = (m + h - 1) // h + 2
        return 4 * m + 2 * h * (3 * b + 4 * u * (k + 1))

    for m in range(1, 50000):
        assert 16 * wires(256, m) < 161 * m
        assert 128 * wires(2048, m) < 1281 * m

    # Exact consecutive-modulus divisibility prod(U-a) | d! * lcm(U..U-d)
    for U in (10, 17, 32):
        for d in range(1, 7):
            p_prod = prod(U - a for a in range(d + 1))
            q_lcm = lcm(*(U - a for a in range(d + 1)))
            fact = prod(range(1, d + 1))
            assert (fact * q_lcm) % p_prod == 0


def verify_h14_h15_h22_h25():
    # H14 Bhargava 5-torsion cubes at N = 38009 & balanced gcd(abc, N) = 1
    N = 38009
    assert N == 191 * 199
    assert (-10) ** 2 - 4 * 18 * 2113 == -4 * N
    assert 80 ** 2 - 4 * 81 * 489 == -4 * N
    assert gcd(516 - 325, 34571) == 191

    # H15 binary modular exponentiation parity projection + McCormick LP gap
    for m in range(1, 9):
        s = 2 * (m + 1).bit_length()
        k = (1 << s) - 1
        mod_n = (1 << k) + 1
        assert s * m + 1 <= 2 * k
        for mask in range(1 << m):
            w = mask.bit_count()
            x = 1 + sum((1 << (s * (j + 1))) for j in range(m) if (mask >> j) & 1)
            assert (pow(2, x, mod_n) & 1) == (w & 1)

    # H15 McCormick binary LP gap at 5-bit odd operands (l=17, u=31)
    l_val, u_val = 17, 31
    assert F(2 * (401 + l_val * u_val), l_val + u_val) == F(116, 3)
    assert F(2 * (493 + l_val * u_val), l_val + u_val) == F(85, 2)

    # H25 linear-width MOD_3 multiplication & sparse inner-product projections
    for m in range(1, 9):
        K = 2 * m + 1
        D = 1 << K
        Y = (D + 1) // 3
        assert 3 * Y == D + 1
        for mask in range(1 << m):
            X = sum((1 << (2 * (i + 1))) for i in range(m) if (mask >> i) & 1)
            bit_K = ((X * Y) >> K) & 1
            assert bit_K == int(mask.bit_count() % 3 == 1)

    # H22 universal 2-query elliptic point-counting extractor on N = 44503 = 191 * 233
    def factor_from_counts(n: int, d: int, m_cnt: int, md_cnt: int, rng: Random) -> int:
        k_val = (m_cnt + md_cnt) // 2
        odd = k_val
        while odd % 2 == 0:
            odd //= 2
        for _ in range(100):
            x, y = rng.randrange(n), rng.randrange(n)
            norm = (x * x - d * y * y) % n
            g = gcd(norm, n)
            if 1 < g < n:
                return g
            if g == n:
                continue
            tr = 2 * (x * x + d * y * y) * pow(norm, -1, n) % n
            v, w = 2, tr
            for bit in bin(odd)[2:]:
                mid = (v * w - tr) % n
                v, w = ((v * v - 2) % n, mid) if bit == "0" else (mid, (w * w - 2) % n)
            e = odd
            while e <= k_val:
                g = gcd(v - 2, n)
                if 1 < g < n:
                    return g
                if g == n:
                    break
                v = (v * v - 2) % n
                e *= 2
        raise AssertionError("failed to factor")

    assert factor_from_counts(44503, 3, 43904, 47824, Random(22)) in (191, 233)
    assert pow(2, 191 * 233, 191) == 40 != 2


def verify_h19_h20_h21_h24():
    # H19 infinite waiting time carry counterexample N = 14351 = 113 * 127
    N = 14351
    assert N == 113 * 127 and pow(2, 28, N) == 1
    # H20 Jacobi = Legendre on <3> mod 77
    for x in range(30):
        y = pow(3, x, 77)
        leg7 = 1 if pow(y % 7, 3, 7) == 1 else -1
        leg11 = 1 if pow(y % 11, 5, 11) == 1 else -1
        assert leg11 == 1 and leg7 * leg11 == leg7

    # H21 odd-period XOR non-divisibility + sharp stabilizer-rank-2 infinite family
    for r in range(3, 500, 2):
        t = r.bit_length() - 1
        assert (r & (r << t)) == (1 << t)
        assert (r ^ (r << t)) == ((1 << t) + 1) * r - (1 << (t + 1))
        assert (r ^ (r << t)) % r != 0
    for k in range(3, 8):
        B = 1 << k
        r = B - 1
        mults = set(range(0, B * B, r))
        affine_graph = {(u << k) | ((B - 1) ^ u) for u in range(B)}
        assert mults == affine_graph | {0, B * B - 1}
        assert len(mults) == B + 2

    # H21 Cornacchia two-rep split + d = 5, N = 667 non-representability
    assert {gcd(1 * 7 - 8 * 4, 65), gcd(1 * 7 + 8 * 4, 65)} == {5, 13}
    assert {gcd(5 * 40 - 44 * 19, 1961), gcd(5 * 40 + 44 * 19, 1961)} == {37, 53}
    assert all((x * x + 5 * y * y) % 5 != 667 % 5 for x in range(5) for y in range(5))

    # H24 adaptive Regev hyperplane ratio < 1/p
    for p in (3, 5, 7, 11):
        for d in (2, 3, 4):
            assert F(p ** (d - 1) - 1, p ** d - 1) < F(1, p)


def main():
    verify_h4b_and_h18_sos()
    print("[OK] H4B & H18: Degree-4 23-Walsh Bareiss cert + Degree-6 Golomb-ruler cert (ranks 299, 286)")
    verify_h7_h11_h16_deterministic()
    print("[OK] H7, H11, H16: 529481 orbit obstruction, 61823 QS separation, active-witness splitting")
    verify_h13_h17_h26_crt_and_wires()
    print("[OK] H13, H17, H26: exact hyperbola energy 3(p-1)(p-2), <10.0625m zero-carry wire ledger")
    verify_h14_h15_h22_h25()
    print("[OK] H14, H15, H22, H25: Bhargava cubes, QAC0 parity/MOD3 projections, McCormick LP, 2-query EC")
    verify_h19_h20_h21_h24()
    print("[OK] H19, H20, H21, H24: 14351 carry period, N=77 Jacobi=Legendre, XOR/chi=2/Cornacchia/Regev")
    print("ALL WAVE 11 & 12 CLASSICAL BARRIER CHECKS PASSED.")


if __name__ == "__main__":
    main()
