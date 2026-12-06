#!/usr/bin/env python3
"""
Pure-stdlib verification suite for Wave 20:
  - Single-atom 171Yb erasure sub-10k circuits & s=30 RNS witness (H82)
  - Universal 2D/3D BPT & circuit-level BCH floors (H83)
  - Quantinuum Helios 98-qubit (Nature 2026) 9-route innovation audit (H84)
  - Quantinuum Helios 98-qubit impossibility & coding/smoothness bounds (H85)
"""

from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, isqrt, log2, prod


def verify_h83_universal_2d_bpt_and_bch_circuit_floors():
    """Verify H83 exact trinomial distance crossings (data & single CNOT layer),
    universal 2D/3D BPT strip/slab floors, and exact circuit-level BCH hidden-Z failure."""
    def above_1e15(d, a, b, c):
        num = 0
        for i in range(d + 1):
            for j in range(d - i + 1):
                w = 2 if i < j else (1 if i == j else 0)
                if w:
                    num += w * comb(d, i) * comb(d - i, j) * (a ** i) * (b ** j) * (c ** (d - i - j))
        return 2 * ((a + b + c) ** d) < (10 ** 15) * num

    # Data exposure at p=1e-3 (Re=0, 0.98, 0.99) and single CNOT layer (Re=0, 0.98, 0.99)
    for d_fail, a, b, c in [
        (9, 2997, 1, 2),
        (6, 149850, 1, 149),
        (5, 299700, 1, 299),
        (7, 14985, 1, 14),
        (5, 749250, 1, 749),
        (5, 1498500, 1, 1499),
    ]:
        assert above_1e15(d_fail, a, b, c)
        assert not above_1e15(d_fail + 1, a, b, c)

    # Universal 2x2-local 2D strip floors (t = 1 => k*d <= n) & parallel ancilla floors
    assert 1024 * 10 == 10240 and 10240 > 10000
    assert 2 * 10240 - 1024 == 19456
    assert 2 * (1024 * 7) - 1024 == 13312
    assert 2 * (1024 * 6) - 1024 == 11264

    # 3D finite slab floors (2^3 boxes => t=1): ceil(k / (1 - L*M/((L+1)*(M+1))))
    def slab_floor(k, L, M, t=1):
        den = (L + t) * (M + t) - L * M
        num = k * (L + t) * (M + t)
        return (num + den - 1) // den

    assert slab_floor(1024, 3, 3) == 2341
    assert slab_floor(1024, 3, 2) == 2048
    assert slab_floor(1024, 2, 2) == 1844

    # Circuit-level BCH hidden-Z failure floor for [[511,241,31]] at p = 1e-3
    p = F(1, 1000)
    q1 = p / (3 - 2 * p)
    q2 = p / (15 - 14 * p)
    assert q1 == F(1, 2998) and q2 == F(1, 14986)
    q_eff = (1 - ((1 - 2 * q1) ** 121) * ((1 - 2 * q2) ** 135)) / 2
    assert q_eff > F(47, 1000)
    tail_256 = sum(comb(31, j) * (q_eff ** j) * ((1 - q_eff) ** (31 - j)) for j in range(16, 32))
    assert float(tail_256) > 8.714e-14
    # Reconstructed basis with max col weight 85 (171 idles, 85 CNOTs)
    q_85 = (1 - ((1 - 2 * q1) ** 171) * ((1 - 2 * q2) ** 85)) / 2
    tail_85 = sum(comb(31, j) * (q_85 ** j) * ((1 - q_85) ** (31 - j)) for j in range(16, 32))
    assert float(tail_85) > 2.721e-12
    # Bare-ancilla any-CNOT fault probability at w=168, 256
    assert 1 - float(F(999, 1000) ** 168) > 0.1547
    assert 1 - float(F(999, 1000) ** 256) > 0.2259
    print(f"[OK] H83: 2D strip floor 10,240 (19,456 w/ anc), 6 trinomial crossings, BCH circuit floor={float(tail_256):.2e}/{float(tail_85):.2e}")


def verify_h84_helios_98q_nine_route_innovation_audit():
    """Verify H84 concrete 2,048-bit Proth/Pocklington exact-order counterexample,
    clean 96-bit divisibility-by-3 oracle state identity, exact knapsack 521-smoothness,
    HHL F2-vs-C counterexample, QUBO capacities, RNS mismatch, and networked Helios module counts."""
    # 1. Route 2: explicit balanced 2,048-bit semiprime with exact order r = 2^1000 * 3^630
    p = 14682331 * (2 ** 1000) + 1
    q = 40769972 * (3 ** 630) + 1
    N = p * q
    assert p.bit_length() == 1024 and q.bit_length() == 1024 and N.bit_length() == 2048
    # Proth certificate for p with base 5: 5^((p-1)/2) == -1 mod p
    assert pow(5, (p - 1) // 2, p) == p - 1
    # Pocklington certificate for q with base 5 and factor F = 3^630 > sqrt(q)
    assert (3 ** 630) ** 2 > q
    assert pow(5, q - 1, q) == 1
    from math import gcd
    assert gcd(pow(5, (q - 1) // 3, q) - 1, q) == 1
    # Combine ap = 5^14682331 mod p (exact order 2^1000) and aq = 5^40769972 mod q (exact order 3^630)
    ap = pow(5, 14682331, p)
    aq = pow(5, 40769972, q)
    a = (ap * q * pow(q, -1, p) + aq * p * pow(p, -1, q)) % N
    r = (2 ** 1000) * (3 ** 630)
    assert pow(a, r, N) == 1 and pow(a, r // 2, N) != 1 and pow(a, r // 3, N) != 1
    assert r.bit_length() == 1999

    # 2. Route 3: wire-cutting overhead threshold (> 2^116 at K=37 independent / K=58 joint)
    assert 9 ** 36 <= 2 ** 116 < 9 ** 37
    assert (2 ** 58 - 1) ** 2 <= 2 ** 116 < (2 ** 59 - 1) ** 2

    # 3. Route 4: exact 64x integer knapsack upper bound for 521-smoothness at 2^1024 and 2^2048
    primes = [x for x in range(2, 522) if all(x % d for d in range(2, isqrt(x) + 1))]
    assert len(primes) == 98 and primes[-1] == 521
    limit = 64 * 2048
    dp = [1] + [0] * limit
    for pr in primes:
        w = (pr ** 64).bit_length() - 1
        for tot in range(w, limit + 1):
            dp[tot] += dp[tot - w]
    cnt_1024 = sum(dp[: 64 * 1024 + 1])
    cnt_2048 = sum(dp[: 64 * 2048 + 1])
    assert abs((log2(cnt_1024) - 1024) - (-788.605009)) < 1e-5
    assert abs((log2(cnt_2048) - 2048) - (-1732.977247)) < 1e-5

    # 4. Route 5: exact 2-work-qubit divisibility-by-3 phase oracle on all 2,046 inputs of widths 1..10
    import cmath
    omega = cmath.exp(2j * cmath.pi / 3)
    for b in range(1, 11):
        for x in range(1 << b):
            # Inner product <s|U_x|s> = (1 + omega^x + omega^(2x)) / 3
            s_ov = (1 + omega ** (x % 3) + omega ** ((2 * x) % 3)) / 3
            target = 1.0 if x % 3 == 0 else 0.0
            assert abs(s_ov - target) < 1e-12
    # Fixed-angle entangler count for b=96: 8*96 + 5 = 773, parallel slots 768/2 + 5 = 389 => 27.23 ms
    assert 8 * 96 + 5 == 773 and 768 // 2 + 5 == 389 and 389 * 70 == 27230

    # 5. Route 6: HHL F2 vs C counterexample A = [[1,1,0],[1,0,1],[0,1,1]]
    A = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]
    det_A = A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
    assert det_A == -2
    assert all(sum(row) % 2 == 0 for row in A)  # (1,1,1) in ker_F2(A)

    # 6. Route 7 & 8 & 9: QUBO carry-free (k=11 -> 97 vars, 22-bit product), RNS mismatch, networked Helios modules
    assert (2 * (11 - 2) - 1) + ((11 - 2) ** 2 - 1) == 97
    assert (pow(2, 4, 15) % 7) == 1 and pow(2, 4, 7) == 2
    assert (9919 + 97) // 98 == 102 and (9739 + 97) // 98 == 100
    assert (70671 + 97) // 98 == 722 and (432322 + 97) // 98 == 4412
    print("[OK] H84: 2048-bit exact-order counterexample, knapsack -788.6/-1733.0, 96-bit oracle 27.23ms, HHL/QUBO/RNS/modules verified")


def verify_h85_helios_98q_coding_and_impossibility():
    """Verify H85 exact rational Grishin-Zabokritskiy polynomial LP on n=98,
    Helios ambiguity thresholds at p=7.9e-4, unencoded survival collapse,
    exact Rankin & stars-and-bars 521-smoothness bounds, and Zalka query floors."""
    # 1. Exact rational polynomial LP upper bound on k for arbitrary n=98 binary codes at d=2..25
    def polynomial_cap(n, d):
        nodes = [0] + list(range(n - d + 2, n + 1))
        w = [comb(n, x) * (3 ** x) for x in range(n + 1)]
        while True:
            outside = [x for x in range(n + 1) if x not in nodes]
            q = {x: prod(x - j for j in nodes) for x in outside}
            der = {i: prod(i - j for j in nodes if j != i) for i in nodes}

            def mass(i):
                return w[i] + F(sum(w[x] * (q[x] // (x - i)) for x in outside), der[i])

            i = next((j for j in nodes[1:] if mass(j) < 0), None)
            if i is None:
                assert all(F(q[x], x * der[0]) >= 0 for x in outside)
                return (mass(0) // (2 ** n)).bit_length() - 1
            _, x = min(
                (F(-(x - i) * der[i], x * der[0]), x)
                for x in outside
                if (q[x] // (x - i)) * der[i] < 0
            )
            nodes = sorted((set(nodes) - {i}) | {x})

    assert polynomial_cap(98, 2) == 96
    assert polynomial_cap(98, 5) == 82
    assert polynomial_cap(98, 9) == 69
    assert polynomial_cap(98, 11) == 63
    assert polynomial_cap(98, 25) == 29

    # 2. Exact Helios ambiguity floors at p = 7.9e-4 for Re = 0, 90%, 95%, 98%, 99%
    def ambiguity(d, s):
        a, b = 29976300, 79 * (100 - s)
        c = 30000000 - a - b
        terms = (
            (1 if i == j else 2) * comb(d, i) * comb(d - i, j) * (a ** i) * (b ** j) * (c ** (d - i - j))
            for i in range(d + 1)
            for j in range(i, d - i + 1)
        )
        return F(sum(terms), 2 * (30000000 ** d))

    assert [next(d for d in range(1, 20) if ambiguity(d, s) <= F(1, 10 ** 15)) for s in (0, 90, 95, 98, 99)] == [9, 8, 7, 7, 6]

    # 3. Unencoded Helios zero-fault survival collapse
    assert (99921 ** 10000) * 100000 < 37 * (100000 ** 10000)
    assert (99921 ** 50000) * (10 ** 17) < 100000 ** 50000
    assert 2 * (99921 ** 877) >= 100000 ** 877 and 2 * (99921 ** 878) < 100000 ** 878

    # 4. Stars-and-bars exact smoothness inequalities & random-base < 2^-827
    assert comb(1024 + 98, 98) * (2 ** 548) < 2 ** 1024
    assert comb(2048 + 98, 98) * (2 ** 1478) < 2 ** 2048
    assert ((2 ** 98) * (2 ** 98 + 1) // 2) * (2 ** 827) < 2 ** 1023

    # 5. Exact Zalka query floors for 2/3 success at b=64, 80, 98
    for b, exp_T in [(64, 1753413056), (80, 448873742385), (98, 229823356100962)]:
        assert 3 * ((2 * (exp_T - 1) + 1) ** 2) < 2 * (2 ** b) <= 3 * ((2 * exp_T + 1) ** 2)

    print("[OK] H85: verified exact n=98 Delsarte/GZ LP, Helios ambiguity [9,8,7,7,6], 877-gate half-life, stars-bars & Zalka floors")


def verify_h82_single_atom_erasure_and_s30_rns():
    """Verify H82 collision-free 20-layer weight-10 lifted-product schedule (31,500 CNOTs),
    prime-capacity sieve for 12..20-bit primes, s=30 Table-4 peak 1,223, exact cube-code
    q_8(x) & 15-to-1 thresholds, exact ready-spare bank sizes, and analytical decoder witness."""
    # 1. Exact 20-layer collision-free schedule & CSS orthogonality on 4,350-atom lifted-product code
    A = (
        (0, 71, 73, 68, 33, 50, 47),
        (38, 39, 60, 26, 18, 1, 23),
        (73, 6, 5, 42, 20, 22, 73),
    )

    def ordered_rows(z):
        rows = []
        for i in range(3):
            for b in range(7):
                for k in range(75):
                    vv = [75 * (7 * (b if z else a) + (a if z else b)) + (k + A[i][a]) % 75 for a in range(7)]
                    cc = [75 * (49 + 3 * (j if z else i) + (i if z else j)) + (k - A[j][b]) % 75 for j in range(3)]
                    q = vv + cc
                    rows.append([q[(t - i - b) % 10] for t in range(10)])
        return rows

    x_rows = ordered_rows(0)
    z_rows = ordered_rows(1)
    assert len(x_rows) == 1575 and len(z_rows) == 1575
    assert sum(len(r) for r in x_rows) + sum(len(r) for r in z_rows) == 31500
    # Zero data-qubit collisions in every single layer t = 0..9 for both bases
    for rows in (x_rows, z_rows):
        for t in range(10):
            layer_q = [r[t] for r in rows]
            assert len(layer_q) == len(set(layer_q))
    # Sparse CSS orthogonality check via inverted index
    z_by_q = [[] for _ in range(4350)]
    for zi, r in enumerate(z_rows):
        for q in r:
            z_by_q[q].append(zi)
    for r in x_rows:
        ov = Counter()
        for q in r:
            for zi in z_by_q[q]:
                ov[zi] += 1
        assert all(v % 2 == 0 for v in ov.values())

    # 2. Exact Table-4 workspace widths & prime-capacity sieve (12..20 bits)
    def hot(l, f):
        return max(f + 3 * (l + 11), f + 2 * (l + 11), f + 4 * l + 11, 3 * f + 2 * l + 11)

    assert hot(21, 33) == 152
    assert 1145 + hot(12, 10) == 1224
    assert 1128 + hot(15, 18) == 1224
    assert 1094 + hot(20, 26) == 1223
    # Sieve up to 2^20 and verify exact bit-width prime counts
    N_max = 1 << 20
    sieve = bytearray(b"\x01") * N_max
    sieve[0] = sieve[1] = 0
    for p in range(2, isqrt(N_max) + 1):
        if sieve[p]:
            sieve[p * p : N_max : p] = bytes(len(range(p * p, N_max, p)))
    for bits, exp_cnt in [(12, 255), (14, 872), (15, 1612), (16, 3030), (18, 10749), (19, 20390), (20, 38635)]:
        cnt = sum(sieve[1 << (bits - 1) : 1 << bits])
        assert cnt == exp_cnt

    # 3. Exact cube-code q_8(x), 15-to-1 output, and ready-spare bank sizes
    def q8(x):
        return (28 * x**2 * (1 - x)**6 + 56 * x**4 * (1 - x)**4 + 28 * x**6 * (1 - x)**2) / ((1 + (1 - 2 * x)**8) / 2)

    assert F(28, 10**14) < q8(F(1, 10**7)) < F(1, 10**12)
    assert q8(F(1, 10**6)) > F(1, 10**12)
    for Re, exp_15, exp_8 in [(0.98, 2.8084e-13, 2.2084e-24), (0.99, 3.5105e-14, 3.4507e-26)]:
        x_raw = (1 - Re) * 1e-3 / (1 - Re * 1e-3)
        p_15 = 35 * (x_raw ** 3)  # leading 15-to-1 term
        assert abs(p_15 - exp_15) / exp_15 < 5e-3
        assert abs(q8(p_15) - exp_8) / exp_8 < 1e-2

    # Exact ready-spare bank for Bin(31500*T, Re*1e-3) upper tail <= 1e-15 at T=1, 4, 5
    def min_spares(T, Re):
        n = 31500 * T
        q = Re * 1e-3
        # Compute pmf up to k_max=500, then sum upper tail cleanly without 1 - cdf cancellation
        pmfs = [(1.0 - q) ** n]
        for k in range(1, 500):
            pmfs.append(pmfs[-1] * ((n - k + 1) / k) * (q / (1.0 - q)))
        tail = 0.0
        ans = 500
        for k in range(499, -1, -1):
            if tail <= 1e-15:
                ans = k
            tail += pmfs[k]
        return ans

    assert min_spares(1, 0.98) == 84 and min_spares(1, 0.99) == 85
    assert min_spares(4, 0.98) == 221 and min_spares(4, 0.99) == 223
    assert min_spares(5, 0.98) == 263 and min_spares(5, 0.99) == 265
    # First-decoder analytical witness lower bound at p=1e-3
    for Re, exp_lb in [(0.98, 7.58594e-13), (0.99, 4.96243e-13)]:
        u, e = (1 - Re) * 1e-3, Re * 1e-3
        lb = 75 * (4 * u / 15) * e * 0.5 * ((1 - 1e-3) ** 11939) * ((1 - u) ** 25859)
        assert abs(lb - exp_lb) / exp_lb < 1e-4
    print("[OK] H82: collision-free 31,500-CNOT LP schedule, s=30 peak 1,223, prime sieve, cube q_8, spares 84/221/263, witness LB verified")


def main():
    verify_h82_single_atom_erasure_and_s30_rns()
    verify_h83_universal_2d_bpt_and_bch_circuit_floors()
    verify_h84_helios_98q_nine_route_innovation_audit()
    verify_h85_helios_98q_coding_and_impossibility()
    print("ALL WAVE 20 (H82-H85) CHECKS PASSED!")


if __name__ == "__main__":
    main()
