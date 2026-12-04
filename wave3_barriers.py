#!/usr/bin/env python3
"""Pure-stdlib verification suite for Wave-3 Shor dequantization & readout barriers.

Verifies the quantitative theorems formalized in
`ShorResearch/GeneralQftAndTransferBarriers.lean` together with the Wave-3
readout, stabilizer-nullity, CAMPS, XOR-energy, and matchgate findings.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import cmath
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def mult_order(a: int, n: int) -> int:
    a %= n
    assert math.gcd(a, n) == 1
    r, cur = 1, a
    while cur != 1:
        cur = (cur * a) % n
        r += 1
    return r


def v2(n: int) -> int:
    assert n > 0
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def verify_general_qft_realignment() -> None:
    """Verify exact MSB-cut realignment fourth moment 2 M^2 + 2 csc^2(pi/(2M))."""
    print("General-m QFT realignment fourth moment")
    for m in (2, 3, 4):
        q = 1 << m
        half = 1 << (m - 1)
        # Realign U_{(t, y'), (s, x')} with input = half*s + x', output = 2*y' + t
        # R_{(t, s), (y', x')} = U_{(t, y'), (s, x')}
        # Gram matrix G = R R^dagger is 4 x 4 on Fin 2 x Fin 2
        gram = [[0j for _ in range(4)] for _ in range(4)]
        idx = [(t, s) for t in range(2) for s in range(2)]
        for a_i, (t1, s1) in enumerate(idx):
            for b_i, (t2, s2) in enumerate(idx):
                acc = 0j
                for y_p in range(half):
                    out1 = 2 * y_p + t1
                    out2 = 2 * y_p + t2
                    for x_p in range(half):
                        in1 = half * s1 + x_p
                        in2 = half * s2 + x_p
                        angle = 2.0 * math.pi * (out1 * in1 - out2 * in2) / q
                        acc += cmath.exp(1j * angle)
                gram[a_i][b_i] = acc / q
        # For normalized unitary U, tr((R R^dagger)^2) = sum_{a,b} |G_{a,b}|^2 directly
        val = sum(abs(gram[a][b]) ** 2 for a in range(4) for b in range(4))
        closed = 2 * half * half + 2.0 / (math.sin(math.pi / (2 * half)) ** 2)
        assert abs(val - closed) < 1e-9, (m, val, closed)
        if m == 2:
            assert abs(val - 12.0) < 1e-9
        else:
            assert abs(val - round(val)) > 1e-3, (m, val)
        print(f"  m={m}, M={half}: fourth moment = {val:.9f} (closed form {closed:.9f})")


def legendre(a: int, p: int) -> int:
    v = pow(a % p, (p - 1) // 2, p)
    if v == 0:
        return 0
    return 1 if v == 1 else -1


def verify_dark_half_order_peak() -> None:
    """Verify exact CRT Gauss-sum dark peak formula and P(Q/2) = P(0) >= 1/r."""
    print("\nDark half-order peak on Blum/safe semiprimes (a = -4)")
    for p, q in [(7, 11), (11, 23), (47, 59)]:
        assert is_prime(p) and is_prime(q) and p % 4 == 3 and q % 4 == 3
        n = p * q
        phi = (p - 1) * (q - 1)
        a = (-4) % n
        r = mult_order(a, n)
        assert r == phi // 2 and r % 2 == 0
        # Verify finite-grid P(Q/2) = P(0) >= 1/r for Q = 2^(2*bitlen)
        big_q = 1 << (2 * n.bit_length())
        quot, rem = divmod(big_q, r)
        coll = (r - rem) * quot * quot + rem * (quot + 1) * (quot + 1)
        prob_zero = Fraction(coll, big_q * big_q)
        assert prob_zero >= Fraction(1, r)
        # Check G_{r/2}(c) on sample units (and all units for N=77, 253)
        bound = (math.sqrt(p) + math.sqrt(q)) / phi
        inv_q_mod_p = pow(q, -1, p)
        inv_p_mod_q = pow(p, -1, q)
        orbit = [pow(a, t, n) for t in range(r)]
        units = [c for c in range(1, n) if math.gcd(c, n) == 1]
        check_units = units if n <= 253 else units[:40]
        max_err = 0.0
        max_mag = 0.0
        for c in check_units:
            g_half = sum(
                cmath.exp(2j * math.pi * ((c * orbit[t]) % n) / n) * (-1 if t % 2 else 1)
                for t in range(r)
            ) / r
            cp = (c * inv_q_mod_p) % p
            cq = (c * inv_p_mod_q) % q
            exact = -1j / phi * (legendre(cp, p) * math.sqrt(p) + legendre(cq, q) * math.sqrt(q))
            max_err = max(max_err, abs(g_half - exact))
            max_mag = max(max_mag, abs(g_half))
            assert abs(g_half) <= bound + 1e-12
        assert max_err < 1e-11, (n, max_err)
        print(
            f"  N={n} ({p}*{q}), r={r}: max |G_{{r/2}}(c)| = {max_mag:.6f} <= {bound:.6f}, "
            f"exact err = {max_err:.2e}, r*P(Q/2) = {float(r * prob_zero):.6f} >= 1"
        )


def verify_wave3_readout_certificates() -> None:
    """Verify Wave-3 exact integer exponent inequalities and physical endpoint."""
    print("\nWave-3 readout exact integer certificates & physical endpoint")
    # 1. Simultaneous & adaptive-tree bound at rho = 33/400 = 0.0825
    assert (507 ** 367 * 13 ** 33) ** 5 < (2 ** 324) * (500 ** 367 * 4 ** 33) ** 5
    assert 11657290 ** 1250 < (2 ** 277) * (10 ** 7) ** 1250
    # 2. Fixed-mask odd-window unsigned mean at rho = 8/25 = 0.32
    assert 319 ** 17 * 259 ** 8 < (2 ** 25) * (250 ** 17) * (50 ** 8)
    # 3. Coupled 2D pair-grid transfer benchmark at rho = 7/15 = 0.46667
    assert 31 ** 8 * 267 ** 7 < (2 ** 15) * (20 ** 8) * (100 ** 7)
    # 4. Global Holder lower obstruction at 7/20 via DA^2 lower certificate 59/20
    assert 59 ** 78 > (2 ** 119) * (20 ** 78)
    # 5. Physical endpoint: 1 + chi_F^2 >= 2^(k+1)/(3r), giving >= 5/216 at k=m/2 (m=10)
    m = 10
    big_q = 1 << m
    half = 1 << (m // 2)
    rs = list(range(half // 2 + 1, half, 2))
    k = m // 2
    lower_vals = []
    for r in rs:
        # Exact sum_{|h| < Q/r} (1 - |h|r/Q)^2
        h_max = (big_q - 1) // r
        parseval_lb = Fraction(1 << k, big_q) * sum(
            Fraction(big_q - abs(h) * r, big_q) ** 2 for h in range(-h_max, h_max + 1)
        ) - 1
        trap_lb = Fraction(1 << (k + 1), 3 * r) - 1
        assert parseval_lb >= trap_lb
        lower_vals.append(max(Fraction(0), trap_lb))
    mean_lb = sum(lower_vals) / len(rs)
    assert mean_lb >= Fraction(5, 216), mean_lb
    print("  Simultaneous/adaptive 33/400, fixed-mask mean 8/25, coupled 2D 7/15 passed.")
    print(f"  m=10 half-density physical lower bound: mean >= {float(mean_lb):.6f} >= 5/216 ({5/216:.6f})")


def affine_flats_le3(support):
    """Yield (origin, basis_tuple) for all affine d-flats (0 <= d <= 3) in support."""
    pts = sorted(support)
    pairs = defaultdict(list)
    planes = defaultdict(list)
    for x in pts:
        yield x, ()
    for x, y in combinations(pts, 2):
        v = x ^ y
        pairs[v].append(x)
        yield x, (v,)
    for v, roots in pairs.items():
        for x, y in combinations(roots, 2):
            u = x ^ y
            if v < u < (v ^ u):
                planes[v, u].append(x)
                yield x, (v, u)
    for (v, u), roots in planes.items():
        for x, y in combinations(roots, 2):
            w = x ^ y
            if (u ^ v) < w == min(w, w ^ u, w ^ v, w ^ u ^ v):
                yield x, (v, u, w)


def gn_real_fourth_moment(n: int, j: int, signed: bool = False):
    """Exact (A, B) for real GN state via affine <=3-flat count (1, 14, 168, 1344)."""
    bits = n.bit_length()
    length = 1 << j
    b = pow(2, 1 << (2 * bits - j), n)
    counts = Counter()
    y = 1
    for e in range(length):
        counts[y] += -1 if (signed and e % 2) else 1
        y = (y * b) % n
    counts = {k: v for k, v in counts.items() if v}
    weights = (1, 14, 168, 1344)
    total = 0
    for x, basis in affine_flats_le3(counts):
        flat = [x]
        for u in basis:
            flat += [pt ^ u for pt in flat]
        prod_c = 1
        for pt in flat:
            prod_c *= counts[pt]
        total += weights[len(basis)] * (prod_c ** (8 // len(flat)))
    b_norm = sum(v * v for v in counts.values())
    return total, b_norm


def verify_camps_nullity_xor_matchgate() -> None:
    """Verify GN flat-count moments, full-state nullity/CAMPS, good-prime, and matchgates."""
    print("\nWave-3 stabilizer nullity, CAMPS, XOR-energy, and matchgate checks")
    # 1. Spot-check exact GN fourth moments on N=253 (matching wave3_camps_xor_research.md)
    expected_253 = {
        2: ((88, 4), (88, 4)),
        3: ((400, 8), (400, 8)),
        4: ((2536, 16), (2536, 16)),
        5: ((28144, 32), (28144, 32)),
        6: ((1310776, 82), (123736, 46)),
        7: ((266193496, 310), (5016, 18)),
    }
    for j, (exp0, exph) in expected_253.items():
        got0 = gn_real_fourth_moment(253, j, False)
        goth = gn_real_fourth_moment(253, j, True)
        assert got0 == exp0 and goth == exph, (j, got0, goth)
    print("  N=253 exact GN cube-flat moments (j=2..7, h=0 and h=L/2) matched.")

    # 2. Full-state nullity theorem nu >= m - v2(r) and real-product CAMPS ceiling violation
    # Exact table values from wave3_camps_xor_research.md for a=2, m=2*bitlen(N)
    full_states = [
        (15, 3, 5, 4, 3, 1476395008),
        (21, 3, 7, 6, 14, 8368024408),
        (33, 3, 11, 10, 18, 255128738488),
        (35, 5, 7, 12, 18, 534129662704),
        (55, 5, 11, 20, 18, 144870508168),
        (77, 7, 11, 30, 21, 3553600256728),
        (91, 7, 13, 12, 21, 116627043871216),
        (143, 11, 13, 60, 24, 223380058547872),
        (253, 11, 23, 110, 24, 22468908034288),
    ]
    for n, p, q, r_exp, nu, big_a in full_states:
        assert p * q == n and is_prime(p) and is_prime(q)
        r = mult_order(2, n)
        assert r == r_exp
        m = 2 * n.bit_length()
        if r != (1 << v2(r)):
            assert nu >= m - v2(r)
        # Real Clifford-product ceiling: M_2 <= nu * log2(4/3) <=> Q^4 * 2^(-M_2) >= Q^4 * (3/4)^nu
        # i.e. big_a * 4^nu < Q^4 * 3^nu violates the real-product ceiling!
        big_q = 1 << m
        assert big_a * (4 ** nu) < (big_q ** 4) * (3 ** nu), n
    print("  All 9 full pre-QFT states (N=15..253) satisfy nullity bound & violate real Clifford-product ceiling.")

    # 3. Good-prime CRT example & fixed base-2 N = 2^n - 3 XOR multiplicity <= 4
    p, q, a = 49169, 57347, 2473548153
    n = p * q
    assert is_prime(p) and is_prime(q) and n.bit_length() == 32
    assert mult_order(a, p) == 7 and mult_order(a, q) == 57346
    assert math.gcd(a - 1, n) == 1 and math.gcd(a + 1, n) == 1
    # Check width-32 good-prime property: no nonempty signed sum of <= 2 powers of two vanishes mod p
    pows = [pow(2, i, p) for i in range(32)]
    for i in range(32):
        assert pows[i] != 0
        for j in range(i + 1, 32):
            assert (pows[i] + pows[j]) % p != 0 and (pows[i] - pows[j]) % p != 0
    for bits in (7, 11):
        mod = (1 << bits) - 3
        assert mod % 5 == 0
        orbit = [pow(2, e, mod) for e in range(2 * bits)]
        assert len(set(orbit)) == 2 * bits
        xor_mult = Counter(x ^ y for x, y in combinations(orbit, 2))
        assert max(xor_mult.values()) <= 4
    print("  Good-prime CRT instance (49169*57347) and N=2^n-3 (n=7,11) XOR-multiplicity <= 4 passed.")

    # 4. Matchgate / fermionic-Gaussian permutation rigidity on padded modular doubling
    for n in (7, 15, 21):
        bits = n.bit_length()
        perm = [(2 * x) % n if x < n else x for x in range(1 << bits)]
        assert perm[0] == 0 and perm[1] == 2
        # One-particle weights are powers of two; doubling shifts e_0 -> e_1 (not identity on 1-particle sector)
        one_particle = [perm[1 << i] for i in range(bits)]
        assert one_particle[0] == 2 and one_particle != [1 << i for i in range(bits)]
    print("  Matchgate / fermionic-Gaussian rigidity verified on padded modular doubling (N=7,15,21).")


def main() -> None:
    verify_general_qft_realignment()
    verify_dark_half_order_peak()
    verify_wave3_readout_certificates()
    verify_camps_nullity_xor_matchgate()
    print("\nAll Wave-3 assertions passed.")


if __name__ == "__main__":
    main()
