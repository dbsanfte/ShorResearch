#!/usr/bin/env python3
"""Pure-stdlib verification suite for Wave-5 half-density ceiling & uniform Walsh theorems.

Verifies the theorems formalized in
`ShorResearch/PreconditionedCeiling.lean` and
`ShorResearch/UniformWalshAndHybridBasis.lean`, together with the exact
rational certificates from `wave5_precond_to_half.md` and
`wave5_walsh_to_half.md`.
"""

from fractions import Fraction
import cmath
import math


def mechanical_mask(a: int, b: int, t: int):
    """Bit indices of the mechanical word of density a/b repeated t times."""
    return [j for j in range(b * t) if (j * a) // b < ((j + 1) * a) // b]


def verify_preconditioned_young_ceiling() -> None:
    """Verify every exact rational inequality in the < 1/2 ceiling proof (wave5 §2)."""
    print("Arbitrary-width preconditioned Young ceiling (<= 99/200 < 1/2)")

    def prod_lt_pow2(factors, exp_frac: Fraction) -> bool:
        den = exp_frac.denominator
        for _, v in factors:
            den = math.lcm(den, v.denominator)
        lhs = Fraction(1, 1)
        for base, v in factors:
            lhs *= base ** int(den * v)
        rhs = Fraction(2, 1) ** int(den * exp_frac)
        return lhs < rhs

    for r in (Fraction(99, 200), Fraction(1, 2)):
        i_run = 3 * r - 1
        j_run = 1 - 2 * r
        assert prod_lt_pow2(
            [
                (1 + 2 * Fraction(1, 2) ** 8, i_run),
                (1 + 2 * sum(Fraction(x, 4) ** 8 for x in (1, 2, 3)), j_run),
            ],
            Fraction(49, 1000) - 8 * (Fraction(1, 2) - r),
        )
        assert prod_lt_pow2([(Fraction(3, 4), i_run), (Fraction(11, 16), j_run)], Fraction(-206, 1000))
        assert prod_lt_pow2([(Fraction(3, 4), r)], Fraction(-199, 1000))
        assert prod_lt_pow2([(Fraction(21, 16), r)], Fraction(1, 5))

    # 1 / (4 sin(pi/8)) <= 21/32 check: 626^2 > 2 * 441^2
    assert 626 ** 2 > 2 * (441 ** 2)

    # Piecewise-linear Young exponent > 1.001 at all vertices u in {1, 3/2, 861/500, 2}
    for u in (Fraction(1), Fraction(3, 2), Fraction(861, 500), Fraction(2)):
        a_part = u * Fraction(99, 200) + 2 * (u - 1) * Fraction(103, 1000)
        e_part = (
            (2 - u) * Fraction(101, 200)
            - Fraction(49, 1000)
            + (3 - 2 * u) * (Fraction(3, 40) if u <= Fraction(3, 2) else Fraction(1, 5))
        )
        if u <= Fraction(861, 500):
            assert a_part + e_part > Fraction(1001, 1000)
        else:
            assert a_part > Fraction(1001, 1000)
        if u == Fraction(861, 500):
            assert a_part > Fraction(1001, 1000)

    # Direct finite-grid verification of exact R_C^8 and S_4(A)/S_2(A) formulas on a 10-bit
    # concatenation of 01 (i=2) and 001 (j=2): density 4/10 (every queried bit isolated!)
    m = 10
    big_q = 1 << m
    # Bits 1, 3 (from two 01 blocks) and 6, 9 (from two 001 blocks): free runs have lengths 1,1,2,2
    queried = {1, 3, 6, 9}
    free_bits = [j for j in range(m) if j not in queried]
    free_set = set()
    for mask in range(1 << len(free_bits)):
        val = 0
        for idx, b in enumerate(free_bits):
            if (mask >> idx) & 1:
                val |= 1 << b
        free_set.add(val)
    c_size = len(free_set)
    r_c_8 = Fraction(0)
    for z in range(big_q):
        ov = sum(1 for x in free_set if (x + z) % big_q in free_set)
        r_c_8 += Fraction(ov, c_size) ** 8
    exact_r8 = (1 + 2 * Fraction(1, 2) ** 8) ** 2 * (
        1 + 2 * sum(Fraction(x, 4) ** 8 for x in (1, 2, 3))
    ) ** 2
    assert r_c_8 == exact_r8, (r_c_8, exact_r8)

    # Verify S_4(A) / S_2(A) = (3/4)^2 * (11/16)^2
    s2, s4 = 0.0, 0.0
    for d in range(big_q):
        a_d = 1.0
        for j in free_bits:
            a_d *= abs(math.cos(math.pi * ((d << j) % big_q) / big_q))
        s2 += a_d ** 2
        s4 += a_d ** 4
    expected_ratio = float((Fraction(3, 4) ** 2) * (Fraction(11, 16) ** 2))
    assert abs((s4 / s2) - expected_ratio) < 1e-12
    print("  All ceiling rational inequalities and finite-grid overlap/moment formulas passed.")


def verify_uniform_walsh_and_thue_morse() -> None:
    """Verify (53/40)^m bound, Thue-Morse (21/16)^(m-1) lower bound, and B_{M-1} > 1/64."""
    print("\nUniform Walsh power saving (53/40)^m and Thue-Morse spike B_{M-1} > 1/64")
    # 1. Exact rational super-eigenfunction check: lam = 2/7, rho = 53/40
    lam = Fraction(2, 7)
    rho = Fraction(53, 40)
    a_c = rho - lam
    b_c = rho * lam
    assert 4 * b_c * (a_c - b_c) == Fraction(1961, 1960)
    assert 53 ** 32 < (2 ** 13) * (40 ** 32)
    # Lower bound check for Thue-Morse: g(x) = 1 + (5/16) sin(pi x), 361^2 < 2*256^2, 21^64 > 2^25 * 16^64
    assert 361 ** 2 < 2 * (256 ** 2)
    assert 21 ** 64 > (2 ** 25) * (16 ** 64)

    # 2. Direct finite-grid verification for ALL 2^6 Walsh words at m=6, and Thue-Morse at m=4,6,8
    def walsh_l1(m: int, gamma: int) -> float:
        q = 1 << m
        tot = 0.0
        for d in range(q):
            prod = 1.0
            for j in range(m):
                ang = math.pi * ((d << j) % q) / q
                prod *= abs(math.sin(ang)) if ((gamma >> j) & 1) else abs(math.cos(ang))
            tot += prod
        return tot

    upper6 = (53.0 / 40.0) ** 6
    max_l1_6 = max(walsh_l1(6, g) for g in range(1 << 6))
    assert max_l1_6 <= upper6 + 1e-12
    for m in (4, 6, 8):
        tm = walsh_l1(m, (1 << m) - 1)
        assert (21.0 / 16.0) ** (m - 1) - 1e-12 <= tm <= (53.0 / 40.0) ** m + 1e-12

    # 3. Persistent Thue-Morse spike rational integral check & direct m=16 (n=8, r=255) evaluation
    # J = int_0^(3/4) (1 - 5x^2/3)^2 dx = [x - (10/9)x^3 + (5/9)x^5]_0^(3/4)
    x0 = Fraction(3, 4)
    j_int = x0 - Fraction(10, 9) * (x0 ** 3) + Fraction(5, 9) * (x0 ** 5)
    assert j_int == Fraction(423, 1024)
    assert Fraction(5, 2) * j_int - 1 == Fraction(67, 2048)
    assert Fraction(67, 2048) - Fraction(4, 255) > Fraction(1, 64)

    # Direct exact bias B_{255}(0xffff) at m=16 via two-fibre law
    m16 = 16
    q16 = 1 << m16
    r = 255
    k_q, rem = divmod(q16, r)
    bias = 0.0
    for y in range(q16):
        ang = math.pi * r * y / q16
        sd = math.sin(ang)
        if abs(sd) < 1e-15:
            p_y = ((r - rem) * k_q * k_q + rem * (k_q + 1) * (k_q + 1)) / (q16 * q16)
        else:
            sk = math.sin(k_q * ang) / sd
            sk1 = math.sin((k_q + 1) * ang) / sd
            p_y = ((r - rem) * sk * sk + rem * sk1 * sk1) / (q16 * q16)
        sign = -1.0 if (y.bit_count() & 1) else 1.0
        bias += sign * p_y
    assert bias > 1.0 / 64.0 and 0.287 < bias < 0.288, bias
    print(f"  m=6 max ||w_hat||_1 = {max_l1_6:.4f} <= {upper6:.4f}; m=16 Thue-Morse B_255 = {bias:.6f} > 1/64.")


def verify_hybrid_basis_and_scattered_upgrades() -> None:
    """Verify hybrid Walsh+cyclic Parseval and scattered 3/7 & 3/8 (m/64) certificates."""
    print("\nHybrid Walsh+cyclic Fourier basis and scattered 3/7 & 3/8 (m/64) upgrades")
    # 1. Exact rational certificates for 3/8 (c=64) and 3/7 (c=144)
    for c, h_bound, pow_e, bit_e in [(64, 244, 16, 127), (144, 1131, 4, 41)]:
        a_c = 2 * (1 + Fraction(8, 25) * (Fraction(c, 2) - 1))
        h_c = (9 + a_c * a_c) / 2
        assert h_c < h_bound
        assert (h_bound ** pow_e) < (2 ** bit_e)
    assert Fraction(3, 8) + Fraction(127, 1024) - Fraction(1, 2) == Fraction(-1, 1024)
    assert Fraction(3, 7) + Fraction(41, 576) - Fraction(1, 2) == Fraction(-1, 4032)

    # 2. Direct Parseval identity for hybrid basis (Walsh on interior I=[2,6), cyclic on exterior runs {0,1} and {6,7})
    m = 8
    q = 1 << m
    r = 11
    k_q, rem = divmod(q, r)
    probs = []
    for y in range(q):
        ang = math.pi * r * y / q
        sd = math.sin(ang)
        if abs(sd) < 1e-15:
            probs.append(((r - rem) * k_q * k_q + rem * (k_q + 1) * (k_q + 1)) / (q * q))
        else:
            sk = math.sin(k_q * ang) / sd
            sk1 = math.sin((k_q + 1) * ang) / sd
            probs.append(((r - rem) * sk * sk + rem * sk1 * sk1) / (q * q))

    # Mask F = {0, 1, 3, 6, 7}: interior I = {2,3,4,5} -> F cap I = {3}; exterior runs = {0,1} (len 2) and {6,7} (len 2)
    mask = (1 << 0) | (1 << 1) | (1 << 3) | (1 << 6) | (1 << 7)
    bins = {}
    for y, p in enumerate(probs):
        bins[y & mask] = bins.get(y & mask, 0.0) + p
    chi2_direct = (1 << 5) * sum(v * v for v in bins.values()) - 1.0

    # Hybrid basis: (a_low in Z/4, w_mid in {0,1}, a_high in Z/4), omitting (0, 0, 0)
    chi2_hybrid = 0.0
    for a_low in range(4):
        for w_mid in range(2):
            for a_high in range(4):
                if a_low == 0 and w_mid == 0 and a_high == 0:
                    continue
                acc = 0j
                for y, p in enumerate(probs):
                    v_low = y & 3
                    v_mid = (y >> 3) & 1
                    v_high = (y >> 6) & 3
                    ph = cmath.exp(2j * math.pi * (a_low * v_low / 4.0 + a_high * v_high / 4.0))
                    if w_mid and v_mid:
                        ph = -ph
                    acc += p * ph
                chi2_hybrid += abs(acc) ** 2
    assert abs(chi2_direct - chi2_hybrid) < 1e-12, (chi2_direct, chi2_hybrid)
    print(f"  Hybrid Parseval exact match ({chi2_direct:.8f} vs {chi2_hybrid:.8f}); 3/7 and 3/8 rational checks passed.")


def main() -> None:
    verify_preconditioned_young_ceiling()
    verify_uniform_walsh_and_thue_morse()
    verify_hybrid_basis_and_scattered_upgrades()
    print("\nAll Wave-5 assertions passed.")


if __name__ == "__main__":
    main()
