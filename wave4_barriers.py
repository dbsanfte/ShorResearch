#!/usr/bin/env python3
"""Pure-stdlib verification suite for Wave-4 (#3a) readout breakthroughs.

Verifies the theorems formalized in
`ShorResearch/PreconditionedReadout.lean` and
`ShorResearch/SingleWalshReadout.lean`, together with the Wave-4 exact integer
certificates from `wave4_multiblock_coupled.md` and
`wave4_signed_walsh_number_theory.md`.
"""

from fractions import Fraction
import cmath
import math


def shor_order_law(m: int, r: int):
    """Exact finite-grid Shor order law P_r(y) for Q = 2^m and order r."""
    q = 1 << m
    # P_r(y) = (1/Q) sum_{|h| < Q/r} (1 - |h|r/Q) exp(2 pi i h r y / Q)
    # Direct two-fibre closed form: Q = K*r + s, 0 <= s < r
    k_quot, rem = divmod(q, r)
    probs = []
    for y in range(q):
        angle = math.pi * r * y / q
        s_den = math.sin(angle)
        if abs(s_den) < 1e-15:
            val = ((r - rem) * k_quot * k_quot + rem * (k_quot + 1) * (k_quot + 1)) / (q * q)
        else:
            s_k = math.sin(k_quot * angle) / s_den
            s_k1 = math.sin((k_quot + 1) * angle) / s_den
            val = ((r - rem) * s_k * s_k + rem * s_k1 * s_k1) / (q * q)
        probs.append(val)
    assert abs(sum(probs) - 1.0) < 1e-12
    return probs


def marginal_chi_sq(m: int, probs, mask: int) -> float:
    """Exact chi^2(P|_F, U_k) for bitmask F on m bits."""
    k = mask.bit_count()
    bins = {}
    for y, p in enumerate(probs):
        key = y & mask
        bins[key] = bins.get(key, 0.0) + p
    return (1 << k) * sum(v * v for v in bins.values()) - 1.0


def verify_three_shift_preconditioner() -> None:
    """Verify Eq. (1)-(2) of PreconditionedReadout on finite grids."""
    print("Three-shift weighted Cauchy-Schwarz preconditioner (Eq. 1-2)")
    par = [
        (Fraction(0), Fraction(0)),
        (Fraction(93, 1000), Fraction(238, 1000)),
        (Fraction(264, 1000), Fraction(615, 1000)),
        (Fraction(185, 1000), Fraction(292, 1000)),
    ]
    # Exact algebraic weight identity sum_z h_j(z)^2 / lambda_j(z) = 1
    for t, s in par:
        if s == 0:
            assert t == 0
        else:
            c_fac = 1 + (t * t) / s
            lhs = Fraction(1, 1) / c_fac + 2 * ((t / 2) ** 2) / (c_fac * (s / 2))
            assert lhs == 1

    # Verify preconditioned_chiSq_le_young at p = 8/5, q = 4/3 on m = 8, odd r in (8, 16]
    m = 8
    big_q = 1 << m
    p_exp, q_exp = 8.0 / 5.0, 4.0 / 3.0
    tested_masks = [0b00101001, 0b01010100, 0b10010010]
    for mask in tested_masks:
        eps = [((mask >> j) & 1) if 0 <= j < m else 0 for j in range(-1, m + 3)]

        def bit(idx: int) -> int:
            return eps[idx + 1] if -1 <= idx <= m + 1 else 0

        params = []
        for j in range(m):
            if bit(j) == 1:
                params.append(None)
            elif bit(j + 1) == 1 and bit(j - 1) == 0:
                params.append((0.0, 0.0))
            elif bit(j + 1) == 1 and bit(j - 1) == 1:
                params.append((0.093, 0.238))
            elif bit(j + 1) == 0 and bit(j + 2) == 1:
                params.append((0.264, 0.615))
            else:
                params.append((0.185, 0.292))

        def eval_d_e(d: int):
            a_val, b_val = 1.0, 1.0
            d_den, e_mul = 1.0, 1.0
            for j in range(m):
                ang = math.pi * ((d << j) % big_q) / big_q
                c_ang = abs(math.cos(ang))
                u_ang = math.cos(2.0 * ang)
                if params[j] is None:
                    b_val *= c_ang
                else:
                    t, s = params[j]
                    c_fac = (1.0 + t * t / s) if s > 0 else 1.0
                    a_val *= c_ang
                    d_den *= 1.0 + t * u_ang
                    e_mul *= c_fac * (1.0 + s * u_ang)
            return a_val / d_den, b_val * e_mul

        d_table = [0.0] * big_q
        e_table = [0.0] * big_q
        for d in range(big_q):
            d_table[d], e_table[d] = eval_d_e(d)

        for r in range(9, 16, 2):
            probs = shor_order_law(m, r)
            chi2 = marginal_chi_sq(m, probs, mask)
            h_max = (big_q - 1) // r
            d_hs = [
                (1.0 - abs(h) * r / big_q) * d_table[(h * r) % big_q]
                for h in range(-h_max, h_max + 1)
                if h != 0
            ]
            u_max = (2 * big_q - 1) // r
            e_us = [
                e_table[(u * r) % big_q]
                for u in range(-u_max, u_max + 1)
                if u != 0
            ]
            diag = e_table[0] * sum(x * x for x in d_hs)
            young = (sum(x ** p_exp for x in d_hs) ** (2.0 / p_exp)) * (
                sum(y ** q_exp for y in e_us) ** (1.0 / q_exp)
            )
            assert chi2 <= diag + young + 1e-11, (mask, r, chi2, diag + young)
    print("  Exact shift identities and Eq. (2) verified across m=8 masks and odd orders.")


def verify_exact_integer_thresholds() -> None:
    """Verify exact Wave-4 rational and integer threshold inequalities."""
    print("\nWave-4 exact integer thresholds & obstructions")
    # 1. Lean kernel-checked 7/20 > 14/41 and full 933/2500 > 14/41
    assert Fraction(7, 20) > Fraction(14, 41)
    assert Fraction(933, 2500) > Fraction(14, 41)
    assert 933 * 41 > 14 * 2500
    # 2. Coupled full-grid 2D certificate crosses half density: 13/25 = 0.52 > 1/2
    assert 155 ** 12 * 253 ** 13 < 200 ** 25
    assert Fraction(13, 25) > Fraction(1, 2)
    # 3. 6-factor unsigned block continuum obstruction at 33/100: G - L = 1/800 > 0
    a_slope = Fraction(2178, 10000)
    b_slope = Fraction(589, 10000)
    l_cost = 2 * a_slope + b_slope
    g_const = (Fraction(12595, 10000) + Fraction(732, 1000) - 1) / 2
    assert g_const - l_cost == Fraction(1, 800)
    # 4. Single-Walsh sparse (29/84 > 14/41) and localized (3/8 > 14/41) integer checks
    assert 86 ** 2 < 2 ** 13 and 29 * 41 > 14 * 84
    assert 290 ** 2 < 2 ** 17 and 3 * 41 > 14 * 8
    assert Fraction(3, 8) + Fraction(17, 144) - Fraction(1, 2) == Fraction(-1, 144)
    # 5. Half-norm minimum obstruction at density 1/3: (17/6)^2 > 8
    assert 17 ** 2 > 8 * 6 ** 2
    print("  7/20, 933/2500, 13/25 (>1/2), 33/100 obstruction, 29/84, and 3/8 checks passed.")


def verify_single_walsh_and_xor_identities() -> None:
    """Verify SingleWalshReadout identities (Eq. 1, Eq. 6, and 5/216 endpoint)."""
    print("\nSingle-Walsh sparse/two-bit bounds, XOR autocorrelation (Eq. 6), and 5/216 endpoint")
    # 1. Eq. (6): exact physical XOR autocorrelation identity at m = 8, b = 2 (L = 4), odd r in (8, 16]
    m = 8
    big_q = 1 << m
    b = 2
    big_l = 1 << b
    for r in range(9, 16, 2):
        assert 2 * big_l <= r
        probs = shor_order_law(m, r)
        # Precompute additive autocorrelation A_r(t)
        add_auto = {}
        for t in range(-big_l, big_l + 1):
            add_auto[t] = sum(probs[y] * probs[(y + t) % big_q] for y in range(big_q))
        for z in range(1, big_l):
            lhs = sum(probs[y] * probs[y ^ z] for y in range(big_q))
            rhs = sum(add_auto[(a ^ z) - a] for a in range(big_l)) / big_l
            assert abs(lhs - rhs) < 1e-13, (r, z, lhs, rhs)
    print("  Eq. (6) XOR-autocorrelation identity verified to < 1e-13 across m=8, L=4, odd r.")

    # 2. Eq. (1) and two-bit bound on m = 8 (n = 4, R = 8, N = 4)
    n = 4
    r_lo = 1 << (n - 1)
    rs = list(range(r_lo + 1, 2 * r_lo, 2))
    def num_divisors(x: int) -> int:
        cnt = 0
        for d in range(1, math.isqrt(x) + 1):
            if x % d == 0:
                cnt += 1 if d * d == x else 2
        return cnt

    d_q = max(num_divisors(x) for x in range(1, big_q))
    order_laws = {r: shor_order_law(m, r) for r in rs}
    # Check all two-bit characters on m = 8
    two_bit_max_ratio = 0.0
    for i in range(m):
        for j in range(i + 1, m):
            gamma = (1 << i) | (1 << j)
            mean_sq = sum(
                (
                    sum(
                        p * (-1.0 if ((y & gamma).bit_count() & 1) else 1.0)
                        for y, p in enumerate(order_laws[r])
                    )
                    ** 2
                )
                for r in rs
            ) / len(rs)
            bound = (2.0 * d_q * ((m + 2) ** 2)) / len(rs)
            assert mean_sq <= bound + 1e-12
            two_bit_max_ratio = max(two_bit_max_ratio, r_lo * mean_sq)
    print(f"  All {m*(m-1)//2} two-bit Walsh characters at m=8 obey Eq. (1) (max R*E[B^2] = {two_bit_max_ratio:.4f}).")

    # 3. Universal half-density lower bound >= 5/216 at m = 10 (n = 5)
    m10 = 10
    n10 = 5
    r10 = 1 << (n10 - 1)
    rs10 = list(range(r10 + 1, 2 * r10, 2))
    laws10 = [shor_order_law(m10, r) for r in rs10]
    sample_half_masks = [0b0000011111, 0b1111100000, 0b1010101010, 0b0101010101, 0b1100110010]
    min_mean = float("inf")
    for mask in sample_half_masks:
        assert mask.bit_count() == n10
        mean_chi2 = sum(marginal_chi_sq(m10, p, mask) for p in laws10) / len(laws10)
        assert mean_chi2 >= 5.0 / 216.0 - 1e-12, (bin(mask), mean_chi2)
        min_mean = min(min_mean, mean_chi2)
    print(f"  m=10 half-density masks obey universal mean chi^2 >= 5/216 (min sampled = {min_mean:.5f} >= {5/216:.5f}).")


def main() -> None:
    verify_three_shift_preconditioner()
    verify_exact_integer_thresholds()
    verify_single_walsh_and_xor_identities()
    print("\nAll Wave-4 assertions passed.")


if __name__ == "__main__":
    main()
