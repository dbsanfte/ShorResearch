import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import ShorResearch.OddCycleResolvent

namespace ShorResearch.OddCycle

open Finset
open scoped ArithmeticFunction.Moebius

/-!
Formalization of the odd-cycle resolvent recovery guarantees and classical
evaluation obstructions from `odd_cycle_resolvent.py`, `weak_resolvent.py`,
and `finite_resolvent.py`:

1. Sign-flip threshold on `[0, 2d)` validating doubling + binary search from
   any trace estimator with absolute error strictly below `1/2`.
2. Discrete Parseval identity on the `d`-point grid, exact spectral energy `d/4`,
   per-root Monte Carlo variance `(d-1)/4`, sparse Laurent approximation
   obstruction `(d - |S|)/4`, and general filter lower bound `d * c^2`.
3. Möbius inversion for the primitive-root trace `T_prim`.
4. Finite-ring Euler moments `(1 + g^k)⁻¹` and the exact Cauchy determinant
   formula showing Euler-moment minors vanish iff two row or column powers collide.
-/

/-! ### 1. Sign-Flip Threshold for Order Recovery (`odd_cycle_resolvent.py`) -/

/-- For odd `d` and `e < 2d`, the shifted trace sign `(-1)^(e mod d)` agrees
with `(-1)^e` precisely before the first return `e = d`. -/
theorem odd_mod_sign_agrees_iff {d e : ℕ} (odd : Odd d) (he : e < 2 * d) :
    ((-1 : ℝ) ^ (e % d) = (-1 : ℝ) ^ e) ↔ e < d := by
  have hd : 0 < d := odd.pos
  have heq : ((-1 : ℝ) ^ (e % d) = (-1 : ℝ) ^ e) ↔ (Even (e % d) ↔ Even e) := by
    by_cases h1 : Even (e % d) <;> by_cases h2 : Even e
    · simp [h1, h2, h1.neg_one_pow, h2.neg_one_pow]
    · have ho2 : Odd e := Nat.not_even_iff_odd.mp h2
      simp [h1, h2, h1.neg_one_pow, ho2.neg_one_pow]
      norm_num
    · have ho1 : Odd (e % d) := Nat.not_even_iff_odd.mp h1
      simp [h1, h2, ho1.neg_one_pow, h2.neg_one_pow]
      norm_num
    · have ho1 : Odd (e % d) := Nat.not_even_iff_odd.mp h1
      have ho2 : Odd e := Nat.not_even_iff_odd.mp h2
      simp [h1, h2, ho1.neg_one_pow, ho2.neg_one_pow]
  rw [heq]
  by_cases hlt : e < d
  · simp [hlt, Nat.mod_eq_of_lt hlt]
  · have hmod : e % d = e - d := by
      have hge : d ≤ e := by omega
      have hlt' : e - d < d := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt']
    have hsum : e - d + d = e := Nat.sub_add_cancel (by omega)
    have heven_e : Even e ↔ (Even (e - d) ↔ Even d) := by
      simpa [hsum] using (Nat.even_add (m := e - d) (n := d))
    have hne : ¬ Even d := Nat.not_even_iff_odd.mpr odd
    have hflip : ¬ (Even (e - d) ↔ Even e) := by tauto
    simp [hlt, hmod, hflip]

/-- Any real estimator within `< 1/2` of the normalized trace `(-1)^(e mod d) / 2`
recovers the exact threshold predicate `e < d` on `[0, 2d)`. -/
theorem trace_approx_threshold {d e : ℕ} (odd : Odd d) (he : e < 2 * d)
    {est : ℝ} (herr : |est - (-1 : ℝ) ^ (e % d) / 2| < 1 / 2) :
    ((0 < est) ↔ Even e) ↔ e < d := by
  have hsign : (0 < est) ↔ Even (e % d) := by
    rw [abs_sub_lt_iff] at herr
    by_cases h : Even (e % d)
    · rw [h.neg_one_pow] at herr
      simp [h]; linarith
    · have ho : Odd (e % d) := Nat.not_even_iff_odd.mp h
      rw [ho.neg_one_pow] at herr
      simp [h]; linarith
  rw [hsign]
  have hiff := odd_mod_sign_agrees_iff odd he
  rw [← hiff]
  by_cases h1 : Even (e % d) <;> by_cases h2 : Even e
  · simp [h1, h2, h1.neg_one_pow, h2.neg_one_pow]
  · have ho2 : Odd e := Nat.not_even_iff_odd.mp h2
    simp [h1, h2, h1.neg_one_pow, ho2.neg_one_pow]
    norm_num
  · have ho1 : Odd (e % d) := Nat.not_even_iff_odd.mp h1
    simp [h1, h2, ho1.neg_one_pow, h2.neg_one_pow]
    norm_num
  · have ho1 : Odd (e % d) := Nat.not_even_iff_odd.mp h1
    have ho2 : Odd e := Nat.not_even_iff_odd.mp h2
    simp [h1, h2, ho1.neg_one_pow, ho2.neg_one_pow]

/-! ### 2. Parseval Energy, Variance, and Sparse Approximation Obstructions -/

private theorem root_orthogonality {z : ℂ} {d : ℕ} (hz : IsPrimitiveRoot z d)
    (hd : 0 < d) (a b : ℕ) (ha : a < d) (hb : b < d) :
    (∑ k ∈ range d, (z ^ k) ^ a * starRingEnd ℂ ((z ^ k) ^ b)) =
      if a = b then (d : ℂ) else 0 := by
  have hnorm : ‖z‖ = 1 := hz.norm'_eq_one hd.ne'
  have hz0 : z ≠ 0 := hz.ne_zero hd.ne'
  have hconj_z : starRingEnd ℂ z = z⁻¹ := by
    have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    apply mul_right_cancel₀ hz0
    rw [inv_mul_cancel₀ hz0, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hns
  have hterm (k : ℕ) :
      (z ^ k) ^ a * starRingEnd ℂ ((z ^ k) ^ b) = (z ^ (d + a - b)) ^ k := by
    rw [map_pow, map_pow, hconj_z]
    have hzb : (z⁻¹ ^ k) ^ b = (z ^ (d - b)) ^ k := by
      have hzdb : z⁻¹ ^ b = z ^ (d - b) := by
        apply mul_right_cancel₀ (pow_ne_zero b hz0)
        rw [← mul_pow, inv_mul_cancel₀ hz0, one_pow, ← pow_add,
          Nat.sub_add_cancel hb.le, hz.pow_eq_one]
      rw [← pow_mul, Nat.mul_comm k b, pow_mul, hzdb, ← pow_mul, Nat.mul_comm, pow_mul]
    rw [hzb, ← pow_mul, Nat.mul_comm k a, pow_mul, ← mul_pow, ← pow_add,
      show a + (d - b) = d + a - b by omega]
  simp_rw [hterm]
  have hdvd_iff : d ∣ d + a - b ↔ a = b := by
    constructor
    · rintro ⟨t, ht⟩
      have h1 : d + a - b < 2 * d := by omega
      have h2 : 0 < d + a - b := by omega
      have ht_lt : t < 2 := by
        by_contra! H
        have := Nat.mul_le_mul_left d H
        omega
      interval_cases t <;> omega
    · rintro rfl
      rw [Nat.add_sub_cancel]
  by_cases h : a = b
  · subst h
    simp [hz.pow_eq_one]
  · have hndvd : ¬ d ∣ d + a - b := fun hdvd => h (hdvd_iff.mp hdvd)
    have hne : z ^ (d + a - b) ≠ 1 := fun hp => hndvd ((hz.pow_eq_one_iff_dvd _).mp hp)
    have hpow : (z ^ (d + a - b)) ^ d = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hg := geom_sum_mul (z ^ (d + a - b)) d
    rw [hpow, sub_self] at hg
    simp [h, (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)]

/-- Discrete Parseval identity on the `d`-point root-of-unity grid. -/
theorem discrete_parseval {z : ℂ} {d : ℕ} (hz : IsPrimitiveRoot z d) (hd : 0 < d) (c : ℕ → ℂ) :
    (∑ k ∈ range d, ‖∑ j ∈ range d, c j * (z ^ k) ^ j‖ ^ 2) / d =
      ∑ j ∈ range d, ‖c j‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hC : (∑ k ∈ range d, ((‖∑ j ∈ range d, c j * (z ^ k) ^ j‖ ^ 2 : ℝ) : ℂ)) =
      (d : ℂ) * ∑ j ∈ range d, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    have hnormSq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
    simp_rw [hnormSq, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (a : ℕ) (ha : a ∈ range d) :
        (∑ k ∈ range d, ∑ b ∈ range d,
          c a * (z ^ k) ^ a * (starRingEnd ℂ (c b) * starRingEnd ℂ ((z ^ k) ^ b))) =
          (d : ℂ) * (c a * starRingEnd ℂ (c a)) := by
      rw [Finset.sum_comm]
      have hterm (b : ℕ) (hb : b ∈ range d) :
          (∑ k ∈ range d,
            c a * (z ^ k) ^ a * (starRingEnd ℂ (c b) * starRingEnd ℂ ((z ^ k) ^ b))) =
            if a = b then (d : ℂ) * (c a * starRingEnd ℂ (c a)) else 0 := by
        have hpull :
            (∑ k ∈ range d,
              c a * (z ^ k) ^ a * (starRingEnd ℂ (c b) * starRingEnd ℂ ((z ^ k) ^ b))) =
              c a * starRingEnd ℂ (c b) *
                ∑ k ∈ range d, (z ^ k) ^ a * starRingEnd ℂ ((z ^ k) ^ b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rw [hpull, root_orthogonality hz hd a b (mem_range.mp ha) (mem_range.mp hb)]
        split_ifs with hab
        · subst hab; ring
        · simp
      rw [Finset.sum_congr rfl hterm]
      simp [ha]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hR : (∑ k ∈ range d, ‖∑ j ∈ range d, c j * (z ^ k) ^ j‖ ^ 2) =
      (d : ℝ) * ∑ j ∈ range d, ‖c j‖ ^ 2 := by
    have hre := congrArg Complex.re hC
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero] using hre
  rw [hR, mul_div_cancel_left₀ _ hd_pos.ne']

private theorem inv_one_add_eq_sum {z : ℂ} {d : ℕ} (hz : IsPrimitiveRoot z d)
    (odd : Odd d) (k : ℕ) :
    (1 : ℂ) / (1 + z ^ k) = ∑ j ∈ range d, ((-1 : ℂ) ^ j / 2) * (z ^ k) ^ j := by
  have hp : (z ^ k) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hi := twice_inverse odd hp
  have hn : 1 + z ^ k ≠ 0 := by intro he; rw [he, mul_zero] at hi; norm_num at hi
  rw [div_eq_iff hn]
  have hsum : (∑ j ∈ range d, ((-1 : ℂ) ^ j / 2) * (z ^ k) ^ j) =
      (∑ j ∈ range d, (-(z ^ k)) ^ j) / 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [← neg_one_mul (z ^ k), mul_pow]
    ring
  rw [hsum, div_mul_eq_mul_div, hi]
  norm_num

/-- Exact mean squared norm of `1 / (1 + z^k)` on the odd `d`-point grid: `d / 4`. -/
theorem resolvent_mean_sq_norm {z : ℂ} {d : ℕ} (hz : IsPrimitiveRoot z d) (odd : Odd d) :
    (∑ k ∈ range d, ‖(1 : ℂ) / (1 + z ^ k)‖ ^ 2) / d = (d : ℝ) / 4 := by
  simp_rw [inv_one_add_eq_sum hz odd]
  rw [discrete_parseval hz odd.pos]
  have hterm (j : ℕ) : ‖(-1 : ℂ) ^ j / 2‖ ^ 2 = (1 / 4 : ℝ) := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
    norm_num
  simp_rw [hterm]
  simp
  ring

/-- Exact complex sample variance `(d - 1) / 4` of a single uniformly drawn
root evaluation `(z^k)^(d-s) / (1 + z^k)` around its mean `(-1)^s / 2`. -/
theorem resolvent_sample_variance {z : ℂ} {d s : ℕ} (hz : IsPrimitiveRoot z d)
    (odd : Odd d) (hs : s < d) :
    (∑ k ∈ range d, ‖(z ^ k) ^ (d - s) / (1 + z ^ k) - (-1 : ℂ) ^ s / 2‖ ^ 2) / d =
      ((d : ℝ) - 1) / 4 := by
  have hd : 0 < d := odd.pos
  have hnorm_z : ‖z‖ = 1 := hz.norm'_eq_one hd.ne'
  have hunit (k : ℕ) : ‖(z ^ k) ^ (d - s)‖ = 1 := by
    simp [norm_pow, hnorm_z]
  have hshift_eq (k : ℕ) :
      (z ^ k) ^ (d - s) / (1 + z ^ k) - (-1 : ℂ) ^ s / 2 =
        (z ^ k) ^ (d - s) *
          (∑ j ∈ range d, ((if j = s then 0 else (-1 : ℂ) ^ j / 2) * (z ^ k) ^ j)) := by
    rw [div_eq_mul_one_div, inv_one_add_eq_sum hz odd k]
    have hds : (z ^ k) ^ (d - s) * (z ^ k) ^ s = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hs.le, ← pow_mul, Nat.mul_comm, pow_mul,
        hz.pow_eq_one, one_pow]
    have hsplit :
        (∑ j ∈ range d, ((-1 : ℂ) ^ j / 2) * (z ^ k) ^ j) =
          ((-1 : ℂ) ^ s / 2) * (z ^ k) ^ s +
            ∑ j ∈ range d, (if j = s then 0 else (-1 : ℂ) ^ j / 2) * (z ^ k) ^ j := by
      conv_lhs =>
        rw [← Finset.add_sum_erase _ _ (mem_range.mpr hs)]
      have herase :
          (∑ j ∈ range d, (if j = s then (0 : ℂ) else (-1 : ℂ) ^ j / 2) * (z ^ k) ^ j) =
            ∑ j ∈ (range d).erase s, ((-1 : ℂ) ^ j / 2) * (z ^ k) ^ j := by
        rw [← Finset.add_sum_erase _ _ (mem_range.mpr hs)]
        simp only [ite_true, zero_mul, zero_add]
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ s := (mem_erase.mp hj).1
        simp [hne]
      rw [herase]
    rw [hsplit, mul_add]
    have hterm_s : (z ^ k) ^ (d - s) * (((-1 : ℂ) ^ s / 2) * (z ^ k) ^ s) = (-1 : ℂ) ^ s / 2 := by
      calc
        _ = ((-1 : ℂ) ^ s / 2) * ((z ^ k) ^ (d - s) * (z ^ k) ^ s) := by ring
        _ = _ := by rw [hds, mul_one]
    rw [hterm_s]
    ring
  have hnorm_eq (k : ℕ) :
      ‖(z ^ k) ^ (d - s) / (1 + z ^ k) - (-1 : ℂ) ^ s / 2‖ ^ 2 =
        ‖∑ j ∈ range d, (if j = s then 0 else (-1 : ℂ) ^ j / 2) * (z ^ k) ^ j‖ ^ 2 := by
    rw [hshift_eq k, norm_mul, hunit k, one_mul]
  simp_rw [hnorm_eq]
  rw [discrete_parseval hz hd]
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr hs)]
  simp only [ite_true, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  have hterm (j : ℕ) (hj : j ∈ (range d).erase s) :
      ‖if j = s then (0 : ℂ) else (-1 : ℂ) ^ j / 2‖ ^ 2 = (1 / 4 : ℝ) := by
    have hne : j ≠ s := (mem_erase.mp hj).1
    rw [ite_eq_right hne, norm_div, norm_pow, norm_neg, norm_one, one_pow]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (mem_range.mpr hs),
    Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  ring

/-- Sparse approximation obstruction (`odd_cycle_resolvent.py`): every Laurent
polynomial with support `S ⊆ range d` has mean squared error at least
`(d - S.card) / 4` against `1 / (1 + z^k)` on the `d`-point grid. -/
theorem sparse_laurent_mse_lower_bound {z : ℂ} {d : ℕ} (hz : IsPrimitiveRoot z d)
    (odd : Odd d) (S : Finset ℕ) (hS : S ⊆ range d) (a : ℕ → ℂ) :
    ((d - S.card : ℕ) : ℝ) / 4 ≤
      (∑ k ∈ range d, ‖(1 : ℂ) / (1 + z ^ k) - ∑ j ∈ S, a j * (z ^ k) ^ j‖ ^ 2) / d := by
  let c (j : ℕ) : ℂ := (-1 : ℂ) ^ j / 2 - if j ∈ S then a j else 0
  have hdiff (k : ℕ) :
      (1 : ℂ) / (1 + z ^ k) - ∑ j ∈ S, a j * (z ^ k) ^ j =
        ∑ j ∈ range d, c j * (z ^ k) ^ j := by
    rw [inv_one_add_eq_sum hz odd k]
    have hSa : (∑ j ∈ S, a j * (z ^ k) ^ j) =
        ∑ j ∈ range d, (if j ∈ S then a j else 0) * (z ^ k) ^ j := by
      rw [← Finset.sum_subset hS]
      · apply Finset.sum_congr rfl
        intro j hj; simp [hj]
      · intro j _ hj; simp [hj]
    rw [hSa, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [c, sub_mul]
  simp_rw [hdiff]
  rw [discrete_parseval hz odd.pos]
  have hsub : (∑ j ∈ range d \ S, (1 / 4 : ℝ)) ≤ ∑ j ∈ range d, ‖c j‖ ^ 2 := by
    calc
      (∑ j ∈ range d \ S, (1 / 4 : ℝ)) = ∑ j ∈ range d \ S, ‖c j‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hnot : j ∉ S := (mem_sdiff.mp hj).2
        simp only [c, ite_eq_right hnot, sub_zero, norm_div, norm_pow, norm_neg, norm_one, one_pow]
        norm_num
      _ ≤ ∑ j ∈ range d, ‖c j‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
  have hcard : (range d \ S).card = d - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS, Finset.card_range]
  simpa [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv] using hsub

/-- General Parseval filter obstruction (`odd_cycle_resolvent.py`): if every
shifted Fourier coefficient of a filter on the `d`-point grid has magnitude at
least `L ≥ 0`, then its mean squared magnitude is at least `d * L^2`. -/
theorem filter_mean_sq_lower_bound {z : ℂ} {d : ℕ} (hz : IsPrimitiveRoot z d) (hd : 0 < d)
    (c : ℕ → ℂ) {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ j ∈ range d, L ≤ ‖c j‖) :
    (d : ℝ) * L ^ 2 ≤
      (∑ k ∈ range d, ‖∑ j ∈ range d, c j * (z ^ k) ^ j‖ ^ 2) / d := by
  rw [discrete_parseval hz hd]
  calc
    (d : ℝ) * L ^ 2 = ∑ _j ∈ range d, L ^ 2 := by simp
    _ ≤ ∑ j ∈ range d, ‖c j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_left₀ hL (hbound j hj) 2

/-! ### 3. Primitive-Root Trace Möbius Inversion (`weak_resolvent.py`) -/

/-- The unnormalized trace restricted to primitive `h`-th roots of unity. -/
noncomputable def primTraceSum (z : ℂ) (h e : ℕ) : ℂ :=
  ∑ k ∈ (range h).filter (fun k => k.Coprime h), (z ^ k) ^ (h - e % h) / (1 + z ^ k)

/-- Full unnormalized trace of `(z^k)^(-e) / (1 + z^k)` over all `d`-th roots,
for arbitrary nonnegative `e`. -/
theorem resolvent_trace_mod {z : ℂ} {d : ℕ} (hz : IsPrimitiveRoot z d)
    (odd : Odd d) (e : ℕ) :
    (∑ k ∈ range d, (z ^ k) ^ (d - e % d) / (1 + z ^ k)) =
      (d : ℂ) * (-1 : ℂ) ^ (e % d) / 2 :=
  resolvent_trace hz odd (Nat.mod_lt e odd.pos)

/-- Partitioning `range d` by `h = d / gcd(k, d)` expresses the full trace as a
divisor sum of primitive traces; Möbius inversion recovers `2 * primTraceSum`. -/
theorem primitive_trace_moebius {z : ℂ} {d : ℕ} (hz : IsPrimitiveRoot z d)
    (odd : Odd d) (e : ℕ) :
    2 * primTraceSum z d e =
      ∑ h ∈ d.divisors, (μ (d / h) : ℂ) * ((h : ℂ) * (-1 : ℂ) ^ (e % h)) := by
  have hd_pos : 0 < d := odd.pos
  let f : ℕ → ℂ := fun h => if h ∣ d then 2 * primTraceSum (z ^ (d / h)) h e else 0
  let g : ℕ → ℂ := fun n => if n ∣ d then (n : ℂ) * (-1 : ℂ) ^ (e % n) else 0
  have hsum_eq : ∀ n ∈ d.divisors, (∑ h ∈ n.divisors, f h) = g n := by
    intro n hn
    have hndvd : n ∣ d := Nat.dvd_of_mem_divisors hn
    have hn_pos : 0 < n := Nat.pos_of_mem_divisors hn
    have hn_odd : Odd n := odd.of_dvd_nat hndvd
    have hzn : IsPrimitiveRoot (z ^ (d / n)) n := by
      have hdn_pos : 0 < d / n := Nat.div_pos (Nat.le_of_dvd hd_pos hndvd) hn_pos
      have hmul : (d / n) * n = d := Nat.div_mul_cancel hndvd
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨by rw [← pow_mul, hmul, hz.pow_eq_one], ?_⟩
      intro l hl
      rw [← pow_mul] at hl
      have hd_dvd : d ∣ (d / n) * l := (hz.pow_eq_one_iff_dvd _).mp hl
      have hd_dvd' : (d / n) * n ∣ (d / n) * l := hmul.symm ▸ hd_dvd
      exact (Nat.mul_dvd_mul_iff_left hdn_pos).mp hd_dvd'
    have hpart :
        (∑ h ∈ n.divisors, primTraceSum (z ^ (d / h)) h e) =
          ∑ k ∈ range n, ((z ^ (d / n)) ^ k) ^ (n - e % n) / (1 + (z ^ (d / n)) ^ k) := by
      have hmaps : ∀ k ∈ range n, n / k.gcd n ∈ n.divisors := by
        intro k _
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n), hn_pos.ne'⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro h hh
      have hhdvd : h ∣ n := Nat.dvd_of_mem_divisors hh
      have hh_pos : 0 < h := Nat.pos_of_mem_divisors hh
      let q := n / h
      have hqh : q * h = n := Nat.div_mul_cancel hhdvd
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn_pos hhdvd) hh_pos
      unfold primTraceSum
      refine Finset.sum_bij (fun j _ => q * j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [mem_filter] at hj ⊢
        obtain ⟨hj_lt, hj_cop⟩ := hj
        rw [mem_range] at hj_lt ⊢
        refine ⟨by nlinarith, ?_⟩
        have hgcd : (q * j).gcd n = q := by
          rw [← hqh, Nat.gcd_mul_left, hj_cop, mul_one]
        rw [hgcd, Nat.div_eq_of_eq_mul_right hq_pos hqh.symm]
      · intro j₁ _ j₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hq_pos heq
      · intro k hk
        rw [mem_filter] at hk
        obtain ⟨hk_lt, hk_fib⟩ := hk
        rw [mem_range] at hk_lt
        have hgcd_eq : k.gcd n = q := by
          have h1 : k.gcd n ∣ n := Nat.gcd_dvd_right k n
          have h2 : n / (k.gcd n) = h := hk_fib
          have h3 : (k.gcd n) * h = n := by rw [← h2, Nat.mul_div_cancel' h1]
          exact Nat.eq_of_mul_eq_mul_right hh_pos (h3.trans hqh.symm)
        have hqdvd : q ∣ k := hgcd_eq ▸ Nat.gcd_dvd_left k n
        refine ⟨k / q, ?_, Nat.mul_div_cancel' hqdvd⟩
        rw [mem_filter, mem_range]
        refine ⟨?_, ?_⟩
        · exact (Nat.div_lt_iff_lt_mul hq_pos).2 (by rw [mul_comm, hqh]; exact hk_lt)
        · have hmul_gcd : q * (k / q).gcd h = q := by
            rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hqdvd, hqh, hgcd_eq]
          exact Nat.eq_of_mul_eq_mul_left hq_pos (by simpa using hmul_gcd)
      · intro j _
        have hroot_eq : (z ^ (d / h)) ^ j = (z ^ (d / n)) ^ (q * j) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          have hdh : d / h = (d / n) * q := by
            apply Nat.eq_of_mul_eq_mul_right hh_pos
            rw [Nat.div_mul_cancel (hhdvd.trans hndvd), mul_assoc, hqh,
              Nat.div_mul_cancel hndvd]
          rw [hdh, mul_assoc]
        rw [hroot_eq]
        congr 1
        set w := (z ^ (d / n)) ^ (q * j)
        have hwh : w ^ h = 1 := by
          rw [← hroot_eq, ← pow_mul, Nat.mul_comm j h, ← pow_mul, ← mul_assoc,
            Nat.div_mul_cancel (hhdvd.trans hndvd), pow_mul, hz.pow_eq_one, one_pow]
        have hwn : w ^ n = 1 := by
          rw [← hqh, mul_comm q h, pow_mul, hwh, one_pow]
        have hmod1 : w ^ (h - e % h) * w ^ e = 1 := by
          rw [← pow_add]
          have hdvd_sum : h ∣ h - e % h + e := by
            have h1 : e = h * (e / h) + e % h := (Nat.div_add_mod e h).symm
            have hlt : e % h < h := Nat.mod_lt e hh_pos
            refine ⟨1 + e / h, ?_⟩
            rw [Nat.mul_add, Nat.mul_one]
            omega
          obtain ⟨t, ht⟩ := hdvd_sum
          rw [ht, pow_mul, hwh, one_pow]
        have hmod2 : w ^ (n - e % n) * w ^ e = 1 := by
          rw [← pow_add]
          have hdvd_sum : n ∣ n - e % n + e := by
            have h1 : e = n * (e / n) + e % n := (Nat.div_add_mod e n).symm
            have hlt : e % n < n := Nat.mod_lt e hn_pos
            refine ⟨1 + e / n, ?_⟩
            rw [Nat.mul_add, Nat.mul_one]
            omega
          obtain ⟨t, ht⟩ := hdvd_sum
          rw [ht, pow_mul, hwn, one_pow]
        have hw_ne : w ^ e ≠ 0 := by
          intro hz0
          have h1 : (w ^ e) ^ h = 0 := by rw [hz0, zero_pow hh_pos.ne']
          rw [← pow_mul, Nat.mul_comm e h, pow_mul, hwh, one_pow] at h1
          norm_num at h1
        exact mul_right_cancel₀ hw_ne (hmod1.trans hmod2.symm)
    have hfin : (∑ h ∈ n.divisors, f h) = 2 * ∑ h ∈ n.divisors, primTraceSum (z ^ (d / h)) h e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      simp [f, (Nat.dvd_of_mem_divisors hh).trans hndvd]
    rw [hfin, hpart, resolvent_trace_mod hzn hn_odd e]
    simp [g, hndvd]
    ring
  have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (s := { n | n ∣ d }) (fun _ _ h1 h2 => h1.trans h2)).mp
    (fun n hn_pos hn_dvd => hsum_eq n (Nat.mem_divisors.mpr ⟨hn_dvd, hd_pos.ne'⟩))
    d hd_pos dvd_rfl
  have hfd : f d = 2 * primTraceSum z d e := by
    simp [f, Nat.div_self hd_pos]
  rw [hfd] at hmob
  rw [← hmob, Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℂ) * g b)]
  apply Finset.sum_congr rfl
  intro h hh
  have hhdvd : h ∣ d := Nat.dvd_of_mem_divisors hh
  simp [g, hhdvd]

/-! ### 4. Euler Moments & Cauchy Determinant Collision Barrier (`finite_resolvent.py`) -/

/-- In any commutative ring where `g^d = 1` with `d` odd, the alternating orbit
sum satisfies `(∑_{j<d} (-1)^j g^{jk}) * (1 + g^k) = 2`. -/
theorem euler_moment_mul_one_add {R : Type*} [CommRing R] {g : R} {d : ℕ}
    (odd : Odd d) (hg : g ^ d = 1) (k : ℕ) :
    (∑ j ∈ range d, (-1 : R) ^ j * (g ^ k) ^ j) * (1 + g ^ k) = 2 := by
  have hgk : (g ^ k) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hg, one_pow]
  have hsum : (∑ j ∈ range d, (-1 : R) ^ j * (g ^ k) ^ j) =
      ∑ j ∈ range d, (-(g ^ k)) ^ j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← neg_one_mul (g ^ k), mul_pow]
  rw [hsum]
  have h := geom_sum_mul (-(g ^ k)) d
  rw [odd.neg_pow, hgk] at h
  linear_combination -h

private theorem sum_two_terms {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    {a b : ι} (hab : a ≠ b) (f : ι → R) (hzero : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : ι, f k = f a + f b := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  congr 1
  rw [Finset.sum_eq_single b]
  · intro k hk hkb
    exact hzero k (Finset.mem_erase.mp hk).1 hkb
  · intro hb
    exact absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) hb

/-- Exact Cauchy determinant recursion: reducing row `0` and column `0` pulls
out `(a 0 + b 0)⁻¹` and the products of differences `(a 0 - a i)` and `(b 0 - b j)`. -/
theorem cauchy_det_succ {F : Type*} [Field F] {m : ℕ} (a b : Fin (m + 1) → F)
    (hden : ∀ i j, a i + b j ≠ 0) :
    (Matrix.of (fun i j : Fin (m + 1) => (a i + b j)⁻¹)).det =
      (a 0 + b 0)⁻¹ *
        (∏ i : Fin m, (a 0 - a i.succ) / (a i.succ + b 0)) *
        (∏ j : Fin m, (b 0 - b j.succ) / (a 0 + b j.succ)) *
        (Matrix.of (fun i j : Fin m => (a i.succ + b j.succ)⁻¹)).det := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    Matrix.of (fun i j => (a i + b j)⁻¹)
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    Matrix.of (fun i j => if i = j then 1 else if j = 0 then -1 else 0)
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hj0 : j ≠ 0 := by
      intro h0
      subst h0
      exact not_lt_of_ge (Fin.zero_le i) hlt
    simp [L, hne, hj0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    simp [L]
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    Matrix.of (fun i j =>
      if i = j then 1 else if i = 0 then -((a 0 + b 0) / (a 0 + b j)) else 0)
  have hU_tri : U.IsUpperTriangular := by
    intro i j hij
    have hlt : j < i := hij
    have hne : i ≠ j := (ne_of_lt hlt).symm
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      exact not_lt_of_ge (Fin.zero_le j) hlt
    simp [U, hne, hi0]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [U]
  have hdet_eq : M.det = (L * M * U).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hL_det, hU_det, one_mul, mul_one]
  have hLM (i j : Fin (m + 1)) :
      (L * M) i j = if i = 0 then (a 0 + b j)⁻¹ else (a i + b j)⁻¹ - (a 0 + b j)⁻¹ := by
    rw [Matrix.mul_apply]
    by_cases hi : i = 0
    · subst hi
      rw [Finset.sum_eq_single 0]
      · simp [L, M]
      · intro k _ hk; simp [L, hk, hk.symm]
      · simp
    · rw [sum_two_terms hi]
      · simp [L, M, hi]; ring
      · intro k hki hk0; simp [L, hki.symm, hk0]
  have hLMU0 (j : Fin (m + 1)) :
      (L * M * U) 0 j = if j = 0 then (a 0 + b 0)⁻¹ else 0 := by
    rw [Matrix.mul_apply]
    by_cases hj : j = 0
    · subst hj
      rw [Finset.sum_eq_single 0]
      · simp [hLM, U]
      · intro k _ hk; simp [U, hk]
      · simp
    · rw [sum_two_terms (Ne.symm hj)]
      · simp only [hLM, ite_true, U, ite_eq_right (Ne.symm hj), ite_eq_right hj,
          Matrix.of_apply]
        have h00 := hden 0 0
        have h0j := hden 0 j
        field_simp
        ring
      · intro k hk0 hkj; simp [U, hk0, hkj]
  have hLMU_sub (i j : Fin m) :
      (L * M * U) i.succ j.succ =
        ((a 0 - a i.succ) / (a i.succ + b 0)) *
          ((b 0 - b j.succ) / (a 0 + b j.succ)) *
          (a i.succ + b j.succ)⁻¹ := by
    rw [Matrix.mul_apply, sum_two_terms (Fin.succ_ne_zero j).symm]
    · simp only [hLM, Fin.succ_ne_zero, ite_false, U, ite_eq_right (Fin.succ_ne_zero j).symm,
        ite_true, Matrix.of_apply, mul_one]
      have h1 := hden 0 0
      have h2 := hden 0 j.succ
      have h3 := hden i.succ 0
      have h4 := hden i.succ j.succ
      field_simp
      ring
    · intro k hk0 hkj; simp [U, hk0, hkj]
  rw [hdet_eq, Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single 0]
  · simp only [hLMU0, ite_true, Fin.val_zero, pow_zero, one_mul]
    let r : Fin m → F := fun i => (a 0 - a i.succ) / (a i.succ + b 0)
    let c : Fin m → F := fun j => (b 0 - b j.succ) / (a 0 + b j.succ)
    let C : Matrix (Fin m) (Fin m) F := Matrix.of (fun i j => (a i.succ + b j.succ)⁻¹)
    have hsub : (L * M * U).submatrix Fin.succ Fin.succ =
        Matrix.diagonal r * C * Matrix.diagonal c := by
      ext i j
      simp [Matrix.submatrix, Matrix.mul_apply, Matrix.diagonal_apply, hLMU_sub, r, c, C]
      ring
    rw [Fin.succAbove_zero, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal]
    ring
  · intro j _ hj
    simp [hLMU0, hj]
  · simp

/-- Over a field, a Cauchy matrix `(1 / (a i + b j))` is singular if and only if
two row parameters or two column parameters coincide. -/
theorem cauchy_det_eq_zero_iff {F : Type*} [Field F] {m : ℕ} (a b : Fin m → F)
    (hden : ∀ i j, a i + b j ≠ 0) :
    (Matrix.of (fun i j : Fin m => (a i + b j)⁻¹)).det = 0 ↔
      ¬ Function.Injective a ∨ ¬ Function.Injective b := by
  induction m with
  | zero =>
    have hdet : (Matrix.of (fun i j : Fin 0 => (a i + b j)⁻¹)).det = 1 := by simp
    rw [hdet]
    simp [Function.Injective]
  | succ m ih =>
    rw [cauchy_det_succ a b hden]
    have h00 : (a 0 + b 0)⁻¹ ≠ 0 := inv_ne_zero (hden 0 0)
    simp only [mul_eq_zero, h00, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      div_eq_zero_iff, sub_eq_zero]
    have hden_sub : ∀ i j : Fin m, a i.succ + b j.succ ≠ 0 :=
      fun i j => hden i.succ j.succ
    rw [ih (fun i => a i.succ) (fun j => b j.succ) hden_sub]
    have hden_a : ∀ i : Fin m, a i.succ + b 0 ≠ 0 := fun i => hden i.succ 0
    have hden_b : ∀ j : Fin m, a 0 + b j.succ ≠ 0 := fun j => hden 0 j.succ
    simp only [hden_a, hden_b, or_false]
    constructor
    · rintro ((⟨i, hi⟩ | ⟨j, hj⟩) | (hna | hnb))
      · left; intro hinj; exact Fin.succ_ne_zero i (hinj hi.symm)
      · right; intro hinj; exact Fin.succ_ne_zero j (hinj hj.symm)
      · left; intro hinj; exact hna (fun x y hxy => Fin.succ_injective _ (hinj hxy))
      · right; intro hinj; exact hnb (fun x y hxy => Fin.succ_injective _ (hinj hxy))
    · rintro (hna | hnb)
      · by_cases h0 : ∃ i : Fin m, a 0 = a i.succ
        · exact Or.inl (Or.inl h0)
        · right; left
          intro hinj
          apply hna
          intro x y
          refine Fin.cases ?_ (fun x' => ?_) x <;> refine Fin.cases ?_ (fun y' => ?_) y
          · intro _; rfl
          · intro hxy; exact False.elim (h0 ⟨y', hxy⟩)
          · intro hxy; exact False.elim (h0 ⟨x', hxy.symm⟩)
          · intro hxy; exact congrArg Fin.succ (hinj hxy)
      · by_cases h0 : ∃ j : Fin m, b 0 = b j.succ
        · exact Or.inl (Or.inr h0)
        · right; right
          intro hinj
          apply hnb
          intro x y
          refine Fin.cases ?_ (fun x' => ?_) x <;> refine Fin.cases ?_ (fun y' => ?_) y
          · intro _; rfl
          · intro hxy; exact False.elim (h0 ⟨y', hxy⟩)
          · intro hxy; exact False.elim (h0 ⟨x', hxy.symm⟩)
          · intro hxy; exact congrArg Fin.succ (hinj hxy)

/-- Euler-moment Cauchy matrix obstruction (`finite_resolvent.py`): over any
field `F`, the Euler-moment minor `((1 + u i * v j)⁻¹)` vanishes iff two row
values `u i` or two column values `v j` already collide. -/
theorem euler_moment_matrix_det_zero_iff {F : Type*} [Field F] {m : ℕ}
    (u v : Fin m → F) (hu : ∀ i, u i ≠ 0) (hden : ∀ i j, 1 + u i * v j ≠ 0) :
    (Matrix.of (fun i j : Fin m => (1 + u i * v j)⁻¹)).det = 0 ↔
      ¬ Function.Injective u ∨ ¬ Function.Injective v := by
  let a : Fin m → F := fun i => (u i)⁻¹
  have hden' : ∀ i j, a i + v j ≠ 0 := by
    intro i j h
    apply hden i j
    have hui := hu i
    calc
      1 + u i * v j = u i * ((u i)⁻¹ + v j) := by field_simp
      _ = 0 := by rw [show (u i)⁻¹ + v j = a i + v j from rfl, h, mul_zero]
  have hfactor :
      Matrix.of (fun i j : Fin m => (1 + u i * v j)⁻¹) =
        Matrix.diagonal a * Matrix.of (fun i j : Fin m => (a i + v j)⁻¹) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, a]
    have hui := hu i
    have h1 := hden i j
    have h2 := hden' i j
    dsimp only [a] at h2
    field_simp
  rw [hfactor, Matrix.det_mul, Matrix.det_diagonal, mul_eq_zero]
  have hprod_ne : (∏ i : Fin m, a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (hu i))
  simp only [hprod_ne, false_or]
  rw [cauchy_det_eq_zero_iff a v hden']
  have ha_inj : Function.Injective a ↔ Function.Injective u := by
    constructor
    · intro h x y hxy; exact h (by simp [a, hxy])
    · intro h x y hxy; exact h (inv_injective hxy)
  rw [ha_inj]

#print axioms odd_mod_sign_agrees_iff
#print axioms trace_approx_threshold
#print axioms discrete_parseval
#print axioms resolvent_mean_sq_norm
#print axioms resolvent_sample_variance
#print axioms sparse_laurent_mse_lower_bound
#print axioms filter_mean_sq_lower_bound
#print axioms primitive_trace_moebius
#print axioms euler_moment_mul_one_add
#print axioms cauchy_det_succ
#print axioms cauchy_det_eq_zero_iff
#print axioms euler_moment_matrix_det_zero_iff

end ShorResearch.OddCycle
