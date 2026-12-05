import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic
import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# Analytic trace barriers

Divisor pairing and two trace identities give finite recovery formulas. The eta product
and Gaussian Poisson summation bound the dependence on the real part of a lattice
parameter. The finite estimates below concern reduced forms, uniform class samples,
and the exponent multiplicities of ordinary Kloosterman sums.
-/

namespace ShorResearch.AnalyticTraceBarriers

open Finset

private theorem semiprime_divisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).divisors = {1, p, q, p * q} := by
  ext d
  rw [Nat.mem_divisors, and_iff_left (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)]
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hd
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- The maximum-divisor sum and the strict Kronecker–Hurwitz divisor expression
both evaluate to twice the level plus twice its larger prime factor. -/
theorem kh_semiprime_max_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    (∑ d ∈ (p * q).divisors, max d (p * q / d)) = 2 * (p * q) + 2 * q ∧
    2 * (∑ d ∈ (p * q).divisors, d) -
      (∑ d ∈ (p * q).divisors, min d (p * q / d)) = 2 * (p * q) + 2 * q := by
  have hqN : q < p * q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  have hpN := hlt.trans hqN
  have hN := hp.one_lt.trans hpN
  simp [semiprime_divisors hp hq, hp.one_lt.ne, hq.one_lt.ne, hN.ne, hlt.ne, hpN.ne,
    hqN.ne, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos,
    Nat.div_self (by omega : 0 < p * q), hlt.le, hN.le]
  omega

/-- Halving the Kronecker–Hurwitz sum and subtracting the level returns the larger prime. -/
theorem kh_recovers_larger_prime {p q KH : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hKH : KH = ∑ d ∈ (p * q).divisors, max d (p * q / d)) : KH / 2 - p * q = q := by
  rw [hKH, (kh_semiprime_max_sum hp hq hlt).1]
  omega

/-- The two local embedding factors of discriminant parameter `-d` in the elliptic term. -/
def ellipticFactor (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (d : ℤ) : ℤ :=
  (1 + legendreSym p (-d)) * (1 + legendreSym q (-d))

/-- The integral elliptic correction for the weight-two trace of `T₄` lies in `[0,244]`. -/
theorem t4_elliptic_term_bounds {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (_hp : 3 < p) (_hq : 3 < q) :
    let e := 9 * ellipticFactor p q 4 + 24 * ellipticFactor p q 15 +
      16 * ellipticFactor p q 3 + 12 * ellipticFactor p q 7
    0 ≤ e ∧ e ≤ 244 := by
  have localBound (ℓ : ℕ) [Fact ℓ.Prime] (d : ℤ) :
      0 ≤ 1 + legendreSym ℓ d ∧ 1 + legendreSym ℓ d ≤ 2 := by
    by_cases h : (d : ZMod ℓ) = 0
    · rw [(legendreSym.eq_zero_iff ℓ d).mpr h]
      decide
    · rcases legendreSym.eq_one_or_neg_one ℓ h with h | h <;> rw [h] <;> decide
  have bound (d : ℤ) : 0 ≤ ellipticFactor p q d ∧ ellipticFactor p q d ≤ 4 :=
    ⟨mul_nonneg (localBound p _).1 (localBound q _).1,
      mul_le_mul (localBound p _).2 (localBound q _).2 (localBound q _).1 (by decide)⟩
  dsimp only
  have := bound 4
  have := bound 15
  have := bound 3
  have := bound 7
  omega

/-- One of the 245 trace candidates is the prime sum and has the square discriminant. -/
theorem t4_sum_window {N p q : ℕ} {t e : ℤ} (hN : N = p * q) (he₀ : 0 ≤ e) (he₁ : e ≤ 244)
    (h : ((p : ℤ) + 1) * ((q : ℤ) + 1) = 12 * (t + 1) + e) :
    ∃ j ∈ Icc (0 : ℤ) 244, 12 * (t + 1) + j - N - 1 = (p : ℤ) + q ∧
      (12 * (t + 1) + j - N - 1) ^ 2 - 4 * N = ((q : ℤ) - p) ^ 2 := by
  subst N
  refine ⟨e, mem_Icc.mpr ⟨he₀, he₁⟩, ?_⟩
  rw [← h, Nat.cast_mul]
  constructor <;> ring

/-- Inverting the fixed-point and conductor-two identities recovers the class number
of discriminant `-4N` in each odd residue class. -/
theorem fricke_recovers_order_class_number {N : ℕ} (_hN : Odd N) {w h4 h1 : ℤ}
    (htrace : 2 * (1 - w) = h4 + (if N % 4 = 3 then h1 else 0))
    (hcond : N % 4 = 3 → h4 = (if N % 8 = 7 then 1 else 3) * h1) :
    (N % 4 = 1 → h4 = 2 * (1 - w)) ∧ (N % 8 = 7 → h4 = 1 - w) ∧
      (N % 8 = 3 → 2 * h4 = 3 * (1 - w)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [h] using htrace.symm
  · have h₃ : N % 4 = 3 := by omega
    have hc := hcond h₃
    simp only [h, ite_true, one_mul] at hc
    simp only [h₃, ite_true] at htrace
    omega
  · have h₃ : N % 4 = 3 := by omega
    have hc := hcond h₃
    simp [h] at hc
    simp only [h₃, ite_true] at htrace
    omega

/-! ## The eta product -/

private theorem log_factor_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) :
    |Real.log ‖1 - z‖| ≤ ‖z‖ / (1 - r) := by
  have hlow : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
  have hupp : ‖1 - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le (1 : ℂ) z
  have hpos : 0 < ‖1 - z‖ := by linarith
  have hd : 0 < 1 - r := by linarith
  have hs : 0 < 1 - ‖z‖ := by linarith
  apply abs_le.mpr
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv] at h
    have hdiv : (1 - ‖z‖)⁻¹ - 1 = ‖z‖ / (1 - ‖z‖) := by field_simp; ring
    rw [hdiv] at h
    have := div_le_div_of_nonneg_left (norm_nonneg z) hd (by linarith : 1 - r ≤ 1 - ‖z‖)
    linarith [Real.log_le_log hs hlow]
  · have h := Real.log_le_sub_one_of_pos hpos
    refine (show Real.log ‖1 - z‖ ≤ ‖z‖ by linarith).trans ((le_div_iff₀ hd).mpr ?_)
    nlinarith [mul_nonneg (norm_nonneg z) ((norm_nonneg z).trans hz)]

/-- The logarithmic error after removing the leading exponential of Dedekind eta. -/
theorem eta_log_error_le (τ : UpperHalfPlane) :
    let r := Real.exp (-2 * Real.pi * τ.im)
    |Real.log ‖ModularForm.eta τ‖ + Real.pi * τ.im / 12| ≤ r / (1 - r) ^ 2 := by
  let q := Function.Periodic.qParam 1 (τ : ℂ)
  let r := ‖q‖
  have hr : r < 1 := Function.Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hrval : Real.exp (-2 * Real.pi * τ.im) = r := by
    simp [r, q, Function.Periodic.norm_qParam]
  let f (n : ℕ) := 1 - q ^ (n + 1)
  have hf (n : ℕ) : f n ≠ 0 := ModularForm.one_sub_eta_q_ne_zero n τ.2
  have hP : ∏' n, f n ≠ 0 := ModularForm.eta_tprod_ne_zero τ.2
  have geom : HasSum (fun n : ℕ => r ^ n * (r / (1 - r))) (r / (1 - r) ^ 2) := by
    convert! (hasSum_geometric_of_lt_one hr₀ hr).mul_right (r / (1 - r)) using 1
    field_simp
  have bound (s : Finset ℕ) : |Real.log ‖∏ n ∈ s, f n‖| ≤ r / (1 - r) ^ 2 := by
    rw [norm_prod, Real.log_prod (fun n _ => norm_ne_zero_iff.mpr (hf n))]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => ?_).trans
      (geom.tsum_eq ▸ geom.summable.sum_le_tsum s (fun n _ =>
        mul_nonneg (pow_nonneg hr₀ n) (div_nonneg hr₀ (by linarith)))))
    have hnorm : ‖q ^ (n + 1)‖ = r ^ n * r := (norm_pow ..).trans (pow_succ ..)
    convert! log_factor_bound (z := q ^ (n + 1)) (r := r) (by
      rw [hnorm]; exact mul_le_of_le_one_left hr₀ (pow_le_one₀ hr₀ hr.le)) hr using 1
    rw [hnorm]; ring
  have limit := (ModularForm.multipliable_one_sub_pow hr).hasProd
  have hlog : |Real.log ‖∏' n, f n‖| ≤ r / (1 - r) ^ 2 :=
    le_of_tendsto ((Real.continuousAt_log (norm_ne_zero_iff.mpr hP)).tendsto.comp
      (show Filter.Tendsto (fun s : Finset ℕ => ‖∏ n ∈ s, f n‖) Filter.atTop
        (nhds ‖∏' n, f n‖) from Filter.Tendsto.norm limit)).abs (Filter.Eventually.of_forall bound)
  dsimp only
  rw [hrval, ModularForm.eta, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (Function.Periodic.qParam_ne_zero _)) (norm_ne_zero_iff.mpr hP),
    Function.Periodic.norm_qParam, Real.log_exp]
  convert! hlog using 2
  change -2 * Real.pi * τ.im / 24 + Real.log ‖∏' n, f n‖ + _ = _
  ring

/-- The relative eta error is bounded by exponentiating its logarithmic envelope. -/
theorem eta_rel_error_le (τ : UpperHalfPlane) :
    let r := Real.exp (-2 * Real.pi * τ.im)
    |Real.exp (Real.pi * τ.im / 12) * ‖ModularForm.eta τ‖ - 1| ≤
      Real.exp (r / (1 - r) ^ 2) - 1 := by
  let x := Real.log ‖ModularForm.eta τ‖ + Real.pi * τ.im / 12
  have hx := abs_le.mp (eta_log_error_le τ)
  rw [show Real.exp (Real.pi * τ.im / 12) * ‖ModularForm.eta τ‖ = Real.exp x by
    dsimp only [x]
    rw [Real.exp_add, Real.exp_log (norm_pos_iff.mpr (ModularForm.eta_ne_zero τ.2)), mul_comm]]
  apply abs_le.mpr
  constructor
  · have h := Real.add_one_le_exp x
    have h' := Real.add_one_le_exp (Real.exp (-2 * Real.pi * τ.im) /
      (1 - Real.exp (-2 * Real.pi * τ.im)) ^ 2)
    have hlo : -(Real.exp (-2 * Real.pi * τ.im) / (1 - Real.exp (-2 * Real.pi * τ.im)) ^ 2) ≤ x := hx.1
    linarith
  · exact sub_le_sub_right (Real.exp_le_exp.mpr hx.2) 1

/-! ## Gaussian rows -/

/-- The theta series of the central row. -/
noncomputable def theta1D (a y : ℝ) : ℝ :=
  ∑' m : ℤ, Real.exp (-Real.pi * y * a * (m : ℝ) ^ 2)

/-- Binary theta in completed-square coordinates, summed first along each row. -/
noncomputable def binaryTheta (a b N y : ℝ) : ℝ :=
  ∑' n : ℤ, ∑' m : ℤ, Real.exp (-Real.pi * y *
    (a * ((m : ℝ) + b / (2 * a) * n) ^ 2 + (N / a) * (n : ℝ) ^ 2))

private theorem gaussian_tail {d : ℝ} (hd : 0 < d) :
    Summable (fun n : ℕ => Real.exp (-d * (n + 1 : ℝ) ^ 2)) ∧
    ∑' n : ℕ, Real.exp (-d * (n + 1 : ℝ) ^ 2) ≤ Real.exp (-d) / (1 - Real.exp (-3 * d)) := by
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos (-3 * d)).le
    (Real.exp_lt_one_iff.mpr (by linarith : -3 * d < 0))).mul_left (Real.exp (-d))
  have hb (n : ℕ) : Real.exp (-d * (n + 1 : ℝ) ^ 2) ≤
      Real.exp (-d) * Real.exp (-3 * d) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have hn : (3 : ℝ) * n + 1 ≤ (n + 1 : ℝ) ^ 2 := by
      exact_mod_cast (show 3 * n + 1 ≤ (n + 1) ^ 2 by cases n <;> nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hn hd.le]
  have hs := Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hb hg.summable
  exact ⟨hs, (hs.tsum_le_tsum hb hg.summable).trans_eq (by rw [hg.tsum_eq, div_eq_mul_inv])⟩

private theorem gaussian_summable {d : ℝ} (hd : 0 < d) :
    Summable (fun n : ℤ => Real.exp (-d * (n : ℝ) ^ 2)) := by
  apply Summable.of_add_one_of_neg_add_one <;>
    simpa only [Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_neg, neg_sq] using
      (gaussian_tail hd).1

-- The imaginary linear term gives a unit-modulus phase on the Fourier side.
private theorem shifted_gaussian_le {u : ℝ} (hu : 0 < u) (s : ℝ) :
    (∑' n : ℤ, Real.exp (-Real.pi / u * ((n : ℝ) + s) ^ 2)) ≤
      ∑' n : ℤ, Real.exp (-Real.pi / u * (n : ℝ) ^ 2) := by
  let b : ℂ := -Complex.I * s
  have hshift : Complex.I * b = s := by simp [b, ← mul_assoc]
  let g (n : ℤ) := Complex.exp (-Real.pi * (u : ℂ) * n ^ 2 + 2 * Real.pi * b * n)
  let A : ℂ := 1 / (u : ℂ) ^ (1 / 2 : ℂ)
  let row (x : ℝ) := ∑' n : ℤ, Real.exp (-Real.pi / u * ((n : ℝ) + x) ^ 2)
  have hp (n : ℤ) : ‖g n‖ = Real.exp (-(Real.pi * u) * (n : ℝ) ^ 2) := by
    dsimp only [g]
    rw [Complex.norm_exp]
    congr 1
    simp [b, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_intCast, ← Complex.ofReal_pow]
  have hrow (x : ℝ) : (row x : ℂ) =
      ∑' n : ℤ, Complex.exp (-Real.pi / (u : ℂ) * ((n : ℂ) + x) ^ 2) := by
    simp [row, Complex.ofReal_tsum, Complex.ofReal_exp]
  have hsum : ∑' n, g n = A * (row s : ℂ) := by
    rw [hrow, ← hshift]
    exact Complex.tsum_exp_neg_quadratic (a := (u : ℂ)) hu b
  have hnorm : ‖A‖ = 1 / u ^ (1 / 2 : ℝ) := by
    have hc : A = ((1 / u ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      simp [A, Complex.ofReal_cpow hu.le]
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hs : Summable (fun n => ‖g n‖) := by
    simp only [hp]
    exact gaussian_summable (mul_pos Real.pi_pos hu)
  have bound := norm_tsum_le_tsum_norm hs
  rw [hsum, norm_mul, hnorm, Complex.norm_real, Real.norm_of_nonneg
    (show 0 ≤ row s from tsum_nonneg fun _ => (Real.exp_pos _).le)] at bound
  simp only [hp] at bound
  have hz := Real.tsum_exp_neg_mul_int_sq hu
  have hb : (1 / u ^ (1 / 2 : ℝ)) * row s ≤
      (1 / u ^ (1 / 2 : ℝ)) * (∑' n : ℤ, Real.exp (-Real.pi / u * (n : ℝ) ^ 2)) := by
    simpa only [← hz, neg_mul] using bound
  exact le_of_mul_le_mul_left hb (by positivity)

/-- After removing the central row, both half-lattices are dominated by a geometric
tail times the unshifted row, uniformly in the shear parameter. -/
theorem theta_nonzero_rows_le {a N y : ℝ} (ha : 0 < a) (hy : 0 < y) (hN : 0 < N) (b : ℝ) :
    let w := y * N / a
    0 ≤ binaryTheta a b N y - theta1D a y ∧ binaryTheta a b N y - theta1D a y ≤
      2 * theta1D a y * (Real.exp (-Real.pi * w) / (1 - Real.exp (-3 * Real.pi * w))) := by
  let w := y * N / a
  let d := Real.pi * w
  let row (n : ℤ) := ∑' m : ℤ, Real.exp (-Real.pi * y * a *
    ((m : ℝ) + b / (2 * a) * n) ^ 2)
  let f (n : ℤ) := row n * Real.exp (-d * (n : ℝ) ^ 2)
  have hd : 0 < d := mul_pos Real.pi_pos (div_pos (mul_pos hy hN) ha)
  have rows : binaryTheta a b N y = ∑' n, f n := by
    apply tsum_congr
    intro n
    dsimp only [f, row]
    rw [← tsum_mul_right]
    apply tsum_congr
    intro m
    rw [← Real.exp_add]
    congr 1
    dsimp only [d, w]
    ring
  have hrow (n : ℤ) : row n ≤ theta1D a y := by
    have he : -Real.pi / (y * a)⁻¹ = -Real.pi * y * a := by simp [div_eq_mul_inv, mul_assoc]
    simpa only [row, theta1D, he] using shifted_gaussian_le (inv_pos.mpr (mul_pos hy ha)) (b / (2 * a) * n)
  have hf (n : ℤ) : 0 ≤ f n :=
    mul_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
  let major (n : ℕ) := theta1D a y * Real.exp (-d * (n + 1 : ℝ) ^ 2)
  have hm : Summable major := (gaussian_tail hd).1.mul_left _
  have pos (n : ℕ) : f (n + 1) ≤ major n := by
    simpa only [f, major, Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_neg, neg_sq] using mul_le_mul_of_nonneg_right (hrow (n + 1))
      (Real.exp_pos (-d * (n + 1 : ℝ) ^ 2)).le
  have neg (n : ℕ) : f (-(n + 1)) ≤ major n := by
    simpa only [f, major, Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_neg, neg_sq] using mul_le_mul_of_nonneg_right (hrow (-(n + 1)))
      (Real.exp_pos (-d * (n + 1 : ℝ) ^ 2)).le
  have hp := Summable.of_nonneg_of_le (fun n : ℕ => hf (n + 1)) pos hm
  have hn := Summable.of_nonneg_of_le (fun n : ℕ => hf (-(n + 1))) neg hm
  have hmaj : ∑' n, major n ≤ theta1D a y * (Real.exp (-d) / (1 - Real.exp (-3 * d))) := by
    rw [show (∑' n, major n) = _ from tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (gaussian_tail hd).2 (tsum_nonneg fun _ => (Real.exp_pos _).le)
  have hz : f 0 = theta1D a y := by simp [f, row, theta1D]
  dsimp only
  rw [rows, tsum_of_add_one_of_neg_add_one hp hn, hz]
  have hpos := hp.tsum_le_tsum pos hm
  have hneg := hn.tsum_le_tsum neg hm
  change _ ∧ _ ≤ 2 * theta1D a y * (Real.exp (-Real.pi * w) / (1 - Real.exp (-3 * Real.pi * w)))
  rw [show -Real.pi * w = -d by dsimp [d]; ring, show -3 * Real.pi * w = -3 * d by dsimp [d]; ring]
  constructor
  · linarith [tsum_nonneg (L := .unconditional ℕ) (fun n : ℕ => hf (n + 1)), tsum_nonneg (L := .unconditional ℕ) (fun n : ℕ => hf (-(n + 1)))]
  · linarith

/-! ## Boundary forms -/

/-- Centering a lifted square root at the largest admissible prime power gives an even
middle coefficient and a primitive reduced form of discriminant `-4N`. -/
theorem split_prime_power_reduced {ℓ N k a : ℕ} (hℓ : ℓ.Prime) (hodd : 2 < ℓ) (hN : 0 < N)
    (hunram : ¬ ℓ ∣ N) (hk : 1 ≤ k) (ha : a = ℓ ^ k) (hlo : a ^ 2 ≤ N)
    (hhi : N < (ℓ * a) ^ 2) (r0 : ℤ) (hr0 : (a : ℤ) ∣ r0 ^ 2 + N) :
    ∃ b c : ℤ, Even b ∧ |b| ≤ a ∧ 4 * (a : ℤ) * c - b ^ 2 = 4 * N ∧ (a : ℤ) ≤ c ∧
      Int.gcd (a : ℤ) (Int.gcd b c) = 1 ∧ (a : ℝ) ≤ Real.sqrt N ∧
      Real.sqrt N < (ℓ : ℝ) * a := by
  let r := r0.bmod a
  have ha₀ : 0 < a := ha ▸ pow_pos hℓ.pos k
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha₀
  have hmod : r ≡ r0 [ZMOD (a : ℤ)] := Int.bmod_emod
  have hdvd := Int.modEq_zero_iff_dvd.mp (((hmod.pow 2).add
    (Int.ModEq.refl (N : ℤ))).trans (Int.modEq_zero_iff_dvd.mpr hr0))
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨2 * r, c, ⟨r, by ring⟩, ?_, by linarith only [hc], ?_, ?_, ?_, ?_⟩
  · have h₀ := Int.emod_nonneg r0 haZ.ne'
    have h₁ := Int.emod_lt_of_pos r0 haZ
    dsimp [r, Int.bmod_def]
    split <;> apply abs_le.mpr <;> omega
  · have h : (a : ℤ) ^ 2 ≤ N := by exact_mod_cast hlo
    exact le_of_mul_le_mul_left (a := (a : ℤ)) (by nlinarith [sq_nonneg r]) haZ
  · have hdℓ : (ℓ : ℤ) ∣ a := by
      exact_mod_cast (ha ▸ dvd_pow_self ℓ (by omega : k ≠ 0) : ℓ ∣ a)
    have hpZ : Prime (ℓ : ℤ) := Int.prime_iff_natAbs_prime.mpr hℓ
    have hn : ¬ (ℓ : ℤ) ∣ 2 := by
      exact_mod_cast (show ¬ ℓ ∣ 2 from fun h => (Nat.le_of_dvd (by decide) h).not_gt hodd)
    have hcop : ℓ.Coprime (Int.gcd (2 * r) c) := hℓ.coprime_iff_not_dvd.mpr fun h => by
      have hb := (Int.natCast_dvd_natCast.mpr h).trans (Int.gcd_dvd_left (2 * r) c)
      have hr := (hpZ.dvd_mul.mp hb).resolve_left hn
      have hsum : (ℓ : ℤ) ∣ r ^ 2 + N := hc ▸ dvd_mul_of_dvd_left hdℓ c
      exact hunram (Int.natCast_dvd_natCast.mp ((dvd_add_right (dvd_pow hr (by decide : 2 ≠ 0))).mp hsum))
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast, ha] using hcop.pow_left k
  · exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hlo)
  · exact (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast hhi)

/-! ## Uniform class samples -/

/-- The arithmetic mean over a finite uniform population. -/
noncomputable def finiteMean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

/-- The population variance with uniform mass on every index. -/
noncomputable def finiteVar {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, (f i - finiteMean f) ^ 2) / Fintype.card ι

private theorem variance_moment {ι : Type*} [Fintype ι] (h : 0 < Fintype.card ι) (f : ι → ℝ) :
    finiteVar f = (∑ i, f i ^ 2) / Fintype.card ι - (finiteMean f) ^ 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [finiteVar, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul, finiteMean]
  field_simp
  ring

private theorem pairwise_variance {ι : Type*} [Fintype ι] (h : 0 < Fintype.card ι) (f : ι → ℝ) :
    (∑ i, ∑ j, (f i - f j) ^ 2) = 2 * (Fintype.card ι : ℝ) ^ 2 * finiteVar f := by
  rw [variance_moment h]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, finiteMean]
  field_simp
  ring

/-- The singleton indicator has mean `1/h` and variance `(h-1)/h²`. -/
theorem principal_rep_one_variance {ι : Type*} [Fintype ι] (i₀ : ι)
    (h : 2 ≤ Fintype.card ι) :
    let g := fun i : ι => open scoped Classical in if i = i₀ then (1 : ℝ) else 0
    finiteMean g = 1 / Fintype.card ι ∧ finiteVar g =
      ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 2 := by
  classical
  dsimp only
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [variance_moment (by omega)]
  simp [finiteMean, apply_ite (fun x : ℝ => x ^ 2)]
  field_simp

/-- The ordered pairs involving the isolated value contribute at least the indicated
fraction of the squared gap to the population variance. -/
theorem variance_of_isolated_value_ge {ι : Type*} [Fintype ι] (h : 0 < Fintype.card ι)
    (f : ι → ℝ) (i₀ : ι) {Δ : ℝ} (hΔ : 0 ≤ Δ) (hgap : ∀ i ≠ i₀, Δ ≤ |f i₀ - f i|) :
    ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 2 * Δ ^ 2 ≤ finiteVar f := by
  classical
  by_cases h₂ : 2 ≤ Fintype.card ι
  · let g (i : ι) : ℝ := if i = i₀ then 1 else 0
    have point (i j : ι) : (g i - g j) ^ 2 * Δ ^ 2 ≤ (f i - f j) ^ 2 := by
      have sqgap (z : ι) (hz : z ≠ i₀) := pow_le_pow_left₀ hΔ (hgap z hz) 2
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · simp [hi, hj]
      · simpa [g, hi, hj] using sqgap j hj
      · have he : (f i - f i₀) ^ 2 = (f i₀ - f i) ^ 2 := by ring
        simpa [g, hi, hj, he] using sqgap i hi
      · simp [g, hi, hj, sq_nonneg]
    have both := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => point i j
    simp only [← sum_mul, pairwise_variance h] at both
    have hv : finiteVar g = _ := (principal_rep_one_variance i₀ h₂).2
    rw [hv, mul_assoc] at both
    exact le_of_mul_le_mul_left both (by positivity)
  · have hone : Fintype.card ι = 1 := by omega
    simp only [hone, Nat.cast_one, sub_self, zero_div, zero_mul]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- The strict half-gap mean-square criterion is equivalent to the exact cubic
threshold on the number of independent uniform samples. -/
theorem principal_rep_one_sample_barrier {ι : Type*} [Fintype ι] (i₀ : ι)
    (h : 2 ≤ Fintype.card ι) {M : ℕ} (hM : 0 < M) :
    let H : ℝ := Fintype.card ι
    finiteVar (fun i => open scoped Classical in if i = i₀ then (1 : ℝ) else 0) / M < (1 / (2 * H * (H + 1))) ^ 2 ↔
      4 * (H - 1) * (H + 1) ^ 2 < M := by
  dsimp only
  rw [(principal_rep_one_variance i₀ h).2]
  have hh : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_pow, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  ring_nf
  constructor <;> intro H <;> nlinarith [sq_pos_of_pos hh]

/-! ## Kloosterman multiplicities and their stabilizers -/

/-- The multiplicity of the exponent `t` in the ordinary Kloosterman sum at level `ℓ`. -/
def kloostermanMult (ℓ : ℕ) [NeZero ℓ] (t : ZMod ℓ) : ℕ :=
  (univ.filter fun x : (ZMod ℓ)ˣ => (x : ZMod ℓ) + (↑x⁻¹ : ZMod ℓ) = t).card

/-- Completing the square identifies the exponent fiber with the square roots of `t²-4`. -/
theorem prime_kloosterman_multiplicity {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ) (t : ZMod ℓ) :
    (kloostermanMult ℓ t : ℤ) = 1 + legendreSym ℓ ((t.val : ℤ) ^ 2 - 4) := by
  classical
  have h₂ : (2 : ZMod ℓ) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have hb : kloostermanMult ℓ t = {y : ZMod ℓ | y ^ 2 = t ^ 2 - 4}.toFinset.card := by
    unfold kloostermanMult
    apply card_bij (fun (x : (ZMod ℓ)ˣ) _ => 2 * (x : ZMod ℓ) - t)
    · intro x hx
      rw [Set.mem_toFinset, Set.mem_ofPred_eq]
      rw [← (mem_filter.mp hx).2]
      linear_combination -4 * x.mul_inv
    · intro x hx y hy h
      exact Units.ext (mul_left_cancel₀ h₂ (sub_left_inj.mp h))
    · intro y hy
      have he := Set.mem_toFinset.mp hy
      change y ^ 2 = t ^ 2 - 4 at he
      have hl : (t + y) / 2 * ((t - y) / 2) = 1 := by
        field_simp
        linear_combination -he
      let x := Units.mkOfMulEqOne _ _ hl
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · change (t + y) / 2 + (t - y) / 2 = t
        field_simp
        ring
      · change 2 * ((t + y) / 2) - t = y
        field_simp
        ring
  rw [hb, quadraticChar_card_sqrts (by rw [ZMod.ringChar_zmod_n]; omega)]
  simp [legendreSym, add_comm]

/-- The two ramified exponents `±2` are exactly the singleton fibers. -/
theorem prime_kloosterman_multiplicity_one {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ) (t : ZMod ℓ) :
    kloostermanMult ℓ t = 1 ↔ t = 2 ∨ t = -2 := by
  have he := prime_kloosterman_multiplicity hℓ t
  have hz := legendreSym.eq_zero_iff ℓ ((t.val : ℤ) ^ 2 - 4)
  push_cast at hz
  rw [ZMod.natCast_zmod_val] at hz
  constructor
  · intro h
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (by linear_combination hz.mp (by omega))
  · rintro (ht | ht) <;> have : t ^ 2 - 4 = 0 := by rw [ht]; ring
    all_goals have := hz.mpr this; omega

/-- A multiplier preserving all multiplicities up to translation has zero translation
and is one of the two signs. -/
theorem prime_kloosterman_stabilizer {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ) (u : (ZMod ℓ)ˣ)
    (c : ℤ) (h : ∀ t : ZMod ℓ, (kloostermanMult ℓ (u * t) : ℤ) = kloostermanMult ℓ t + c) :
    c = 0 ∧ (u = 1 ∨ u = -1) := by
  have hc := h 0
  simp only [mul_zero] at hc
  have hc₀ : c = 0 := by omega
  have ht := h 2
  have hone := (prime_kloosterman_multiplicity_one hℓ 2).2 (Or.inl rfl)
  have h₂ : (2 : ZMod ℓ) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  refine ⟨hc₀, ?_⟩
  rcases (prime_kloosterman_multiplicity_one hℓ _).1 (by omega : kloostermanMult ℓ (u * 2) = 1)
    with hpos | hneg
  · exact Or.inl (Units.ext (mul_right_cancel₀ h₂ (by simpa using hpos)))
  · exact Or.inr (Units.ext (mul_right_cancel₀ h₂ (by simpa using hneg)))

/-- The subgroup of unit multipliers fixing the local exponent vector. -/
def kloostermanStabilizer (ℓ : ℕ) [NeZero ℓ] : Subgroup (ZMod ℓ)ˣ where
  carrier := {u | ∀ t, kloostermanMult ℓ (u * t) = kloostermanMult ℓ t}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv t
    change kloostermanMult ℓ ((u : ZMod ℓ) * v * t) = _
    rw [mul_assoc, hu, hv]
  inv_mem' := by
    intro u hu t
    simpa [← mul_assoc] using (hu ((↑u⁻¹ : ZMod ℓ) * t)).symm

private theorem mem_stabilizer_iff {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ) (u : (ZMod ℓ)ˣ) :
    u ∈ kloostermanStabilizer ℓ ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro hu
    exact (prime_kloosterman_stabilizer hℓ u 0 (fun t => by
      rw [add_zero]; exact_mod_cast hu t)).2
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · intro t
      simp only [Units.val_neg, Units.val_one, neg_one_mul]
      apply Nat.cast_injective (R := ℤ)
      rw [prime_kloosterman_multiplicity hℓ, prime_kloosterman_multiplicity hℓ]
      simp [legendreSym]

private theorem stabilizer_card {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ) :
    Nat.card (kloostermanStabilizer ℓ) = 2 := by
  classical
  have h₂ : (2 : ZMod ℓ) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have hsign : (1 : (ZMod ℓ)ˣ) ≠ -1 := by
    intro h
    have he := congrArg Units.val h
    simp only [Units.val_one, Units.val_neg] at he
    exact h₂ (by linear_combination he)
  let s : Finset (ZMod ℓ)ˣ := {1, -1}
  have hs (x : (ZMod ℓ)ˣ) : x ∈ s ↔ x ∈ kloostermanStabilizer ℓ := by
    simp only [s, mem_insert, mem_singleton, mem_stabilizer_iff hℓ]
  exact (Nat.card_congr (Equiv.subtypeEquivRight (fun x => (hs x).symm))).trans
    ((Nat.card_eq_fintype_card.trans (Fintype.card_coe s)).trans (card_pair hsign))

/-- The simultaneous stabilizer has order four. Its index counts the multiplier orbit,
and four times this index determines the sum of the prime factors. -/
theorem semiprime_kloosterman_stabilizer_card {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (_hpq : p ≠ q) :
    let H := (kloostermanStabilizer p).prod (kloostermanStabilizer q)
    Nat.card H = 4 ∧ H.index = (p - 1) * (q - 1) / 4 ∧
      4 * ((p - 1) * (q - 1) / 4) = p * q + 1 - (p + q) := by
  dsimp only
  have hcard := Nat.card_congr ((kloostermanStabilizer p).prodEquiv
    (kloostermanStabilizer q)).toEquiv
  rw [Nat.card_prod, stabilizer_card hp, stabilizer_card hq] at hcard
  have hi := ((kloostermanStabilizer p).prod (kloostermanStabilizer q)).index_mul_card
  rw [hcard, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card_units, ZMod.card_units] at hi
  refine ⟨hcard, by omega, ?_⟩
  have ht : (p - 1) * (q - 1) + (p + q) = p * q + 1 := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    ring
  omega

/-! ## The cyclotomic value and its degree -/

private def exponent {R : Type*} [CommRing R] (x : Rˣ) : R := x + (↑x⁻¹ : R)

private def transform {R K : Type*} [CommRing R] [Fintype Rˣ] [Field K]
    (ψ : AddChar R K) (a : R) : K := ∑ x : Rˣ, ψ (a * exponent x)

-- Fourier inversion counts solutions of a(x + 1/x) = t, including the zero frequency.
private theorem fourier_fiber {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [Field K]
    (ψ : AddChar (ZMod ℓ) K) (hψ : ψ.IsPrimitive) (a t : ZMod ℓ) :
    ∑ v, transform ψ (a * v) * ψ (v * -t) =
      (ℓ : K) * ((univ.filter fun x : (ZMod ℓ)ˣ => a * exponent x = t).card : K) := by
  simp only [transform, sum_mul]
  rw [sum_comm]
  have term (x : (ZMod ℓ)ˣ) : ∑ v : ZMod ℓ, ψ (a * v * exponent x) * ψ (v * -t) =
      if a * exponent x = t then (ℓ : K) else 0 := by
    simp_rw [← AddChar.map_add_eq_mul, show ∀ v : ZMod ℓ,
      a * v * exponent x + v * -t = v * (a * exponent x - t) by intro v; ring]
    rw [AddChar.sum_mulShift _ hψ]
    simp [sub_eq_zero, ZMod.card, apply_ite Nat.cast]
  simp only [term, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  exact mul_comm ..

-- Omitting the zero frequency leaves ℓ times a fiber cardinality minus (ℓ - 1).
private theorem transform_trace_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [Field K] [CharZero K]
    (ψ : AddChar (ZMod ℓ) K) (hψ : ψ.IsPrimitive) :
    ∑ u : (ZMod ℓ)ˣ, transform ψ (u : ZMod ℓ) ≠ 0 := by
  have hf := fourier_fiber ψ hψ 1 0
  simp only [one_mul, neg_zero, mul_zero, AddChar.map_zero_eq_one, mul_one] at hf
  have he : ∑ u : (ZMod ℓ)ˣ, transform ψ (u : ZMod ℓ) =
      ∑ v ∈ univ.erase (0 : ZMod ℓ), transform ψ v := by
    rw [sum_subtype _ (by simp : ∀ v : ZMod ℓ, v ∈ univ.erase 0 ↔ v ≠ 0)]
    exact Equiv.sum_comp unitsEquivNeZero (fun v => transform ψ v.val)
  intro h
  rw [he, sum_erase_eq_sub (mem_univ _), hf] at h
  simp only [transform, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card_units,
    nsmul_one, sub_eq_zero] at h
  have hn : ℓ * (univ.filter fun x : (ZMod ℓ)ˣ => exponent x = 0).card = ℓ - 1 := by
    exact_mod_cast h
  have hd : ℓ ∣ ℓ - 1 := ⟨_, hn.symm⟩
  have hp := (Fact.out : ℓ.Prime).one_lt
  exact (Nat.le_of_dvd (by omega) hd).not_gt (by omega)

private theorem transform_fixed_iff {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ) {K : Type*}
    [Field K] [CharZero K] (ψ : AddChar (ZMod ℓ) K) (hψ : ψ.IsPrimitive) (u : (ZMod ℓ)ˣ) :
    (∀ v : (ZMod ℓ)ˣ, transform ψ (↑(u * v) : ZMod ℓ) = transform ψ v) ↔
      u ∈ kloostermanStabilizer ℓ := by
  constructor
  · intro h t
    have hv (v : ZMod ℓ) : transform ψ (u * v) = transform ψ v := by
      by_cases hz : v = 0
      · simp [hz]
      · exact h (Units.mk0 v hz)
    have H := fourier_fiber ψ hψ (u : ZMod ℓ) (u * t)
    simp only [hv, mul_right_inj' u.ne_zero] at H
    have H₁ := fourier_fiber ψ hψ 1 (u * t)
    simp only [one_mul] at H₁
    exact_mod_cast (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne ℓ))
      (H₁.symm.trans H))
  · intro hu v
    rcases (mem_stabilizer_iff hℓ u).mp hu with rfl | rfl
    · simp
    · have he (x : (ZMod ℓ)ˣ) : exponent (-x) = -exponent x := by
        simp only [exponent, Units.val_inv_eq_inv_val, Units.val_neg, inv_neg, neg_add]
      simpa only [transform, neg_one_mul, one_mul, Units.val_neg, neg_mul, Equiv.neg_apply, he, mul_neg]
        using (Equiv.sum_comp (Equiv.neg (ZMod ℓ)ˣ)
          (fun x : (ZMod ℓ)ˣ => ψ ((v : ZMod ℓ) * exponent x)))

-- Averaging over one unit group isolates the other factor, since each local trace is nonzero.
private theorem product_family_fixed {G J K : Type*} [Group G] [Group J] [Fintype G] [Fintype J]
    [Field K] (f : G → K) (g : J → K) (hf : ∑ x, f x ≠ 0) (hg : ∑ y, g y ≠ 0)
    (u : G) (v : J) :
    (∀ x y, f (u * x) * g (v * y) = f x * g y) ↔
      (∀ x, f (u * x) = f x) ∧ (∀ y, g (v * y) = g y) := by
  constructor
  · intro h
    constructor
    · intro x
      have he := sum_congr (s₁ := univ) rfl fun y _ => h x y
      simp only [← mul_sum] at he
      rw [show (∑ i, g (v * i)) = ∑ i, g i from Equiv.sum_comp (Equiv.mulLeft v) g] at he
      exact mul_right_cancel₀ hg he
    · intro y
      have he := sum_congr (s₁ := univ) rfl fun x _ => h x y
      simp only [← sum_mul] at he
      rw [show (∑ i, f (u * i)) = ∑ i, f i from Equiv.sum_comp (Equiv.mulLeft u) f] at he
      exact mul_left_cancel₀ hf he
  · rintro ⟨hu, hv⟩ x y
    rw [hu, hv]

open IsCyclotomicExtension

attribute [local instance 2000] CyclotomicField.algebra

private noncomputable def standardChar (n : ℕ) [NeZero n] :
    AddChar (ZMod n) (CyclotomicField n ℚ) := AddChar.zmodChar n (zeta_pow n ℚ _)

private noncomputable def cyclotomicAut (n : ℕ) [NeZero n] :
    (CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ) ≃* (ZMod n)ˣ :=
  autEquivPow _ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))

private theorem aut_char {n : ℕ} [NeZero n] (σ : CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ)
    (t : ZMod n) : σ (standardChar n t) = standardChar n ((cyclotomicAut n σ : ZMod n) * t) := by
  let u := cyclotomicAut n σ
  have hζ : (zeta n ℚ (CyclotomicField n ℚ)) ^ (u : ZMod n).val = σ (zeta n ℚ _) :=
    (zeta_spec n ℚ _).autToPow_spec ℚ σ
  change σ (zeta n ℚ _ ^ t.val) = _
  rw [map_pow, ← hζ, ← pow_mul]
  change _ = AddChar.zmodChar n _ ((u : ZMod n) * t)
  rw [← ZMod.natCast_zmod_val (u : ZMod n), ← ZMod.natCast_zmod_val t,
    ← Nat.cast_mul, AddChar.zmodChar_apply']
  simp

/-- The unnormalized ordinary sum `S(1,1;n)` in the rational cyclotomic field,
using Mathlib's distinguished primitive root. -/
noncomputable def cyclotomicKloosterman (n : ℕ) [NeZero n] : CyclotomicField n ℚ :=
  transform (standardChar n) 1

private theorem aut_transform {n : ℕ} [NeZero n] (σ : CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ)
    (a : ZMod n) : σ (transform (standardChar n) a) =
      transform (standardChar n) ((cyclotomicAut n σ : ZMod n) * a) := by
  simp only [transform, map_sum, aut_char, mul_assoc]

private theorem aut_fixed_family {n : ℕ} [NeZero n]
    (σ : CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ) :
    σ (cyclotomicKloosterman n) = cyclotomicKloosterman n ↔
      ∀ v : (ZMod n)ˣ, transform (standardChar n) (↑(cyclotomicAut n σ * v) : ZMod n) =
        transform (standardChar n) v := by
  constructor
  · intro h v
    have hv := congrArg ((cyclotomicAut n).symm v) h
    simpa only [cyclotomicKloosterman, aut_transform, MulEquiv.apply_symm_apply,
      mul_one, one_mul, Units.val_mul, mul_comm (v : ZMod n)] using hv
  · intro h
    simpa [cyclotomicKloosterman, aut_transform] using h 1

private theorem standard_primitive (n : ℕ) [NeZero n] : (standardChar n).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root n (zeta_spec n ℚ _)

/-- At a prime, a cyclotomic automorphism fixes the sum exactly for the two sign
multipliers. No automorphism takes the sum to its negative. -/
theorem prime_kloosterman_galois {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ)
    (σ : CyclotomicField ℓ ℚ ≃ₐ[ℚ] CyclotomicField ℓ ℚ) :
    let u := autEquivPow (CyclotomicField ℓ ℚ) (Polynomial.cyclotomic.irreducible_rat (NeZero.pos ℓ)) σ
    (σ (cyclotomicKloosterman ℓ) = cyclotomicKloosterman ℓ ↔ u = 1 ∨ u = -1) ∧
      σ (cyclotomicKloosterman ℓ) ≠ -cyclotomicKloosterman ℓ := by
  let u := cyclotomicAut ℓ σ
  change (_ ↔ u = 1 ∨ u = -1) ∧ _
  constructor
  · rw [aut_fixed_family, transform_fixed_iff hℓ _ (standard_primitive ℓ)]
    exact mem_stabilizer_iff hℓ u
  · intro h
    let f (v : (ZMod ℓ)ˣ) := transform (standardChar ℓ) v
    have hh (v : (ZMod ℓ)ˣ) : f (u * v) = -f v := by
      have hv := congrArg ((cyclotomicAut ℓ).symm v) h
      simpa only [cyclotomicKloosterman, aut_transform, map_neg, MulEquiv.apply_symm_apply,
        mul_one, one_mul, Units.val_mul, mul_comm (v : ZMod ℓ), f, u] using hv
    have hs := sum_congr (s₁ := univ) rfl fun v _ => hh v
    rw [show (∑ v, f (u * v)) = ∑ v, f v from Equiv.sum_comp (Equiv.mulLeft u) f,
      sum_neg_distrib] at hs
    exact transform_trace_ne_zero _ (standard_primitive ℓ) (by change ∑ v, f v = 0; linear_combination hs / 2)

private def crtUnits {n p q : ℕ} (E : ZMod n ≃+* ZMod p × ZMod q) :
    (ZMod n)ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
  (Units.mapEquiv E.toMulEquiv).trans MulEquiv.prodUnits

private def leftChar {n p q : ℕ} {K : Type*} [Field K]
    (E : ZMod n ≃+* ZMod p × ZMod q) (ψ : AddChar (ZMod n) K) : AddChar (ZMod p) K :=
  (ψ.compAddMonoidHom E.symm.toAddMonoidHom).compAddMonoidHom (.inl _ _)

private def rightChar {n p q : ℕ} {K : Type*} [Field K]
    (E : ZMod n ≃+* ZMod p × ZMod q) (ψ : AddChar (ZMod n) K) : AddChar (ZMod q) K :=
  (ψ.compAddMonoidHom E.symm.toAddMonoidHom).compAddMonoidHom (.inr _ _)

private theorem transform_crt {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q]
    {K : Type*} [Field K] (E : ZMod n ≃+* ZMod p × ZMod q) (ψ : AddChar (ZMod n) K)
    (v : (ZMod n)ˣ) : transform ψ v =
      transform (leftChar E ψ) ((crtUnits E v).1 : ZMod p) *
      transform (rightChar E ψ) ((crtUnits E v).2 : ZMod q) := by
  let U := crtUnits E
  have splitChar (t : ZMod n) : ψ t = leftChar E ψ (E t).1 * rightChar E ψ (E t).2 := by
    change ψ t = ψ (E.symm ((E t).1, 0)) * ψ (E.symm (0, (E t).2))
    rw [← AddChar.map_add_eq_mul, ← map_add]
    simp
  have ex (x : (ZMod n)ˣ) : E (exponent x) = (exponent (U x).1, exponent (U x).2) := by
    unfold exponent
    rw [map_add]
    rfl
  unfold transform
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv U.toEquiv
  intro x
  rw [splitChar, map_mul, ex]
  rfl

private theorem crt_fixed_family {n p q : ℕ} [NeZero n] [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (E : ZMod n ≃+* ZMod p × ZMod q) (u : (ZMod n)ˣ) :
    (∀ v : (ZMod n)ˣ, transform (standardChar n) (↑(u * v) : ZMod n) = transform (standardChar n) v) ↔
      crtUnits E u ∈ (kloostermanStabilizer p).prod (kloostermanStabilizer q) := by
  let ψ := standardChar n
  have hpψ : (leftChar E ψ).IsPrimitive := by
    apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
    intro x hx
    have he := ((standard_primitive n).zmod_char_eq_one_iff n (E.symm (x, 0))).mp hx
    simpa using congrArg (fun t => (E t).1) he
  have hqψ : (rightChar E ψ).IsPrimitive := by
    apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
    intro x hx
    have he := ((standard_primitive n).zmod_char_eq_one_iff n (E.symm (0, x))).mp hx
    simpa using congrArg (fun t => (E t).2) he
  let U := crtUnits E
  let f (x : (ZMod p)ˣ) := transform (leftChar E ψ) x
  let g (y : (ZMod q)ˣ) := transform (rightChar E ψ) y
  have hc (v : (ZMod n)ˣ) : transform (standardChar n) v = f (U v).1 * g (U v).2 :=
    transform_crt E ψ v
  simp only [hc, map_mul, Prod.fst_mul, Prod.snd_mul]
  change (∀ v, f ((U u).1 * (U v).1) * g ((U u).2 * (U v).2) = f (U v).1 * g (U v).2) ↔ _
  let P (z : (ZMod p)ˣ × (ZMod q)ˣ) :=
    f ((U u).1 * z.1) * g ((U u).2 * z.2) = f z.1 * g z.2
  rw [show (∀ v, P (U v)) ↔ ∀ z, P z from U.surjective.forall.symm, Prod.forall]
  exact (product_family_fixed f g (transform_trace_ne_zero _ hpψ) (transform_trace_ne_zero _ hqψ)
    (U u).1 (U u).2).trans (and_congr (transform_fixed_iff hp _ hpψ _) (transform_fixed_iff hq _ hqψ _))

private theorem fixes_generator_iff {K : Type*} [Field K] [Algebra ℚ K] (z : K) (σ : K ≃ₐ[ℚ] K) :
    σ ∈ (IntermediateField.adjoin ℚ {z}).fixingSubgroup ↔ σ z = z := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · exact fun h => h z (IntermediateField.adjoin_simple_le_iff.mp le_rfl)
  · intro hz x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => simpa only [Set.mem_singleton_iff.mp hx] using hz
    | algebraMap x => exact σ.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- The field generated by the ordinary semiprime Kloosterman sum has degree
`(p-1)(q-1)/4` over the rationals. -/
theorem semiprime_kloosterman_degree {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (hpq : p ≠ q) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {cyclotomicKloosterman (p * q)}) =
      (p - 1) * (q - 1) / 4 := by
  let E := ZMod.chineseRemainder ((Nat.coprime_primes Fact.out Fact.out).mpr hpq)
  let A := (cyclotomicAut (p * q)).trans (crtUnits E)
  let H := (kloostermanStabilizer p).prod (kloostermanStabilizer q)
  let L := IntermediateField.adjoin ℚ {cyclotomicKloosterman (p * q)}
  have he : L.fixingSubgroup = H.comap A.toMonoidHom := by
    ext σ
    rw [fixes_generator_iff, aut_fixed_family]
    exact crt_fixed_family hp hq E _
  let : IsGalois ℚ (CyclotomicField (p * q) ℚ) := isGalois {p * q} _ _
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, he, H.index_comap_of_surjective A.surjective]
  exact (semiprime_kloosterman_stabilizer_card hp hq hpq).2.1

/-- Subtracting four times the Kloosterman degree from the level plus one returns
the sum of the two prime factors. -/
theorem kloosterman_degree_recovers_factor_sum {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (hpq : p ≠ q) :
    p * q + 1 - 4 * Module.finrank ℚ (IntermediateField.adjoin ℚ {cyclotomicKloosterman (p * q)}) =
      p + q := by
  rw [semiprime_kloosterman_degree hp hq hpq, (semiprime_kloosterman_stabilizer_card hp hq hpq).2.2]
  exact Nat.sub_sub_self ((Nat.add_le_mul hp.le hq.le).trans (Nat.le_succ _))

#print axioms kh_semiprime_max_sum
#print axioms kh_recovers_larger_prime
#print axioms t4_elliptic_term_bounds
#print axioms t4_sum_window
#print axioms fricke_recovers_order_class_number
#print axioms eta_log_error_le
#print axioms eta_rel_error_le
#print axioms theta_nonzero_rows_le
#print axioms split_prime_power_reduced
#print axioms principal_rep_one_variance
#print axioms variance_of_isolated_value_ge
#print axioms principal_rep_one_sample_barrier
#print axioms prime_kloosterman_multiplicity
#print axioms prime_kloosterman_multiplicity_one
#print axioms prime_kloosterman_stabilizer
#print axioms semiprime_kloosterman_stabilizer_card
#print axioms prime_kloosterman_galois
#print axioms semiprime_kloosterman_degree
#print axioms kloosterman_degree_recovers_factor_sum

end ShorResearch.AnalyticTraceBarriers
