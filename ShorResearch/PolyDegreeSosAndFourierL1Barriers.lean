import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-! # Finite Fourier certificates, Boolean SOS identities, and primitive strips -/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace ShorResearch.PolyDegreeSosAndFourierL1Barriers

section Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The positive-sign Fourier sum of a finite set at an additive character. -/
def charSum (U : Finset G) (c : AddChar G ℂ) : ℂ := ∑ x ∈ U, c x

/-- The number of sample points whose translate by a lies in the target. -/
def translateHits (a : G) (S T : Finset G) : ℕ := by
  classical
  exact (S.filter (fun x => a + x ∈ T)).card

/-- All complex additive characters except the trivial character. -/
def nonzeroChars (G : Type*) [AddCommGroup G] [Fintype G] : Finset (AddChar G ℂ) := by
  classical
  exact univ.erase 0

/-- Character orthogonality counts all pairs with translated sample point equal to target point. -/
theorem pair_sum_eq_card_mul_hits (a : G) (S T : Finset G) :
    ∑ c : AddChar G ℂ, c a * charSum S c * conj (charSum T c) =
      (Fintype.card G : ℂ) * translateHits a S T := by
  classical
  have key (c : AddChar G ℂ) : c a * charSum S c * conj (charSum T c) =
      ∑ x ∈ S, ∑ y ∈ T, c (a + x - y) := by
    simp only [charSum, map_sum, mul_sum, sum_mul, sub_eq_add_neg,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
    exact sum_comm
  simp_rw [key]
  rw [sum_comm]
  simp_rw [show ∀ x : G, (∑ c : AddChar G ℂ, ∑ y ∈ T, c (a + x - y)) =
      ∑ y ∈ T, ∑ c : AddChar G ℂ, c (a + x - y) from fun _ => sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp only [Finset.sum_ite_eq, translateHits]
  rw [← Finset.sum_filter]
  simp [mul_comm]

/-- The squared Fourier norms away from the trivial character sum to the target variance. -/
theorem nontrivial_target_energy (T : Finset G) :
    ∑ c ∈ nonzeroChars G, ‖charSum T c‖ ^ 2 =
      (T.card : ℝ) * (Fintype.card G - T.card) := by
  classical
  have h := congrArg Complex.re (pair_sum_eq_card_mul_hits (0 : G) T T)
  simp [translateHits, Complex.mul_conj] at h
  simp_rw [← Complex.sq_norm] at h
  have h0 := Finset.sum_erase_add (s := (univ : Finset (AddChar G ℂ)))
    (fun c => ‖charSum T c‖ ^ 2) (mem_univ (0 : AddChar G ℂ))
  have hz : charSum T (0 : AddChar G ℂ) = (T.card : ℂ) := by simp [charSum]
  rw [hz] at h0
  simp only [Complex.norm_natCast] at h0
  unfold nonzeroChars
  nlinarith

/-- An upper bound on each target coefficient gives a lower bound on their total norm. -/
theorem fourier_l1_lower_of_max_bias (T : Finset G) (d : ℝ)
    (hd : ∀ c ∈ nonzeroChars G, ‖charSum T c‖ ≤ d * T.card) (hn : 0 < T.card) :
    (Fintype.card G : ℝ) - T.card ≤ d * ∑ c ∈ nonzeroChars G, ‖charSum T c‖ := by
  have H := Finset.sum_le_sum (s := nonzeroChars G) (fun c hc =>
    mul_le_mul_of_nonneg_right (hd c hc) (norm_nonneg (charSum T c)))
  simp_rw [← sq] at H
  rw [nontrivial_target_energy, ← Finset.mul_sum] at H
  have hp : (0 : ℝ) < T.card := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hp
  convert H using 1
  ring

/-- Cauchy–Schwarz bounds the squared sum of target norms by their energy times their count. -/
theorem fourier_l1_upper_cauchy_schwarz (T : Finset G) :
    (∑ c ∈ nonzeroChars G, ‖charSum T c‖) ^ 2 ≤ ((Fintype.card G : ℝ) - 1) *
      ((T.card : ℝ) * (Fintype.card G - T.card)) := by
  classical
  have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (nonzeroChars G)
    (r := fun c => ‖charSum T c‖) (f := fun _ => (1 : ℝ))
    (g := fun c => ‖charSum T c‖ ^ 2)
  have ncard : ((nonzeroChars G).card : ℝ) = Fintype.card G - 1 := by
    simp [nonzeroChars, Nat.cast_sub (Fintype.card_pos (α := G))]
  rw [← nontrivial_target_energy, ← ncard]
  simpa using H (by intros; positivity) (by intros; positivity) (by intros; simp)

/-- The sample bias and the total target Fourier norm bound every translate discrepancy. -/
theorem translate_hit_deviation_le (a : G) (S T : Finset G) (b : ℝ)
    (hb : ∀ c ∈ nonzeroChars G, ‖charSum S c‖ ≤ b * S.card) :
    |(Fintype.card G : ℝ) * translateHits a S T - S.card * T.card| ≤
      (b * S.card) * ∑ c ∈ nonzeroChars G, ‖charSum T c‖ := by
  classical
  let term := fun c : AddChar G ℂ => c a * charSum S c * conj (charSum T c)
  have h := sum_erase_add (s := (univ : Finset (AddChar G ℂ))) term (mem_univ 0)
  change (∑ c ∈ nonzeroChars G, term c) + term 0 = _ at h
  have hz : term 0 = (S.card : ℂ) * T.card := by simp [term, charSum]
  rw [hz, show ∑ c, term c = _ from pair_sum_eq_card_mul_hits a S T] at h
  have eq := eq_sub_of_add_eq h
  have hr : ‖(Fintype.card G : ℂ) * translateHits a S T - S.card * T.card‖ =
      |(Fintype.card G : ℝ) * translateHits a S T - S.card * T.card| := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
      Real.norm_eq_abs] using (Complex.norm_real
      ((Fintype.card G : ℝ) * translateHits a S T - S.card * T.card))
  rw [← hr, ← eq, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun c hc => ?_))
  simpa [term, norm_mul, AddChar.norm_apply] using
    mul_le_mul_of_nonneg_right (hb c hc) (norm_nonneg (charSum T c))

/-- A strict Fourier certificate forces a hit in every translate of a nonempty sample. -/
theorem translate_hit_pos_of_l1_cert (a : G) (S T : Finset G) (b : ℝ) (hm : 0 < S.card)
    (sb : ∀ c ∈ nonzeroChars G, ‖charSum S c‖ ≤ b * S.card)
    (cert : b * (∑ c ∈ nonzeroChars G, ‖charSum T c‖) < T.card) : 0 < translateHits a S T := by
  by_contra! H
  have Z : translateHits a S T = 0 := Nat.eq_zero_of_le_zero H
  have H1 := translate_hit_deviation_le a S T b sb
  rw [Z] at H1
  simp only [Nat.cast_zero, mul_zero, zero_sub, abs_neg,
    abs_of_nonneg (show (0 : ℝ) ≤ S.card * (T.card : ℝ) by positivity)] at H1
  have H2 := mul_lt_mul_of_pos_left cert
    (show (0 : ℝ) < S.card by exact_mod_cast hm)
  linarith only [H1, H2]

/-- Parseval gives a necessary lower bound on the squared bias of a nonempty sample. -/
theorem sample_bias_floor (S : Finset G) (b : ℝ)
    (hb : ∀ c ∈ nonzeroChars G, ‖charSum S c‖ ≤ b * S.card) (hm : 0 < S.card) :
    (Fintype.card G : ℝ) - S.card ≤ S.card * (Fintype.card G - 1) * b ^ 2 := by
  classical
  have H := Finset.sum_le_sum (s := nonzeroChars G)
    (fun c hc => pow_le_pow_left₀ (norm_nonneg (charSum S c)) (hb c hc) 2)
  have ncard : ((nonzeroChars G).card : ℝ) = Fintype.card G - 1 := by
    simp [nonzeroChars, Nat.cast_sub (Fintype.card_pos (α := G))]
  rw [nontrivial_target_energy, sum_const, nsmul_eq_mul, ncard] at H
  have hp : (0 : ℝ) < S.card := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ hp
  convert H using 1
  ring

/-- Eliminating both Fourier bounds gives a strict denominator-free sample size inequality. -/
theorem l1_cert_cap_size_algebra {h m n b d A : ℝ}
    (hh : 1 < h) (hm : 0 < m) (hn : n < h) (hb : 0 ≤ b)
    (hd : 0 < d) (floor : h - n ≤ d * A)
    (cert : b * A < n) (sp : h - m ≤ m * (h - 1) * b ^ 2) :
    h * (h - n) ^ 2 < m * ((h - n) ^ 2 + (h - 1) * (d * n) ^ 2) := by
  have h1 : b * (h - n) < d * n := calc
    _ ≤ b * (d * A) := mul_le_mul_of_nonneg_left floor hb
    _ = d * (b * A) := by ring
    _ < _ := mul_lt_mul_of_pos_left cert hd
  have h2 : (b * (h - n)) ^ 2 < (d * n) ^ 2 :=
    pow_lt_pow_left₀ h1 (mul_nonneg hb (sub_nonneg.mpr hn.le)) (by decide)
  have H := mul_lt_mul_of_pos_left h2 (mul_pos hm (sub_pos.mpr hh))
  have K := mul_le_mul_of_nonneg_right sp (sq_nonneg (h - n))
  nlinarith only [H, K]

/-- A strict hitting certificate requires this sample size for a nonempty proper target. -/
theorem l1_certificate_size_lower (S T : Finset G) {b d : ℝ}
    (hh : 1 < Fintype.card G) (hm : 0 < S.card) (hn : 0 < T.card)
    (hp : T.card < Fintype.card G) (hb : 0 ≤ b) (hd : 0 < d)
    (sb : ∀ c ∈ nonzeroChars G, ‖charSum S c‖ ≤ b * S.card)
    (tb : ∀ c ∈ nonzeroChars G, ‖charSum T c‖ ≤ d * T.card)
    (cert : b * (∑ c ∈ nonzeroChars G, ‖charSum T c‖) < T.card) :
    (Fintype.card G : ℝ) * (Fintype.card G - (T.card : ℝ)) ^ 2 <
      S.card * ((Fintype.card G - (T.card : ℝ)) ^ 2 +
        ((Fintype.card G : ℝ) - 1) * (d * T.card) ^ 2) :=
  l1_cert_cap_size_algebra (by exact_mod_cast hh) (by exact_mod_cast hm) (by exact_mod_cast hp)
    hb hd (fourier_l1_lower_of_max_bias T d tb hn) cert (sample_bias_floor S b sb hm)

end Fourier

/-- Solving the strict progression inequality gives the threshold for the strip parameter. -/
theorem strip_progression_threshold_iff {x θ v : ℝ} (hx : 0 < x) (hθ : θ < 1) :
    (1 - θ) * (v + 1 / x) > 1 / x ↔ v > θ / ((1 - θ) * x) := by
  change 1 / x < (1 - θ) * (v + 1 / x) ↔ θ / ((1 - θ) * x) < v
  rw [div_lt_iff₀ (mul_pos (sub_pos.mpr hθ) hx), div_lt_iff₀ hx]
  field_simp [hx.ne']
  constructor <;> intro h <;> linarith

/-- The quotient-basis substitution separates the affine slice term from the quadratic remainder. -/
theorem affine_quadratic_reduction (C H l a u b t : ℚ) :
    C * (H - l) + 1 - t + (b + H) * u - a * u ^ 2 =
      C * (H - l) + 1 - t + (b + l) * u - (a * u ^ 2 - (H - l) * u) := by
  ring

/-- The squared-norm ratio bound makes the slice contribution dominate the off-slice term. -/
theorem slice_dominates_off_slice (s o b c k : ℝ)
    (hs : 0 < s) (hb : 0 < b) (ho : o ≤ k * s)
    (hc : b * (1 + k) < c) (hk : 0 ≤ k) :
    0 < s / b - o / (c - b) := by
  have hc' : 0 < c - b := by
    nlinarith [mul_nonneg hb.le hk]
  apply sub_pos.mpr
  apply (div_lt_div_iff₀ hc' hb).mpr
  nlinarith [mul_le_mul_of_nonneg_right ho hb.le,
    mul_pos (sub_pos.mpr hc) hs]

/-- The central Johnson level ratio on the slice of weight twice the degree. -/
def johnsonLevelMin (d : ℕ) : ℚ :=
  (Nat.choose (2 * d) d : ℚ) / Nat.choose (4 * d) (2 * d)

/-- Exact central Johnson ratios at degrees two, three, and four. -/
theorem johnson_level_min_values : johnsonLevelMin 2 = 3 / 35 ∧ johnsonLevelMin 3 = 5 / 231 ∧
    johnsonLevelMin 4 = 7 / 1287 := by
  norm_num [johnsonLevelMin, Nat.choose]

/-- The Erdős–Turán ruler mark at index i for modulus q. -/
def erdosTuranMark (q i : ℕ) : ℕ := 2 * q * i + i ^ 2 % q

/-- The positive differences of the Erdős–Turán marks determine their ordered endpoints. -/
theorem erdos_turan_sidon_distinct {q i j k l : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hi : i < q) (hj : j < q) (hk : k < q) (hl : l < q) (hij : i < j) (hkl : k < l)
    (he : erdosTuranMark q j - erdosTuranMark q i =
      erdosTuranMark q l - erdosTuranMark q k) : i = k ∧ j = l := by
  have hqpos := hq.pos
  have remLt (n : ℕ) := Nat.mod_lt (n ^ 2) hqpos
  have step {a b : ℕ} (hab : a < b) : erdosTuranMark q a ≤ erdosTuranMark q b := by
    have H := Nat.mul_le_mul_left (2 * q) (Nat.succ_le_of_lt hab)
    rw [Nat.mul_succ] at H
    unfold erdosTuranMark
    have := remLt a
    omega
  have H₁ := step hij
  have H₂ := step hkl
  have H : erdosTuranMark q j + erdosTuranMark q k =
      erdosTuranMark q l + erdosTuranMark q i := by omega
  unfold erdosTuranMark at H
  have combine (a b : ℕ) :
      2 * q * a + a ^ 2 % q + (2 * q * b + b ^ 2 % q) =
        a ^ 2 % q + b ^ 2 % q + 2 * q * (a + b) := by ring
  rw [combine, combine] at H
  have small (a b : ℕ) : a ^ 2 % q + b ^ 2 % q < 2 * q := by
    have := remLt a
    have := remLt b
    omega
  -- Each sum of two remainders is below the radix, so division recovers the index sum.
  have idx := congrArg (· / (2 * q)) H
  simp only [Nat.add_mul_div_left _ _ (by omega : 0 < 2 * q), Nat.div_eq_of_lt (small _ _),
    Nat.zero_add] at idx
  rw [idx] at H
  have remEq := Nat.add_right_cancel H
  let : Fact q.Prime := ⟨hq⟩
  have liftEq {a b : ℕ} (ha : a < q) (hb : b < q) (e : (a : ZMod q) = b) : a = b := by
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val e
  have idxZ : (j : ZMod q) + k = l + i := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod q)) idx
  have sqZ := congrArg (fun n : ℕ => (n : ZMod q)) remEq
  simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] at sqZ
  -- Factor the difference of squares and cancel the common nonzero index difference.
  have diff : (j : ZMod q) - i = l - k := by linear_combination idxZ
  have prodEq : ((j : ZMod q) - i) * (j + i) = (l - k) * (l + k) := by
    linear_combination sqZ
  rw [← diff] at prodEq
  have ne : (j : ZMod q) - i ≠ 0 :=
    sub_ne_zero.mpr (fun e => hij.ne' (liftEq hj hi e))
  have sumEq := mul_left_cancel₀ ne prodEq
  have htwo : 2 < q := by
    obtain ⟨m, hm⟩ := hodd
    have := hq.two_le
    omega
  have twoNe : (2 : ZMod q) ≠ 0 := fun e =>
    (by decide : (2 : ℕ) ≠ 0) (liftEq htwo hqpos (by simpa using e))
  have twice : (2 : ZMod q) * i = 2 * k := by linear_combination sumEq - idxZ
  have ik := mul_left_cancel₀ twoNe twice
  exact ⟨liftEq hi hk ik, liftEq hj hl (by linear_combination idxZ + ik)⟩

/-- Sharp uniform squared-gap bound with C at least one hundred times D.
Equality occurs at α = 9/8, D = C/100 and ρ = α C² + 5 D C. -/
theorem h27_degree_six_prime_sum_gap {α C D ρ : ℝ} (hα : 1 + 1 / 8 ≤ α) (hC : 0 < C)
    (hρ : ρ ≤ α * C ^ 2 + 5 * D * C) (hDC : 100 * D ≤ C) :
    -(59 / 320) * C ^ 2 ≤ ((1 + α) * C) ^ 2 - 4 * ρ := by
  have hsq : (1 / 8 : ℝ) ^ 2 ≤ (α - 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg C),
    mul_le_mul_of_nonneg_right hDC hC.le, hρ]

/-- A sufficiently large ratio of C to D gives the positive H27 semiprime sum gap. -/
theorem h27_degree_six_prime_sum_gap_of_large_scale {α C D ρ : ℝ}
    (hα : 1 + 1 / 8 ≤ α) (hC : 0 < C) (hρ : ρ ≤ α * C ^ 2 + 5 * D * C)
    (hDC : 2560 * D ≤ C) : C / 640 ≤ (1 + α) * C - 2 * Real.sqrt ρ := by
  have hα' : 0 ≤ α - 9 / 8 := by linarith
  have ht : 0 ≤ (1 + α) * C - C / 640 := by
    nlinarith only [mul_nonneg hα' hC.le, hC.le]
  have gap : 4 * ρ ≤ ((1 + α) * C - C / 640) ^ 2 := by
    nlinarith only [hρ, mul_le_mul_of_nonneg_right hDC hC.le, sq_nonneg ((α - 9 / 8) * C),
      mul_nonneg hα' (sq_nonneg C), sq_nonneg C]
  by_cases hr : 0 ≤ ρ
  · have hsq : (2 * Real.sqrt ρ) ^ 2 ≤ ((1 + α) * C - C / 640) ^ 2 := by
      simpa only [mul_pow, Real.sq_sqrt hr, show (2 : ℝ) ^ 2 = 4 by norm_num] using gap
    linarith only [(sq_le_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt ρ) ht).mp hsq]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hr)]
    linarith only [ht]

/-- The indicator of a specified three-bit mask, with bit zero the least significant bit. -/
def carryIndicator (i u : Fin 8) : ℚ := if u = i then 1 else 0

/-- The signed carry b + 2v − t, with t, b, v in increasing bit order. -/
def carryResidual (u : Fin 8) : ℚ :=
  (if u.val.testBit 1 then 1 else 0) + 2 * (if u.val.testBit 2 then 1 else 0) -
    (if u.val.testBit 0 then 1 else 0)

/-- The three Boolean squares give the signed carry product on every mask for target seventeen. -/
theorem carry_four_bit_sos_identity_seventeen (u : Fin 8) :
    carryResidual u * (carryResidual u - 1) =
      2 * ((carryIndicator 1 u + carryIndicator 6 u) ^ 2 +
        (carryIndicator 4 u + carryIndicator 6 u) ^ 2 +
        (carryIndicator 7 u - carryIndicator 6 u) ^ 2) := by
  fin_cases u <;> decide +kernel

/-- The two affine reciprocal interpolants on the reduced support, selected by the low bit t. -/
def carryReciprocal (t x v w : ℚ) : ℚ :=
  (1 - t) * (-1 / 16 + 3 * x / 16 - v / 16 - w / 16) +
    t * (-1 / 8 + 5 * x / 32 + 3 * v / 16 + 3 * w / 16)

/-- At either low bit and each of the four allowed triples, the interpolant inverts AB − 17.
The support index selects 000, 001, 010, 100 in that order. -/
theorem carry_four_bit_reciprocal_cert_seventeen (low : Fin 2) (support : Fin 4) :
    let t : ℚ := low.val
    let x : ℚ := if support = 3 then 1 else 0
    let v : ℚ := if support = 2 then 1 else 0
    let w : ℚ := if support = 1 then 1 else 0
    ((1 + 2 * t + 4 * x + 8 * v) * (1 + 2 * t + 4 * x + 8 * w) - 17) *
      carryReciprocal t x v w = 1 := by
  fin_cases low <;> fin_cases support <;> decide +kernel

/-- Dividing both coordinates of a strip edge by their gcd leaves absolute error at most w. -/
private theorem primitive_error_le {u v h l : ℤ} {w : ℕ} (hh : h ≠ 0)
    (he : |u * h - v * l| ≤ (w : ℤ) * (h.gcd l : ℤ)) :
    |u * (h / (h.gcd l : ℤ)) - v * (l / (h.gcd l : ℤ))| ≤ (w : ℤ) := by
  have hp : (0 : ℤ) < h.gcd l := by exact_mod_cast Int.gcd_pos_of_ne_zero_left l hh
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp, ← abs_mul, sub_mul, mul_assoc, mul_assoc,
    abs_of_pos hp, Int.ediv_mul_cancel (Int.gcd_dvd_left ..),
    Int.ediv_mul_cancel (Int.gcd_dvd_right ..)]
  exact he

/-- Each neighbor is determined by its gcd with h and its reduced coordinate modulo the
number of integer points that can fit in a strip of width 2w/|v|. -/
theorem primitive_strip_neighbor_card (u v h : ℤ) (w : ℕ) (I : Finset ℤ) (hv : v ≠ 0)
    (hh : h ≠ 0) :
    (I.filter (fun l => |u * h - v * l| ≤ (w : ℤ) * (Int.gcd h l : ℤ))).card ≤
      (Nat.divisors h.natAbs).card * (1 + 2 * w / v.natAbs) := by
  let n := 1 + 2 * w / v.natAbs
  have hn : (0 : ℤ) < n := by
    dsimp [n]
    positivity
  let y (l : ℤ) := l / (h.gcd l : ℤ)
  -- Within a gcd fiber the reduced coordinates differ by less than n.
  let code (l : ℤ) := (h.gcd l, (y l % (n : ℤ)).toNat)
  change _ ≤ h.natAbs.divisors.card * n
  rw [← card_range n, ← card_product]
  apply card_le_card_of_injOn code
  · intro l _
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Int.gcd_dvd_natAbs_left .., Int.natAbs_ne_zero.mpr hh⟩,
      mem_range.mpr ?_⟩
    have := Int.emod_lt_of_pos (y l) hn
    change (y l % (n : ℤ)).toNat < n
    omega
  · intro l hl k hk eqCode
    have hg : h.gcd l = h.gcd k := congrArg Prod.fst eqCode
    have hmodNat : (y l % (n : ℤ)).toNat = (y k % (n : ℤ)).toNat :=
      congrArg Prod.snd eqCode
    have hmod : y l ≡ y k [ZMOD (n : ℤ)] := by
      change y l % (n : ℤ) = y k % (n : ℤ)
      have := Int.emod_nonneg (y l) hn.ne'
      have := Int.emod_nonneg (y k) hn.ne'
      omega
    have el : |u * (h / (h.gcd l : ℤ)) - v * y l| ≤ w :=
      primitive_error_le hh (mem_filter.mp hl).2
    have ek : |u * (h / (h.gcd k : ℤ)) - v * y k| ≤ w :=
      primitive_error_le hh (mem_filter.mp hk).2
    rw [hg] at el
    have width : |v * (y k - y l)| ≤ (2 * w : ℤ) := by
      rw [mul_sub, abs_le]
      rw [abs_le] at el ek
      omega
    rw [abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at width
    have bound : (y k - y l).natAbs ≤ 2 * w / v.natAbs := by
      apply (Nat.le_div_iff_mul_le (Int.natAbs_pos.mpr hv)).mpr
      rw [Nat.mul_comm]
      exact_mod_cast width
    have small : (y k - y l).natAbs < (n : ℤ).natAbs := by
      simp only [Int.natAbs_natCast]
      dsimp [n]
      omega
    have same : y k - y l = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp hmod) small
    have yl : y l * (h.gcd l : ℤ) = l := Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
    have yk : y k * (h.gcd k : ℤ) = k := Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
    rw [hg, ← sub_eq_zero.mp same] at yl
    exact yl.symm.trans yk

/-- Grouping edge mass by its first coordinate bounds it by the maximum row count. -/
private theorem row_square_sum_le (I : Finset ℤ) (P : ℤ → ℤ → Prop) [DecidableRel P]
    (a : ℤ → ℝ) (m : ℕ) (hm : ∀ h ∈ I, (I.filter (P h)).card ≤ m) :
    (∑ h ∈ I, ∑ l ∈ I, if P h l then a h ^ 2 else 0) ≤ (m : ℝ) * ∑ h ∈ I, a h ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro h hI
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm h hI) (sq_nonneg _)

/-- Row and column strip counts bound the Gram sum by their geometric mean times diagonal mass. -/
theorem primitive_strip_gram_le_diag (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) (w : ℕ)
    (I : Finset ℤ) (hI : ∀ h ∈ I, h ≠ 0) (a : ℤ → ℝ) (ha : ∀ h ∈ I, 0 ≤ a h)
    (B : ℤ → ℤ → ℝ) (hB : ∀ h ∈ I, ∀ l ∈ I, B h l ≤ 1)
    (τMax : ℕ) (hτ : ∀ h ∈ I, h.natAbs.divisors.card ≤ τMax) :
    (∑ h ∈ I, ∑ l ∈ I, if |u * h - v * l| ≤ (w : ℤ) * (Int.gcd h l : ℤ)
      then a h * a l * B h l else 0) ≤
      (τMax : ℝ) * Real.sqrt (((1 + 2 * w / u.natAbs : ℕ) : ℝ) *
        ((1 + 2 * w / v.natAbs : ℕ) : ℝ)) * ∑ h ∈ I, a h ^ 2 := by
  let edge (h l : ℤ) := |u * h - v * l| ≤ (w : ℤ) * (Int.gcd h l : ℤ)
  let E := (I ×ˢ I).filter (fun p => edge p.1 p.2)
  let U := 1 + 2 * w / u.natAbs
  let V := 1 + 2 * w / v.natAbs
  let D := ∑ h ∈ I, a h ^ 2
  have hD : 0 ≤ D := sum_nonneg (fun _ _ => sq_nonneg _)
  have rows (h : ℤ) (hi : h ∈ I) : (I.filter (edge h)).card ≤ τMax * V :=
    (primitive_strip_neighbor_card u v h w I hv (hI h hi)).trans
      (Nat.mul_le_mul_right _ (hτ h hi))
  have cols (l : ℤ) (li : l ∈ I) : (I.filter (fun h => edge h l)).card ≤ τMax * U := by
    simpa only [edge, abs_sub_comm (u * _) (v * l), Int.gcd_comm _ l] using
      (primitive_strip_neighbor_card v u l w I hu (hI l li)).trans
        (Nat.mul_le_mul_right _ (hτ l li))
  have rowMass : (∑ p ∈ E, a p.1 ^ 2) ≤ (τMax : ℝ) * V * D := by
    simpa only [E, sum_filter, sum_product, Nat.cast_mul, D] using
      row_square_sum_le I edge a (τMax * V) rows
  have colMass : (∑ p ∈ E, a p.2 ^ 2) ≤ (τMax : ℝ) * U * D := by
    simp only [E, sum_filter, sum_product]
    rw [sum_comm]
    simpa only [Nat.cast_mul, D] using
      row_square_sum_le I (fun l h => edge h l) a (τMax * U) cols
  calc
    _ = ∑ p ∈ E, a p.1 * a p.2 * B p.1 p.2 := by simp only [E, edge, sum_filter, sum_product]
    _ ≤ ∑ p ∈ E, a p.1 * a p.2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h, l⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mul_le_of_le_one_right (mul_nonneg (ha _ h) (ha _ l)) (hB _ h _ l)
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt E (fun p => a p.1) (fun p => a p.2)
    _ ≤ Real.sqrt ((τMax : ℝ) * V * D) * Real.sqrt ((τMax : ℝ) * U * D) :=
      mul_le_mul (Real.sqrt_le_sqrt rowMass) (Real.sqrt_le_sqrt colMass)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (((τMax : ℝ) * D) ^ 2 * ((U : ℝ) * V)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      change (τMax : ℝ) * D * _ = (τMax : ℝ) * _ * D
      ring

/-- Weighted Cauchy–Schwarz gives square-root weak duality for every feasible column measure. -/
theorem finite_covering_sqrt_weak_duality {C : Type*} [Fintype C] (a μ W : C → ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (hW : ∀ z, 0 < W z) {Γ : ℝ} (hΓ : ∑ z, μ z * W z ≤ Γ) :
    (∑ z, a z * Real.sqrt (μ z)) ^ 2 ≤ Γ * ∑ z, (a z) ^ 2 / W z := by
  have perColumn (z : C) : (a z * Real.sqrt (μ z)) ^ 2 ≤
      (μ z * W z) * (a z ^ 2 / W z) := by
    rw [mul_pow, Real.sq_sqrt (hμ z)]
    apply le_of_eq
    field_simp [(hW z).ne']
  apply (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun z _ => mul_nonneg (hμ z) (hW z).le)
    (fun z _ => div_nonneg (sq_nonneg (a z)) (hW z).le) (fun z _ => perColumn z)).trans
  exact mul_le_mul_of_nonneg_right hΓ (sum_nonneg (fun z _ => div_nonneg (sq_nonneg _) (hW z).le))

#print axioms pair_sum_eq_card_mul_hits
#print axioms nontrivial_target_energy
#print axioms fourier_l1_lower_of_max_bias
#print axioms fourier_l1_upper_cauchy_schwarz
#print axioms translate_hit_deviation_le
#print axioms translate_hit_pos_of_l1_cert
#print axioms sample_bias_floor
#print axioms l1_cert_cap_size_algebra
#print axioms l1_certificate_size_lower
#print axioms strip_progression_threshold_iff
#print axioms affine_quadratic_reduction
#print axioms slice_dominates_off_slice
#print axioms johnson_level_min_values
#print axioms erdos_turan_sidon_distinct
#print axioms h27_degree_six_prime_sum_gap
#print axioms h27_degree_six_prime_sum_gap_of_large_scale
#print axioms carry_four_bit_sos_identity_seventeen
#print axioms carry_four_bit_reciprocal_cert_seventeen
#print axioms primitive_strip_neighbor_card
#print axioms primitive_strip_gram_le_diag
#print axioms finite_covering_sqrt_weak_duality

end ShorResearch.PolyDegreeSosAndFourierL1Barriers
