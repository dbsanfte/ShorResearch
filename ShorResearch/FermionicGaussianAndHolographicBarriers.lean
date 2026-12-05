import ShorResearch.QuantumMagicAndXorEnergyBarriers

/-!
# Fermionic Gaussian and holographic barriers

Two-bit nonresonance excludes every off-diagonal Majorana contribution on a
residue class. The covariance and excitation estimates below give the associated
scalar bounds. For common changes of basis, explicit polynomial certificates
obstruct AND and the five-leg full adder.
-/

namespace ShorResearch

open Finset
open scoped InnerProductSpace Polynomial

/-- No relevant bit separation gives either sign of one modulo the period. -/
def TwoBitFree (r m : ℕ) : Prop :=
  ∀ d, 0 < d → d < m → ¬ r ∣ 2 ^ d - 1 ∧ ¬ r ∣ 2 ^ d + 1

/-- Toggling bit `a` changes a bounded word by exactly its place value. -/
private theorem flip_one_bit {m a x : ℕ} (ha : a < m) (hx : x < 2 ^ m) :
    x ^^^ 2 ^ a = x + 2 ^ a ∨ x = (x ^^^ 2 ^ a) + 2 ^ a := by
  have h := QuantumMagicAndXorEnergyBarriers.xor_residue_decomposition m x (2 ^ a)
    (Nat.pow_lt_pow_right (by decide) ha) hx
  dsimp only at h
  rw [Nat.and_two_pow] at h
  cases hbit : x.testBit a <;> simp [hbit] at h <;> omega

/-- An odd period greater than one separates a word from every one-bit flip. -/
theorem no_one_bit_collision_mod_odd {m r a x : ℕ} (hr : Odd r) (hlt : 1 < r)
    (ha : a < m) (hx : x < 2 ^ m) : ¬ x ≡ x ^^^ 2 ^ a [MOD r] := by
  intro h
  have hd : r ∣ 2 ^ a := by
    rcases flip_one_bit ha hx with hbit | hbit
    · exact Nat.sub_eq_of_eq_add' hbit ▸ h.dvd'
    · exact Nat.sub_eq_of_eq_add' hbit ▸ h.symm.dvd'
  exact hlt.ne' ((hr.coprime_two_right.pow_right a).eq_one_of_dvd hd)

/-- After cancelling the smaller place value, a two-bit collision would give
one of the two excluded divisibilities at separation `b - a`. -/
theorem no_two_bit_collision_mod_free {m r a b x : ℕ} (hr : Odd r) (hf : TwoBitFree r m)
    (hab : a < b) (hb : b < m) (hx : x < 2 ^ m) :
    ¬ x ≡ ((x ^^^ 2 ^ a) ^^^ 2 ^ b) [MOD r] := by
  intro h
  let y := x ^^^ 2 ^ a
  let z := y ^^^ 2 ^ b
  change x ≡ z [MOD r] at h
  have ha := hab.trans hb
  have hy : y < 2 ^ m := Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) ha)
  have h₁ : y = x + 2 ^ a ∨ x = y + 2 ^ a := flip_one_bit ha hx
  have h₂ : z = y + 2 ^ b ∨ y = z + 2 ^ b := flip_one_bit hb hy
  have hpow : 2 ^ a * 2 ^ (b - a) = (2 : ℕ) ^ b := by
    rw [← pow_add, Nat.add_sub_of_le hab.le]
  obtain ⟨hminus, hplus⟩ := hf (b - a) (by omega) (by omega)
  have hcop := hr.coprime_two_right.pow_right a
  have minus : ¬ r ∣ 2 ^ b - 2 ^ a := fun hd => hminus (hcop.dvd_of_dvd_mul_left
    (by rwa [Nat.mul_sub, hpow, mul_one]))
  have plus : ¬ r ∣ 2 ^ b + 2 ^ a := fun hd => hplus (hcop.dvd_of_dvd_mul_left
    (by rwa [Nat.mul_add, hpow, mul_one]))
  clear_value z y
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · have he : z = x + (2 ^ b + 2 ^ a) := by omega
    exact plus (Nat.sub_eq_of_eq_add' he ▸ h.dvd')
  · exact minus ((show x - z = 2 ^ b - 2 ^ a by omega) ▸ h.symm.dvd')
  · exact minus ((show z - x = 2 ^ b - 2 ^ a by omega) ▸ h.dvd')
  · have he : x = z + (2 ^ b + 2 ^ a) := by omega
    exact plus (Nat.sub_eq_of_eq_add' he ▸ h.symm.dvd')

/-- Every summand vanishes separately, for any phase and any subfamily of the coset. -/
theorem off_diag_majorana_bilinear_zero {m r a b x₀ : ℕ} (hr : Odd r) (hf : TwoBitFree r m)
    (hab : a < b) (hb : b < m) (C : Finset ℕ)
    (hc : ∀ x ∈ C, x < 2 ^ m ∧ x ≡ x₀ [MOD r]) (phase : ℕ → ℂ) :
    (∑ x ∈ C, if ((x ^^^ 2 ^ a) ^^^ 2 ^ b) ∈ C then phase x else 0) = 0 := by
  apply sum_eq_zero
  intro x hx
  obtain ⟨hbound, hres⟩ := hc x hx
  exact ite_eq_right fun hy => no_two_bit_collision_mod_free hr hf hab hb hbound
    (hres.trans (hc _ hy).2.symm)

private theorem squared_place_value (n : ℕ) : ((2 : ℚ) ^ n) ^ 2 = 4 ^ n := by
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num

/-- Exact squared place-value sum for one half of the symmetric bias envelope. -/
theorem geometric_bias_sq_sum_bound (n : ℕ) :
    ∑ a ∈ range n, ((2 : ℚ) ^ a) ^ 2 = ((4 : ℚ) ^ n - 1) / 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih, squared_place_value, pow_succ]
    ring

/-- At width `2 * n`, the scaled squared-bias estimate gives the magic floor. -/
theorem fermionic_magic_nonresonant_floor {n : ℕ} (hn : 1 ≤ n) {M : ℚ}
    (hM : (2 : ℚ) ^ n ≤ M) (b : Fin (2 * n) → ℚ)
    (henergy : ∑ a, (M * b a) ^ 2 ≤ 2 * ((4 : ℚ) ^ n - 1) / 3) :
    1 - (∑ a, b a ^ 2) / (2 * (n : ℚ)) ≥ 1 - 1 / (3 * (n : ℚ)) := by
  have hpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hscale : (4 : ℚ) ^ n ≤ M ^ 2 := calc
    (4 : ℚ) ^ n = ((2 : ℚ) ^ n) ^ 2 := (squared_place_value n).symm
    _ ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hM 2
  simp only [mul_pow, ← mul_sum] at henergy
  have hb : ∑ a, b a ^ 2 ≤ 2 / 3 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
    linarith
  have hnpos : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  apply sub_le_sub_left
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith [mul_le_mul_of_nonneg_right hb hnpos.le]

/-- The excitation inequality bounds fidelity in terms of the covariance sum. -/
theorem fermionic_fidelity_covariance_upper_bound {m s F : ℝ} (hm : 0 < m)
    (h : (m - s) / 2 ≤ m * (1 - F)) : F ≤ (1 + s / m) / 2 := by
  apply (le_div_iff₀ (by norm_num)).2
  apply (le_of_mul_le_mul_right · hm)
  rw [add_mul, div_mul_cancel₀ _ hm.ne']
  linarith

/-- Zero covariance bounds the fidelity by one half. -/
theorem fermionic_fidelity_zero_covariance {m F : ℝ} (hm : 0 < m)
    (h : m / 2 ≤ m * (1 - F)) : F ≤ 1 / 2 := by
  simpa using fermionic_fidelity_covariance_upper_bound (s := 0) hm (by simpa using h)

/-- Squaring the projection estimate and bounding its rank gives the fourth-power bound. -/
theorem fermionic_excitation_rank_chain {f trP R t V trRho2 D C : ℝ}
    (hD : 0 ≤ D) (hC : 0 < C) (hf : f ^ 2 ≤ trP) (hP : trP ^ 2 ≤ R * trRho2)
    (hR : R ≤ t * V) (hpurity : trRho2 = D / C) : f ^ 4 ≤ t * (V / C) * D := by
  subst trRho2
  calc
    f ^ 4 = (f ^ 2) ^ 2 := by ring
    _ ≤ trP ^ 2 := pow_le_pow_left₀ (sq_nonneg f) hf 2
    _ ≤ R * (D / C) := hP
    _ ≤ (t * V) * (D / C) := mul_le_mul_of_nonneg_right hR (div_nonneg hD hC.le)
    _ = t * (V / C) * D := by ring

/-- The two BCS phases combine to the constant amplitude at every Hamming weight. -/
theorem fermat_bcs_rank_two_identity (w : ℕ) :
    ((1 - Complex.I) / 2) * ((-1 : ℂ) ^ (w * (w - 1) / 2) * Complex.I ^ w) +
    ((1 + Complex.I) / 2) * ((-1 : ℂ) ^ (w * (w - 1) / 2) * (-Complex.I) ^ w) = 1 := by
  induction w using Nat.stepInduction 4 with
  | base w hw =>
    interval_cases w <;> norm_num [Complex.ext_iff, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, pow_succ]
  | step w ih =>
    have hcount : (w + 4) * (w + 4 - 1) = w * (w - 1) + 2 * (2 * (2 * w + 3)) := by
      cases w with
      | zero => decide
      | succ w =>
        rw [show w.succ + 4 - 1 = w + 4 by omega, Nat.succ_sub_one]
        ring
    have hneg : (-Complex.I) ^ 4 = 1 :=
      ((show Even 4 from ⟨2, rfl⟩).neg_pow Complex.I).trans Complex.I_pow_four
    rw [hcount, Nat.add_mul_div_left _ _ (by decide), pow_add, pow_mul (-1 : ℂ) 2,
      pow_add Complex.I, pow_add (-Complex.I), Complex.I_pow_four, hneg]
    simpa using ih 0 (by decide)

/-- The all-legs AND tensor contracted against its two input rows and its output row. -/
noncomputable def andTensor (a b c d e f : ℂ) : ℂ := (a + b) * (c + d) * e + b * d * (f - e)

/-- The degree-six certificate for the three odd entries of the transformed AND tensor. -/
theorem holographic_and_nullstellensatz_identity (a b c d : ℂ) :
    (a * d - b * c) ^ 3 =
      (-2 * a * c ^ 2 - 2 * a * c * d - a * d ^ 2 - 2 * b * c ^ 2 +
        3 * b * c * d + b * d ^ 2) * andTensor a b a b c d +
      (2 * a * c ^ 2 + a * d ^ 2 + 4 * b * c ^ 2 - 3 * b * c * d) * andTensor a b c d a b -
      b ^ 3 * andTensor c d c d c d := by
  unfold andTensor
  ring

/-- An invertible common basis cannot annihilate all odd AND entries. -/
theorem holographic_and_no_odd_parity (a b c d : ℂ) (h : a * d - b * c ≠ 0) :
    ¬ (andTensor a b a b c d = 0 ∧ andTensor a b c d a b = 0 ∧ andTensor c d c d c d = 0) := by
  rintro ⟨h₁, h₂, h₃⟩
  exact pow_ne_zero 3 h (by simpa [h₁, h₂, h₃] using holographic_and_nullstellensatz_identity a b c d)

private theorem swapped_det_ne_zero {a b c d : ℂ} (h : a * d - b * c ≠ 0) :
    c * b - d * a ≠ 0 := by
  intro he
  apply h
  linear_combination -he

/-- Exchanging the two rows gives the obstruction for the even AND entries. -/
theorem holographic_and_no_even_parity (a b c d : ℂ) (h : a * d - b * c ≠ 0) :
    ¬ (andTensor c d c d a b = 0 ∧ andTensor c d a b c d = 0 ∧ andTensor a b a b a b = 0) :=
  holographic_and_no_odd_parity c d a b (swapped_det_ne_zero h)

/-- Five-leg full-adder contraction, grouped by the Hamming weight of the three inputs. -/
noncomputable def fullAdderTensor (u v w s c : ℂ × ℂ) : ℂ :=
  u.1 * v.1 * w.1 * s.1 * c.1 +
  (u.2 * v.1 * w.1 + u.1 * v.2 * w.1 + u.1 * v.1 * w.2) * s.2 * c.1 +
  (u.2 * v.2 * w.1 + u.2 * v.1 * w.2 + u.1 * v.2 * w.2) * s.1 * c.2 +
  u.2 * v.2 * w.2 * s.2 * c.2

/-- Four parity vanishings and the four-leg face identity required of a full-adder matchgate. -/
def fullAdderMatchgateNec (u v : ℂ × ℂ) : Prop :=
  fullAdderTensor v u u v v = 0 ∧ fullAdderTensor v u v v u = 0 ∧
  fullAdderTensor v v u u v = 0 ∧ fullAdderTensor v v v u u = 0 ∧
  fullAdderTensor u u u u u * fullAdderTensor v v v v u =
    fullAdderTensor v v u u u * fullAdderTensor u u v v u

private theorem full_adder_even_impossible {a b c d : ℂ} (h : a * d - b * c ≠ 0) :
    ¬ fullAdderMatchgateNec (a, b) (c, d) := by
  rintro ⟨h₁, h₂, h₃, h₄, hface⟩
  dsimp only [fullAdderTensor] at h₁ h₂ h₃ h₄ hface
  -- Contract the last four legs against two alternating forms.
  have hcontract : (a * d - b * c) ^ 2 * (c + d) = 0 := by
    linear_combination -h₁ + h₂ + h₃ - h₄
  have hcd := (mul_eq_zero.mp hcontract).resolve_left (pow_ne_zero 2 h)
  have hd : d = -c := by linear_combination hcd
  subst d
  have hrow : c * (a + b) ≠ 0 := by
    intro he
    apply h
    linear_combination -he
  have hc : c ≠ 0 := left_ne_zero_of_mul hrow
  have hentry : (a - b) * (c ^ 2 * (c * (a + b))) = 0 := by linear_combination h₄
  have hab : a = b := sub_eq_zero.mp
    ((mul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero 2 hc) hrow)).mp hentry)
  subst b
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hrow
  have hquad : (64 : ℂ) * a ^ 6 * c ^ 4 = 0 := by linear_combination hface
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 ha)) (pow_ne_zero 4 hc)) hquad

/-- Neither row ordering satisfies the full-adder matchgate conditions. -/
theorem holographic_full_adder_no_matchgate (a b c d : ℂ) (h : a * d - b * c ≠ 0) :
    ¬ (fullAdderMatchgateNec (a, b) (c, d) ∨ fullAdderMatchgateNec (c, d) (a, b)) :=
  not_or.mpr ⟨full_adder_even_impossible h, full_adder_even_impossible (swapped_det_ne_zero h)⟩

/-- Two squared norms with positive sum give a strictly negative affine pairing. -/
theorem holographic_and_affine_orthogonality_obstruction {uSq vSq : ℝ}
    (hu : 0 ≤ uSq) (hv : 0 ≤ vSq) (h : 0 < uSq + vSq) : -uSq - 2 * vSq < 0 := by
  rcases hu.eq_or_lt with he | hpos
  · subst uSq
    linarith
  · linarith only [hpos, hv]

/-- In any real inner product space, the transformed output directions have negative pairing. -/
theorem holographic_and_affine_inner_lt_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U V : E} (huv : ⟪U, V⟫_ℝ = 0) (hne : U ≠ 0 ∨ V ≠ 0) :
    ⟪U - V, -U + (2 : ℝ) • V⟫_ℝ < 0 := by
  have hvu : ⟪V, U⟫_ℝ = 0 := (real_inner_comm U V).trans huv
  have hpos : 0 < ⟪U, U⟫_ℝ + ⟪V, V⟫_ℝ := hne.elim
    (fun h => add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr h) real_inner_self_nonneg)
    (fun h => add_pos_of_nonneg_of_pos real_inner_self_nonneg (real_inner_self_pos.mpr h))
  calc
    _ = -⟪U, U⟫_ℝ - 2 * ⟪V, V⟫_ℝ := by
      simp only [inner_sub_left, inner_add_right, inner_neg_right, real_inner_smul_right, huv, hvu]
      ring
    _ < 0 := holographic_and_affine_orthogonality_obstruction
      real_inner_self_nonneg real_inner_self_nonneg hpos

/-- Complementary parity projections recover the amplitude pointwise. -/
theorem parity_projection_decomposition {α : Type*} (ψ : α → ℂ) (par : α → Bool) (x : α) :
    (if par x then ψ x else 0) + (if !par x then ψ x else 0) = ψ x := by
  cases par x <;> simp

open private sum_exp_int_div_eq from ShorResearch.ScatteredReadout

/-- The normalized character sum is exactly the indicator of the specified residue class. -/
theorem modular_character_sum_decomposition {r : ℕ} (hr : 1 ≤ r) (x x₀ : ℕ) :
    (1 / (r : ℂ)) * ∑ k ∈ range r,
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (((x : ℤ) - (x₀ : ℤ) : ℤ) : ℂ) / r)) =
      if x ≡ x₀ [MOD r] then 1 else 0 := by
  have hterm (k : ℕ) :
      2 * Real.pi * Complex.I * ((k : ℂ) * (((x : ℤ) - (x₀ : ℤ) : ℤ) : ℂ) / r) =
      2 * Real.pi * Complex.I * ((((x : ℤ) - x₀) * k : ℤ) : ℂ) / r := by
    push_cast
    ring
  simp_rw [hterm]
  have hd : (r : ℤ) ∣ (x : ℤ) - x₀ ↔ x ≡ x₀ [MOD r] :=
    ⟨fun h => (Nat.modEq_of_dvd h).symm, fun h => h.symm.dvd⟩
  simp only [sum_exp_int_div_eq hr, hd]
  split_ifs
  · exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (show r ≠ 0 by omega))
  · exact mul_zero _

/-- A nonzero multiple of the reduced resolvent denominator has degree at least the period. -/
theorem resolvent_pencil_min_degree_ge_r {K : Type*} [Field K] {r : ℕ} (hr : 1 ≤ r)
    {p : K[X]} (hp : p ≠ 0) (hd : (1 - Polynomial.X ^ r) ∣ p) : r ≤ p.natDegree := by
  have hdeg : (1 : K[X]).natDegree < (Polynomial.X ^ r : K[X]).natDegree := by
    simpa using (show 0 < r from hr)
  simpa only [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]
    using Polynomial.natDegree_le_of_dvd hd hp

end ShorResearch
