import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.NumberTheory.GaussSum

/-!
# Universal Hölder hitting bounds and Gauss-sum effective sparsity

The Fourier sums use positive-sign additive characters and unnormalized counting measure.
Only the power means are normalized by the number of nontrivial characters. Effective
sparsity takes spectral powers as input, so its denominator is a fourth moment of amplitudes.
-/

namespace ShorResearch

open Finset

noncomputable section

/-! ## Power means on the nontrivial characters -/

variable {I G : Type*} [AddCommGroup G] [Fintype G]

/-- The arithmetic mean with equal weight on each member of a finite set. -/
def countingMean (s : Finset I) (f : I → ℝ) : ℝ :=
  ∑ i ∈ s, (s.card : ℝ)⁻¹ * f i

/-- The positive-sign Fourier coefficient of a real weight on a finite abelian group. -/
def weightedFourierCoeff (w : G → ℝ) (c : AddChar G ℂ) : ℂ :=
  ∑ x, (w x : ℂ) * c x

/-- The complex additive characters with the trivial character removed. -/
def nontrivialChars (G : Type*) [AddCommGroup G] [Fintype G] : Finset (AddChar G ℂ) := by
  classical
  exact univ.erase 0

private theorem countingMean_le_rpow_mean {s : Finset I} (hs : s.Nonempty)
    (f : I → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    countingMean s f ≤ (countingMean s (fun i => f i ^ p)) ^ (1 / p) := by
  apply Real.arith_mean_le_rpow_mean s _ _ (fun _ _ => by positivity) _ hf hp
  simp [nsmul_eq_mul, hs.card_pos.ne']

private theorem sq_rpow_half (x : ℝ) (hx : 0 ≤ x) (p : ℝ) :
    (x ^ 2) ^ (p / 2) = x ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx]
  ring_nf

/-- For every finite pair of exponents at least one, the product of normalized power means
dominates the sample energy to the power `1 / min p 2` times the target's mean amplitude. -/
theorem holder_hitting_group_lower_bound (w t : G → ℝ) (hw : ∀ x, 0 ≤ w x)
    (mass : ∑ x, w x = 1) (hs : (nontrivialChars G).Nonempty)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (countingMean (nontrivialChars G) (fun c => ‖weightedFourierCoeff w c‖ ^ 2)) ^
        (1 / min p 2) * countingMean (nontrivialChars G) (fun c => ‖weightedFourierCoeff t c‖) ≤
      (countingMean (nontrivialChars G) (fun c => ‖weightedFourierCoeff w c‖ ^ p)) ^ (1 / p) *
        (countingMean (nontrivialChars G) (fun c => ‖weightedFourierCoeff t c‖ ^ q)) ^ (1 / q) := by
  let s := nontrivialChars G
  let x := fun c => ‖weightedFourierCoeff w c‖
  have hmean {f : AddChar G ℂ → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ countingMean s f :=
    sum_nonneg fun i hi => mul_nonneg (by positivity) (hf i hi)
  have hx (c) : 0 ≤ x c := norm_nonneg _
  have hx1 (c) : x c ≤ 1 := calc
    _ ≤ ∑ i, ‖(w i : ℂ) * c i‖ := norm_sum_le _ _
    _ = 1 := by
      simpa [norm_mul, AddChar.norm_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, hw]
        using mass
  apply mul_le_mul _ (countingMean_le_rpow_mean hs _ (fun _ _ => norm_nonneg _) hq)
    (hmean fun _ _ => norm_nonneg _) (Real.rpow_nonneg (hmean fun c _ => Real.rpow_nonneg (hx c) _) _)
  change (countingMean s (fun i => x i ^ 2)) ^ (1 / min p 2) ≤
    (countingMean s (fun i => x i ^ p)) ^ (1 / p)
  rcases le_total p 2 with h | h
  · rw [min_eq_left h]
    apply Real.rpow_le_rpow (hmean fun _ _ => sq_nonneg _) _ (by positivity)
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change x i ^ 2 ≤ x i ^ p
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' (hx i) (hx1 i) (by linarith) h
  · rw [min_eq_right h]
    have H := countingMean_le_rpow_mean hs (fun c => x c ^ 2) (fun _ _ => sq_nonneg _)
      (p := p / 2) (by linarith)
    simp_rw [sq_rpow_half _ (hx _) p] at H
    have H' := Real.rpow_le_rpow (hmean fun _ _ => sq_nonneg _) H (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rwa [← Real.rpow_mul (hmean fun c _ => Real.rpow_nonneg (hx c) _),
      show 1 / (p / 2) * (1 / 2) = 1 / p by ring] at H'

/-- For conjugate exponents with `2 ≤ p`, the target cap converts its second moment
into a lower bound on its `q`-moment, while the sample contributes its full power-mean bound. -/
theorem holder_peak_energy_floor (s : Finset I) (x y : I → ℝ) {p q d : ℝ}
    (hp : 2 ≤ p) (hq : 1 ≤ q) (hdual : 1 / p + 1 / q = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hc : ∀ i ∈ s, y i ≤ d) (hd : 0 < d) :
    (∑ i ∈ s, x i ^ 2) ^ (p / 2) * (∑ i ∈ s, y i ^ 2) ^ (p - 1) ≤
      (s.card : ℝ) ^ (p / 2 - 1) * (d ^ (2 - q)) ^ (p - 1) *
        ((∑ i ∈ s, x i ^ p) * (∑ i ∈ s, y i ^ q) ^ (p - 1)) := by
  have hq' : 0 < q := by linarith
  have hq2 : q ≤ 2 := by
    have h : (1 / 2 : ℝ) ≤ 1 / q := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp]
    linarith [(le_div_iff₀ hq').mp h]
  have hX := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s (f := fun i => x i ^ 2)
    (p := p / 2) (by linarith) (fun _ _ => sq_nonneg _)
  have hX' : (∑ i ∈ s, x i ^ 2) ^ (p / 2) ≤
      (s.card : ℝ) ^ (p / 2 - 1) * ∑ i ∈ s, x i ^ p := by
    convert hX using 2
    exact sum_congr rfl fun i hi => (sq_rpow_half _ (hx i hi) p).symm
  have hY : (∑ i ∈ s, y i ^ 2) ≤ d ^ (2 - q) * ∑ i ∈ s, y i ^ q := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    calc
      y i ^ 2 = y i ^ (2 - q) * y i ^ q := by
        rw [← Real.rpow_add' (hy i hi) (by linarith), sub_add_cancel, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hy i hi) (hc i hi) (by linarith)) (Real.rpow_nonneg (hy i hi) _)
  have hyq : 0 ≤ ∑ i ∈ s, y i ^ q := sum_nonneg fun i hi => Real.rpow_nonneg (hy i hi) _
  have hY' := Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) hY (show 0 ≤ p - 1 by linarith)
  rw [Real.mul_rpow (Real.rpow_nonneg hd.le _) hyq] at hY'
  calc
    _ ≤ _ := mul_le_mul hX' hY' (by positivity)
      (mul_nonneg (by positivity) (sum_nonneg fun i hi => Real.rpow_nonneg (hx i hi) _))
    _ = _ := by ring

/-! ## Parseval, support thresholds, and row moments -/

/-- After removing the trivial character, Parseval subtracts the squared total mass of one. -/
theorem prob_fourier_nontrivial_energy (w : G → ℝ) (hw : ∑ x, w x = 1) :
    ∑ c ∈ nontrivialChars G, ‖weightedFourierCoeff w c‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ x, w x ^ 2 - 1 := by
  classical
  have expand (c : AddChar G ℂ) :
      ((‖weightedFourierCoeff w c‖ ^ 2 : ℝ) : ℂ) =
        ∑ x, ∑ y, ((w x : ℂ) * w y) * c (x - y) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [weightedFourierCoeff, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum,
      sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have total : (∑ c : AddChar G ℂ, ((‖weightedFourierCoeff w c‖ ^ 2 : ℝ) : ℂ)) =
      (Fintype.card G : ℂ) * ∑ x, (w x : ℂ) ^ 2 := by
    simp_rw [expand]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
    simp [mul_ite, sq, mul_comm]
  have total' : (∑ c : AddChar G ℂ, ‖weightedFourierCoeff w c‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ x, w x ^ 2 := by exact_mod_cast total
  have hz : weightedFourierCoeff w (0 : AddChar G ℂ) = 1 := by
    simpa [weightedFourierCoeff, ← Complex.ofReal_sum] using congrArg Complex.ofReal hw
  have h := sum_erase_add (s := univ) (fun c => ‖weightedFourierCoeff w c‖ ^ 2) (mem_univ 0)
  rw [hz, norm_one, one_pow, total'] at h
  exact eq_sub_of_add_eq h

/-- The size of any support of a mass-one weight bounds its nontrivial Fourier energy below. -/
theorem support_fourier_energy_lower_bound (w : G → ℝ) (W : Finset G)
    (hw : ∑ x, w x = 1) (hs : ∀ x ∉ W, w x = 0) :
    (Fintype.card G : ℝ) - W.card ≤ W.card * ∑ c ∈ nontrivialChars G, ‖weightedFourierCoeff w c‖ ^ 2 := by
  classical
  have hW : ∑ x ∈ W, w x = 1 :=
    (sum_subset (subset_univ W) fun x _ h => hs x h).trans hw
  have hsq : (∑ x ∈ W, w x ^ 2) = ∑ x, w x ^ 2 :=
    sum_subset (subset_univ W) fun x _ h => by simp [hs x h]
  have h := sq_sum_le_card_mul_sum_sq (s := W) (f := w)
  rw [hW, one_pow, hsq] at h
  rw [prob_fourier_nontrivial_energy w hw]
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card G) : (0 : ℝ) ≤ _)]

/-- The strict Cauchy–Schwarz cutoff is exactly the complementary support threshold. -/
theorem cauchy_schwarz_cutoff_iff {h m n : ℝ} (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) :
    (h / m - 1) * (h / n - 1) < 1 ↔ h - n < m := by
  constructor <;> intro H
  · field_simp at H
    nlinarith
  · field_simp
    nlinarith [mul_pos hh (show 0 < m - (h - n) by linarith)]

/-- A strict Cauchy–Schwarz certificate forces the two support sizes to sum to more than
the order of the group, for every choice of mass-one weights on the supports. -/
theorem cauchy_schwarz_hitting_necessary (w t : G → ℝ) (W T : Finset G)
    (hw : ∑ x, w x = 1) (ht : ∑ x, t x = 1)
    (sw : ∀ x ∉ W, w x = 0) (st : ∀ x ∉ T, t x = 0)
    (cert : (∑ c ∈ nontrivialChars G, ‖weightedFourierCoeff w c‖ ^ 2) *
      (∑ c ∈ nontrivialChars G, ‖weightedFourierCoeff t c‖ ^ 2) < 1) :
    Fintype.card G < W.card + T.card := by
  have lower (f : G → ℝ) (S : Finset G) (mass : ∑ i, f i = 1) (supp : ∀ i ∉ S, f i = 0) :
      0 < (S.card : ℝ) ∧ (Fintype.card G : ℝ) / S.card - 1 ≤
        ∑ c ∈ nontrivialChars G, ‖weightedFourierCoeff f c‖ ^ 2 := by
    have h := support_fourier_energy_lower_bound f S mass supp
    have hpos : 0 < (S.card : ℝ) := by
      by_contra! hz
      have hz' := le_antisymm hz (Nat.cast_nonneg _)
      rw [hz'] at h
      have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      linarith
    refine ⟨hpos, sub_le_iff_le_add.mpr ((div_le_iff₀ hpos).mpr ?_)⟩
    linarith only [h]
  obtain ⟨hm, hw'⟩ := lower w W hw sw
  obtain ⟨hn, ht'⟩ := lower t T ht st
  have hnG : (T.card : ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_univ T
  have h := (cauchy_schwarz_cutoff_iff (Nat.cast_pos.mpr Fintype.card_pos) hm hn).mp
    ((mul_le_mul hw' ht' (sub_nonneg.mpr ((one_le_div hn).mpr hnG))
      (sum_nonneg fun _ _ => sq_nonneg _)).trans_lt cert)
  exact_mod_cast (sub_lt_iff_lt_add.mp h)

/-- For group order `h > 1`, solving the strict power-mean certificate for support size
gives the threshold for every positive real exponent `r`. -/
theorem holder_support_threshold {h m A r : ℝ} (hh : 1 < h) (hm : 0 < m) (hmh : m < h)
    (hA : 0 < A) (hr : 0 < r)
    (cert : A * ((h / m - 1) / (h - 1)) ^ (1 / r) < 1) :
    h / (1 + (h - 1) / A ^ r) < m := by
  have hH := sub_pos.mpr hh
  have hbase := div_pos (sub_pos.mpr ((one_lt_div hm).mpr hmh)) hH
  have hpow := Real.rpow_lt_rpow (mul_nonneg hA.le (Real.rpow_nonneg hbase.le _)) cert hr
  rw [Real.mul_rpow hA.le (Real.rpow_nonneg hbase.le _), one_div,
    Real.rpow_inv_rpow hbase.le hr.ne', Real.one_rpow] at hpow
  have hAr := Real.rpow_pos_of_pos hA r
  have hbound : h / m - 1 < (h - 1) / A ^ r := by
    rw [lt_div_iff₀ hAr]
    rw [mul_div_assoc', div_lt_iff₀ hH, one_mul] at hpow
    linarith only [hpow]
  apply (div_lt_iff₀ (by positivity)).mpr
  have h := (div_lt_iff₀ hm).mp (sub_lt_iff_lt_add.mp hbound)
  linarith only [h]

/-- The diagonal second-moment bound and the progression constraint force the cubic schedule floor. -/
theorem det_two_thirds_schedule_floor {κ v x : ℝ} (hx : 0 < x) (hv : 0 < v) (hk : 0 ≤ κ)
    (hs : κ < x * v) (hg : 16 * (x ^ 2 * v + x) < 3 * v ^ 2) :
    16 * κ * (κ + 1) < 3 * v ^ 3 := by
  have h := mul_lt_mul_of_pos_right hg hv
  have hh := mul_lt_mul_of_pos_left hs (show 0 < x * v + κ + 1 by positivity)
  nlinarith only [h, hh]

/-- The word and factorization budgets fit strictly inside the shifted diagonal. -/
theorem diagonally_dominant_row_margin {α : Type*} [Preorder α] [Add α] {K j t b w β : α}
    (hdiag : t + b < K + j) (hbudget : w + β ≤ t + b) : w + β < K + j :=
  hbudget.trans_lt hdiag

/-- A row whose mean squared deviation is strictly below the all-zero value has a nonzero entry. -/
theorem row_moment_hitting_criterion {R : ℕ} (hR : 0 < R) (P : ℕ → ℝ) (μ : ℝ)
    (hmoment : (∑ j ∈ range R, (P j - μ) ^ 2) / R < μ ^ 2) :
    ∃ j < R, P j ≠ 0 := by
  by_contra! h
  have hz : (∑ j ∈ range R, (P j - μ) ^ 2) = (R : ℝ) * μ ^ 2 := calc
    _ = ∑ _j ∈ range R, μ ^ 2 := sum_congr rfl fun j hj => by simp [h j (mem_range.mp hj)]
    _ = _ := by simp
  rw [hz, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hR.ne')] at hmoment
  exact lt_irrefl _ hmoment

/-! ## Gauss sums and effective sparsity -/

/-- An enumeration of the nonzero residues by powers of a generator gives the full Gauss sum. -/
theorem primitive_orbit_gauss_sum (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ)
    (e : Fin (p - 1) ≃ {x : ZMod p // x ≠ 0})
    (he : ∀ t, (e t).val = a.val ^ t.val)
    (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) :
    (∑ t : Fin (p - 1), χ a.val ^ t.val * ψ (a.val ^ t.val)) = gaussSum χ ψ := by
  classical
  let F := fun x : ZMod p => χ x * ψ x
  calc
    _ = ∑ t : Fin (p - 1), F (e t).val := by simp [F, he]
    _ = ∑ x : {x : ZMod p // x ≠ 0}, F x.val := e.sum_comp (fun x => F x.val)
    _ = ∑ x : ZMod p, F x := by
      have h := Fintype.sum_subtype_add_sum_subtype (fun x : ZMod p => x ≠ 0) F
      have z (x : {x : ZMod p // ¬ x ≠ 0}) : F x.val = 0 := by
        simp [F, not_ne_iff.mp x.property, MulChar.map_zero]
      simpa only [z, sum_const_zero, add_zero] using h
    _ = _ := rfl

open scoped Classical in
/-- For a nontrivial additive character, the principal multiplicative character has power one
and each nonprincipal multiplicative character has power `p`. -/
theorem gauss_sum_sq_norm_dichotomy (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) :
    ‖gaussSum χ ψ‖ ^ 2 = if χ = 1 then 1 else (p : ℝ) := by
  split_ifs with h
  · subst χ
    simp [gaussSum_one_left hψ]
  · have H := gaussSum_mul_gaussSum_eq_card h (AddChar.IsPrimitive.of_ne_one hψ)
    rw [← star_gaussSum_eq, ZMod.card] at H
    simpa [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_pow]
      using congrArg Complex.re H

/-- Effective sparsity of spectral powers, the square of total power divided by
the sum of the squared powers. -/
def effectiveSparsity {J : Type*} [Fintype J] (w : J → ℝ) : ℝ :=
  (∑ i, w i) ^ 2 / ∑ i, w i ^ 2

/-- One principal line and `n` nonprincipal lines give the prime-orbit effective sparsity
at modulus `n + 2`. -/
theorem primitive_additive_effective_sparsity (n : ℕ) [Fact (n + 2).Prime]
    (ψ : AddChar (ZMod (n + 2)) ℂ) (hψ : ψ ≠ 1)
    (χ : Fin (n + 1) → MulChar (ZMod (n + 2)) ℂ)
    (h0 : χ 0 = 1) (hs : ∀ i : Fin n, χ i.succ ≠ 1) :
    effectiveSparsity (fun i => ‖gaussSum (χ i) ψ‖ ^ 2) =
      ((n : ℝ) + 1) ^ 4 / (1 + n * ((n : ℝ) + 2) ^ 2) := by
  classical
  simp only [effectiveSparsity, Fin.sum_univ_succ, gauss_sum_sq_norm_dichotomy _ _ _ hψ]
  simp [h0, hs]
  congr 1
  ring

/-- The prime-orbit sparsity formula lies in the interval `(z, z + 1]` for `z ≥ 0`. -/
theorem primitive_effective_sparsity_bounds (z : ℝ) (hz : 0 ≤ z) :
    z < (z + 1) ^ 4 / (1 + z * (z + 2) ^ 2) ∧
      (z + 1) ^ 4 / (1 + z * (z + 2) ^ 2) ≤ z + 1 := by
  have hd : 0 < 1 + z * (z + 2) ^ 2 := by positivity
  constructor
  · apply (lt_div_iff₀ hd).2
    nlinarith [sq_nonneg z]
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hz (sq_nonneg (z + 1))]

/-- A sum of products of local functions over coprime moduli factors into the two local sums. -/
theorem crt_product_sum_factorization (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n)
    (u : ZMod m → ℂ) (v : ZMod n → ℂ) :
    (∑ t : ZMod (m * n), u ((ZMod.chineseRemainder h t).1) * v ((ZMod.chineseRemainder h t).2)) =
      (∑ i, u i) * ∑ j, v j := by
  let e := (ZMod.chineseRemainder h).toEquiv
  calc
    _ = ∑ z : ZMod m × ZMod n, u z.1 * v z.2 := e.sum_comp (fun z => u z.1 * v z.2)
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_mul]
      simp_rw [mul_sum]

/-- Effective sparsity is multiplicative for a tensor product of power arrays. -/
theorem tensor_effective_sparsity_mul {J : Type*} [Fintype I] [Fintype J] (w : I → ℝ) (v : J → ℝ) :
    effectiveSparsity (fun z : I × J => w z.1 * v z.2) = effectiveSparsity w * effectiveSparsity v := by
  simp only [effectiveSparsity, Fintype.sum_prod_type, mul_pow, ← mul_sum, ← sum_mul]
  ring

/-- A character of image exponent dividing `m` has period `m` on powers of `a`,
and the order of its value divides both `m` and the order of `a`. -/
theorem bounded_order_char_period_dvd_gcd {M H : Type*} [Monoid M] [Monoid H]
    (χ : M →* H) (a : M) (m : ℕ) (hm : ∀ x, χ x ^ m = 1) :
    (∀ t : ℕ, χ (a ^ (t + m)) = χ (a ^ t)) ∧ orderOf (χ a) ∣ Nat.gcd m (orderOf a) :=
  ⟨fun t => by simp [pow_add, hm],
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hm a)) (orderOf_map_dvd χ a)⟩

/-! ## Reversed polynomials, local powers, and inert Euler exponents -/

open Polynomial

/-- Reflecting a nonzero polynomial about degree `D` puts its first nonzero coefficient
at the degree deficit `b`. -/
theorem projective_reverse_jet_vanishing {K : Type*} [Field K] (f : K[X]) (D b : ℕ)
    (hf : f ≠ 0) (h : f.natDegree + b = D) :
    (∀ j < b, (reflect D f).coeff j = 0) ∧ (reflect D f).coeff b ≠ 0 := by
  constructor
  · intro j hj
    rw [coeff_reflect, revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [coeff_reflect, revAt_le (by omega), show D - b = f.natDegree by omega,
      coeff_natDegree, ne_eq, leadingCoeff_eq_zero]
    exact hf

/-- Over the residues modulo `s`, the formal derivative of every `s`-th power vanishes. -/
theorem frobenius_power_derivative_zero (s : ℕ) (g : (ZMod s)[X]) :
    derivative (g ^ s) = 0 := by simp [derivative_pow]

/-- If both reductions of a polynomial are powers of their respective moduli,
its derivative vanishes modulo their coprime product. -/
theorem crt_frobenius_derivative_zero (p q : ℕ) [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (f : (ZMod (p * q))[X]) (gp : (ZMod p)[X]) (gq : (ZMod q)[X])
    (hp : f.map (ZMod.castHom (dvd_mul_right p q) (ZMod p)) = gp ^ p)
    (hq : f.map (ZMod.castHom (dvd_mul_left q p) (ZMod q)) = gq ^ q) :
    derivative f = 0 := by
  have local_zero {s : ℕ} (π : ZMod (p * q) →+* ZMod s) (g : (ZMod s)[X])
      (h : f.map π = g ^ s) (i : ℕ) : π (f.derivative.coeff i) = 0 := by
    have h' : f.derivative.map π = 0 := by
      rw [← derivative_map, h, frobenius_power_derivative_zero]
    simpa using congrArg (fun P : (ZMod s)[X] => P.coeff i) h'
  ext i
  rw [coeff_zero]
  have hc := ZMod.natCast_zmod_val (f.derivative.coeff i)
  have h₁ := local_zero _ _ hp i
  have h₂ := local_zero _ _ hq i
  rw [← hc, map_natCast] at h₁ h₂
  apply (ZMod.chineseRemainder hpq).injective
  rw [← hc, map_natCast, map_zero]
  exact Prod.ext h₁ h₂

/-- The two factors of the difference of squares absorb `s - 1` and `m` independently. -/
theorem inert_euler_exponent_dvd (s m : ℤ) (k : ℕ) (hm : m ∣ s ^ k + 1) :
    (s - 1) * m ∣ s ^ (2 * k) - 1 := by
  rw [Nat.mul_comm, pow_mul, show (s ^ k) ^ 2 - 1 = (s ^ k - 1) * (s ^ k + 1) by ring]
  exact mul_dvd_mul (sub_one_dvd_pow_sub_one s k) hm

end

end ShorResearch
