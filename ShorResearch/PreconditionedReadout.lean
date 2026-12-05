import ShorResearch.WhiteBoxAlgebraBarriers

/-!
# Preconditioned readout on a prescribed cylinder

The three labelled shifts act on the integer assignment coordinate. Their Fourier
multipliers are real, so the same three-point identity also computes the Fourier
transform of the positive measure used to bound the second moment.
-/

namespace ShorResearch.PreconditionedReadout

open Finset ShorResearch.ReadoutPhaseTransition ShorResearch.ScatteredReadout
open private returnCoeff marginal_signed wave wave_sub bitAverage avg_sum_phase
  norm_bitAverage norm_returnCoeff window_mem tri tri_nonneg aSeq_nonneg from ShorResearch.ReadoutPhaseTransition

private theorem real_three {s : ℝ} (hs : 0 < s) (t a b c : ℝ) :
    (a + t / 2 * (b+c))^2 ≤ (1+t^2/s) * (a^2+s/2*(b^2+c^2)) := by
  field_simp
  nlinarith only [sq_nonneg (s*b-t*a), sq_nonneg (s*c-t*a),
    mul_nonneg hs.le (sq_nonneg (t*(b-c)))]

/-- Weighted Cauchy–Schwarz on the three labelled shifts, for any real amplitude. -/
theorem threeShift_weighted_cauchy_schwarz (t s : ℝ) (hs : 0 < s) (a b c : ℂ) :
    ‖a + (t / 2) • (b + c)‖ ^ 2 ≤
      (1 + t^2 / s) * (‖a‖^2 + (s / 2) * (‖b‖^2 + ‖c‖^2)) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero]
  linarith only [real_three hs t a.re b.re c.re, real_three hs t a.im b.im c.im]

/-- A multiplicative edge potential telescopes on every finite walk, including a walk
through De Bruijn history states that appends one bit at each step. -/
theorem deBruijn_multiplicative_word_bound {σ : Type*} (n : ℕ) (state : ℕ → σ)
    (cost budget : ℕ → ℝ) (potential : σ → ℝ)
    (hc : ∀ j < n, 0 ≤ cost j) (hb : ∀ j < n, 0 ≤ budget j)
    (edge : ∀ j < n, cost j * potential (state j) ≤ budget j * potential (state (j+1))) :
    (∏ j ∈ range n, cost j) * potential (state 0) ≤
      (∏ j ∈ range n, budget j) * potential (state n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun j hj => hc j (by omega)) (fun j hj => hb j (by omega))
      (fun j hj => edge j (by omega))
    rw [prod_range_succ, prod_range_succ]
    calc
      _ = cost n * ((∏ j ∈ range n, cost j) * potential (state 0)) := by ring
      _ ≤ cost n * ((∏ j ∈ range n, budget j) * potential (state n)) :=
        mul_le_mul_of_nonneg_left h (hc n (by omega))
      _ = (∏ j ∈ range n, budget j) * (cost n * potential (state n)) := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (edge n (by omega))
          (prod_nonneg fun j hj => hb j (by have := mem_range.mp hj; omega))

/-- Exact comparison of the two prescribed-mask densities. -/
theorem seven_twentieths_gt_fourteen_fortyfirsts : (14 : ℝ)/41 < 7/20 := by norm_num

/-- Admissible bitwise amplitudes for the two three-point measures. -/
structure ShiftParameters where
  /-- Amplitude in the convolution that recovers the signed likelihood. -/
  t : ℕ → ℝ
  /-- Amplitude in the measure that bounds its squared norm. -/
  s : ℕ → ℝ
  /-- Each recovery amplitude belongs to the half-open unit interval. -/
  tBounds : ∀ j, t j ∈ Set.Ico 0 1
  /-- Each second-moment amplitude belongs to the half-open unit interval. -/
  sBounds : ∀ j, s j ∈ Set.Ico 0 1
  /-- A zero second-moment amplitude corresponds to the identity convolution. -/
  zero : ∀ j, s j = 0 → t j = 0

/-- Normalizing factor of the positive three-point measure. -/
noncomputable def shiftCost (P : ShiftParameters) (j : ℕ) : ℝ := 1 + (P.t j)^2 / P.s j

private theorem cost_nonneg (P : ShiftParameters) (j : ℕ) : 0 ≤ shiftCost P j :=
  add_nonneg zero_le_one (div_nonneg (sq_nonneg _) (P.sBounds j).1)

/-- Real Fourier multiplier for a symmetric three-point shift at bit `j`. -/
noncomputable def shiftSymbol (m j : ℕ) (t : ℝ) (e : ℤ) : ℝ :=
  1 + t * Real.cos (2 * Real.pi * (2:ℝ)^j * e / 2^m)

private theorem symbol_pos (m j : ℕ) {t : ℝ} (ht : t ∈ Set.Ico 0 1) (e : ℤ) :
    0 < shiftSymbol m j t e := by
  unfold shiftSymbol
  linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos
    (2 * Real.pi * 2^j * e / 2^m)) ht.1, ht.2]

/-- The free-bit recovery multiplier at a signed frequency. -/
noncomputable def recoverySymbol (m : ℕ) (F : Finset ℕ) (P : ShiftParameters) (e : ℤ) : ℝ :=
  ∏ j ∈ range m \ F, shiftSymbol m j (P.t j) e

/-- The preconditioned free-bit amplitude `D`. -/
noncomputable def amplitudeEnvelope (m : ℕ) (F : Finset ℕ) (P : ShiftParameters) (e : ℤ) : ℝ :=
  freqCosProd m F e.natAbs / recoverySymbol m F P e

/-- The absolute Fourier transform `E` of the positive assignment measure. -/
noncomputable def measureEnvelope (m : ℕ) (F : Finset ℕ) (P : ShiftParameters) (e : ℤ) : ℝ :=
  freqCosProd m (range m \ F) e.natAbs *
    ∏ j ∈ range m \ F, shiftCost P j * shiftSymbol m j (P.s j) e

/-- Evaluation of a return polynomial on the unwrapped integer assignment coordinate. -/
noncomputable def returnPolynomial (m r : ℕ) (H : Finset ℤ) (c : ℤ → ℂ) (x : ℤ) : ℂ :=
  ∑ h ∈ H, c h * wave m (x * (h*r))

/-- The signed cylinder likelihood ratio minus one, extended to all integer shifts. -/
noncomputable def signedLikelihood (m r : ℕ) (F : Finset ℕ) : ℤ → ℂ :=
  returnPolynomial m r ((returnWindow (2^m) r).erase 0) (returnCoeff m r F)

private theorem wave_nat (m x : ℕ) (e : ℤ) : wave m (x*e) = wave m e ^ x := by
  rw [wave, wave, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Restriction of the signed likelihood to a cylinder assignment gives its relative bias. -/
theorem signedLikelihood_on_assignment {G : Type*} [Group G] [DecidableEq G] (a : G)
    (hr : 0 < orderOf a) {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m)
    {V : Finset ℕ} (hV : V ⊆ F) :
    2^F.card * marginalProb m (shorProb a (2^m)) F V - 1 =
      (signedLikelihood m (orderOf a) F ((∑ j ∈ V, 2^j : ℕ) : ℤ)).re := by
  simpa only [signedLikelihood, returnPolynomial, wave_nat] using marginal_signed a hr F hF hV

private theorem wave_add (m : ℕ) (x y : ℤ) : wave m (x+y) = wave m x * wave m y := by
  rw [wave, wave, wave, ← Complex.exp_add, Int.cast_add]
  congr 1
  ring

private theorem wave_symmetric (m j : ℕ) (e : ℤ) :
    wave m (2^j * e) + wave m (-(2^j * e)) =
      2 * (Real.cos (2 * Real.pi * (2:ℝ)^j * e / 2^m) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.two_cos]
  unfold wave
  push_cast
  congr 2 <;> ring

private theorem character_shift (m j : ℕ) (t : ℝ) (e x : ℤ) (c : ℂ) :
    c * wave m (x*e) + (t/2) • (c * wave m ((x+2^j)*e) + c * wave m ((x-2^j)*e)) =
      (shiftSymbol m j t e : ℂ) * (c * wave m (x*e)) := by
  rw [add_mul, sub_mul, sub_eq_add_neg, wave_add, wave_add, ← mul_assoc, ← mul_assoc,
    ← mul_add, wave_symmetric]
  simp only [Complex.real_smul, shiftSymbol, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- Iterated integration against the positive labelled shifts at the listed bits. -/
noncomputable def shiftIntegral (P : ShiftParameters) : List ℕ → (ℤ → ℝ) → ℤ → ℝ
  | [], f, x => f x
  | j :: js, f, x => shiftCost P j * (shiftIntegral P js f x + P.s j / 2 *
      (shiftIntegral P js f (x+2^j) + shiftIntegral P js f (x-2^j)))

private theorem recover_one (m r j : ℕ) (t : ℝ) (H : Finset ℤ) (c : ℤ → ℂ) (x : ℤ) :
    returnPolynomial m r H (fun h => (shiftSymbol m j t (h*r) : ℂ) * c h) x =
      returnPolynomial m r H c x + (t/2) •
        (returnPolynomial m r H c (x+2^j) + returnPolynomial m r H c (x-2^j)) := by
  simp only [returnPolynomial, ← sum_add_distrib, smul_sum]
  exact sum_congr rfl fun h _ => (mul_assoc ..).trans (character_shift m j t (h*r) x (c h)).symm

private theorem shift_energy (m r : ℕ) (P : ShiftParameters) (H : Finset ℤ)
    (c : ℤ → ℂ) (js : List ℕ) (x : ℤ) :
    ‖returnPolynomial m r H (fun h => ((js.map fun j => shiftSymbol m j (P.t j) (h*r)).prod : ℝ) • c h) x‖^2 ≤
      shiftIntegral P js (fun y => ‖returnPolynomial m r H c y‖^2) x := by
  induction js generalizing x with
  | nil => simp [shiftIntegral]
  | cons j js ih =>
    let f := returnPolynomial m r H (fun h =>
      ((js.map fun i => shiftSymbol m i (P.t i) (h*r)).prod : ℝ) • c h)
    simp only [List.map_cons, List.prod_cons, mul_smul, Complex.real_smul, recover_one]
    change ‖f x + (P.t j / 2) • (f (x+2^j) + f (x-2^j))‖^2 ≤ _
    have hcs : ‖f x + (P.t j / 2) • (f (x+2^j) + f (x-2^j))‖^2 ≤
        shiftCost P j * (‖f x‖^2 + P.s j / 2 * (‖f (x+2^j)‖^2 + ‖f (x-2^j)‖^2)) := by
      rcases (P.sBounds j).1.eq_or_lt with hz | hp
      · simp [shiftCost, P.zero j hz.symm, hz.symm]
      · exact threeShift_weighted_cauchy_schwarz _ _ hp _ _ _
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (add_le_add (ih x) (mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _))
        (by exact div_nonneg (P.sBounds j).1 (by norm_num)))) (cost_nonneg P j))

/-- The return polynomial with the positive recovery multipliers divided out. -/
noncomputable def preconditionedPolynomial (m r : ℕ) (F : Finset ℕ) (P : ShiftParameters) : ℤ → ℂ :=
  returnPolynomial m r ((returnWindow (2^m) r).erase 0)
    (fun h => returnCoeff m r F h / (recoverySymbol m F P (h*r) : ℂ))

private theorem recovery_pos (m : ℕ) (F : Finset ℕ) (P : ShiftParameters) (e : ℤ) :
    0 < recoverySymbol m F P e := prod_pos fun j _ => symbol_pos _ _ (P.tBounds j) _

/-- The physical chi-square is bounded by the squared preconditioned polynomial integrated
against the convolution of the uniform assignment law and all positive three-shift measures. -/
theorem preconditioned_chiSq_le_weighted_integral {G : Type*} [Group G] [DecidableEq G]
    (a : G) (hr : 0 < orderOf a) {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m)
    (P : ShiftParameters) :
    marginalChiSq m (shorProb a (2^m)) F ≤
      (∑ V ∈ F.powerset, shiftIntegral P (range m \ F).toList
        (fun x => ‖preconditionedPolynomial m (orderOf a) F P x‖^2)
        ((∑ j ∈ V, 2^j : ℕ) : ℤ)) / 2^F.card := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [marginalChiSq, mul_sum, sum_mul]
  apply sum_le_sum
  intro V hV
  let r := orderOf a
  let x : ℤ := ((∑ j ∈ V, 2^j : ℕ) : ℤ)
  have h := signedLikelihood_on_assignment a hr F hF (mem_powerset.mp hV)
  have he := shift_energy m r P ((returnWindow (2^m) r).erase 0)
    (fun i => returnCoeff m r F i / (recoverySymbol m F P (i*r) : ℂ)) (range m \ F).toList x
  have cancel (i : ℤ) : ((range m \ F).toList.map
      (fun j => shiftSymbol m j (P.t j) (i*r))).prod •
      (returnCoeff m r F i / (recoverySymbol m F P (i*r) : ℂ)) = returnCoeff m r F i := by
    rw [Finset.prod_map_toList, Complex.real_smul]
    change (recoverySymbol m F P (i*r) : ℂ) * _ = _
    field_simp [ne_of_gt (recovery_pos m F P (i*r))]
  simp only [cancel] at he
  change _ ≤ shiftIntegral _ _ _ x
  refine le_trans (b := (signedLikelihood m r F x).re^2) ?_ (le_trans ?_ he)
  · rw [← h]
    rw [inv_pow]
    apply le_of_eq
    field_simp
  · change _ ≤ ‖signedLikelihood m r F x‖^2
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]
    exact Complex.abs_re_le_norm _

private theorem integral_sum {ι : Type*} (P : ShiftParameters) (js : List ℕ)
    (S : Finset ι) (f : ι → ℤ → ℝ) (x : ℤ) :
    shiftIntegral P js (fun y => ∑ i ∈ S, f i y) x =
      ∑ i ∈ S, shiftIntegral P js (f i) x := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => simp only [shiftIntegral, ih, ← sum_add_distrib, mul_sum]

private theorem integral_character (P : ShiftParameters) (js : List ℕ) (m : ℕ)
    (e : ℤ) (c : ℂ) (x : ℤ) :
    shiftIntegral P js (fun y => (c * wave m (y*e)).re) x =
      (js.map fun j => shiftCost P j * shiftSymbol m j (P.s j) e).prod *
        (c * wave m (x*e)).re := by
  induction js generalizing x with
  | nil => simp [shiftIntegral]
  | cons j js ih =>
    have h := congrArg Complex.re (character_shift m j (P.s j) e x c)
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at h
    simp only [shiftIntegral, ih, List.map_cons, List.prod_cons]
    linear_combination shiftCost P j * (js.map fun k => shiftCost P k * shiftSymbol m k (P.s k) e).prod * h

private theorem polynomial_square (m r : ℕ) (H : Finset ℤ) (c : ℤ → ℂ) (x : ℤ) :
    ‖returnPolynomial m r H c x‖^2 = ∑ i ∈ H, ∑ j ∈ H,
      (c i * (starRingEnd ℂ) (c j) * wave m (x*((i-j)*r))).re := by
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  simp only [returnPolynomial, map_sum, map_mul, sum_mul, mul_sum, Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show x*((i-j)*r) = x*(i*r)-x*(j*r) by ring, wave_sub]
  congr 1
  ring

private theorem integral_gram (m r : ℕ) (F : Finset ℕ) (hF : F ⊆ range m)
    (P : ShiftParameters) (H : Finset ℤ) (c : ℤ → ℂ) :
    (∑ V ∈ F.powerset, shiftIntegral P (range m \ F).toList
      (fun x => ‖returnPolynomial m r H c x‖^2) ((∑ j ∈ V, 2^j : ℕ) : ℤ)) / 2^F.card ≤
      ∑ i ∈ H, ∑ j ∈ H, ‖c i‖ * ‖c j‖ * measureEnvelope m F P ((i-j)*r) := by
  let W (e : ℤ) := ∏ j ∈ range m \ F, shiftCost P j * shiftSymbol m j (P.s j) e
  have hW (e : ℤ) : 0 ≤ W e := prod_nonneg fun j _ =>
    mul_nonneg (cost_nonneg _ _) (symbol_pos _ _ (P.sBounds j) _).le
  have hcomp : range m \ (range m \ F) = F := by
    ext j
    have := @hF j
    simp only [mem_sdiff]; tauto
  have hnorm (e : ℤ) : ‖bitAverage F (wave m e)‖ = freqCosProd m (range m \ F) e.natAbs := by
    simpa only [hcomp] using norm_bitAverage (m := m) (range m \ F) e
  apply (div_le_iff₀ (by positivity)).mpr
  simp only [polynomial_square, integral_sum, integral_character, Finset.prod_map_toList, wave_nat]
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro j _
  let e := (i-j)*(r:ℤ)
  let b := c i * (starRingEnd ℂ) (c j)
  change (∑ V ∈ F.powerset, W e * (b * wave m e ^ (∑ k ∈ V, 2^k : ℕ)).re) ≤ _
  rw [← mul_sum, ← Complex.re_sum, ← mul_sum, avg_sum_phase]
  refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (hW _)).trans_eq ?_
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, hnorm, b, Complex.norm_conj, measureEnvelope, W, e]
  ring

/-- Triangular amplitude on the unwrapped nonzero return window, divided by the
recovery multiplier. The exterior value is zero. -/
noncomputable def returnAmplitude (m r : ℕ) (F : Finset ℕ) (P : ShiftParameters) (h : ℤ) : ℝ :=
  aSeq m r F h / recoverySymbol m F P (h*r)

private theorem envelope_nonneg (m : ℕ) (F : Finset ℕ) (P : ShiftParameters) (e : ℤ) :
    0 ≤ measureEnvelope m F P e :=
  mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_nonneg fun j _ => mul_nonneg (cost_nonneg P j) (symbol_pos _ _ (P.sBounds j) _).le)

private theorem amplitude_nonneg (m : ℕ) (F : Finset ℕ) (P : ShiftParameters) (e : ℤ) :
    0 ≤ amplitudeEnvelope m F P e :=
  div_nonneg (prod_nonneg fun _ _ => abs_nonneg _) (recovery_pos m F P e).le

/-- Finite Young bound with the exact diagonal mass and both signs of each
nonzero unwrapped difference, at exponents `8/5` and `4/3`. -/
theorem preconditioned_chiSq_le_young {G : Type*} [Group G] [DecidableEq G]
    (a : G) (hr : 0 < orderOf a) {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m)
    (P : ShiftParameters) :
    let r := orderOf a
    let H := (returnWindow (2^m) r).erase 0
    let U := (returnWindow (2*2^m) r).erase 0
    let A := returnAmplitude m r F P
    marginalChiSq m (shorProb a (2^m)) F ≤ measureEnvelope m F P 0 * (∑ h ∈ H, A h ^ 2) +
      (∑ h ∈ H, A h ^ (8/5 : ℝ)) ^ (5/4 : ℝ) *
      (∑ u ∈ U, measureEnvelope m F P (u*r) ^ (4/3 : ℝ)) ^ (3/4 : ℝ) := by
  let r := orderOf a
  let H := (returnWindow (2^m) r).erase 0
  let U := returnWindow (2*2^m) r
  let A := returnAmplitude m r F P
  let E := measureEnvelope m F P
  let B (u : ℤ) := if u = 0 then 0 else E (u*r)
  let c (h : ℤ) := returnCoeff m r F h / (recoverySymbol m F P (h*r) : ℂ)
  have hn (i : ℤ) (hi : i ∈ H) : ‖c i‖ = A i := by
    rw [show ‖c i‖ = _ by exact norm_div .., norm_returnCoeff F hi, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (recovery_pos ..)]
    rfl
  have hdiff {i j : ℤ} (hi : i ∈ H) (hj : j ∈ H) : i-j ∈ U := by
    obtain ⟨hi₁,hi₂⟩ := abs_lt.mp (mem_filter.mp (mem_erase.mp hi).2).2
    obtain ⟨hj₁,hj₂⟩ := abs_lt.mp (mem_filter.mp (mem_erase.mp hj).2).2
    apply window_mem hr
    rw [sub_mul, abs_lt]
    push_cast at *
    constructor <;> linarith
  have Hgram := (preconditioned_chiSq_le_weighted_integral a hr F hF P).trans
    (integral_gram m r F hF P H c)
  have pair (i : ℤ) (hi : i ∈ H) (j : ℤ) (hj : j ∈ H) :
      ‖c i‖ * ‖c j‖ * E ((i-j)*r) =
        (if j=i then E 0 * A i^2 else 0) + A i * A j * B (i-j) := by
    rw [hn i hi, hn j hj]
    by_cases h : j=i
    · subst j; simp [B]; ring
    · simp [h, B, sub_ne_zero.mpr (Ne.symm h)]
  have diag : (∑ i ∈ H, ∑ j ∈ H, ‖c i‖ * ‖c j‖ * E ((i-j)*r)) =
      E 0 * (∑ i ∈ H, A i ^ 2) + ∑ i ∈ H, ∑ j ∈ H, A i * A j * B (i-j) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => by
      rw [sum_congr rfl (pair i hi), sum_add_distrib, sum_ite_eq', ite_eq_left hi]
  have hA (i : ℤ) : 0 ≤ A i := div_nonneg (aSeq_nonneg ..) (recovery_pos ..).le
  have hB (u : ℤ) : 0 ≤ B u := by dsimp [B]; split <;> first | rfl | exact envelope_nonneg ..
  have young := WhiteBoxAlgebraBarriers.return_convolution_young_general
    (p := 8/5) (q := 4/3) (by norm_num) (by norm_num) (by norm_num) H U A B hA hB
    (fun _ hi _ hj => hdiff hi hj)
  have hsum : (∑ u ∈ U, B u ^ (4/3 : ℝ)) = ∑ u ∈ U.erase 0, E (u*r) ^ (4/3 : ℝ) := by
    rw [← sum_erase_add _ _ (show (0:ℤ) ∈ U from window_mem hr (by simp))]
    simp only [B, ↓reduceIte, Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0), add_zero]
    exact sum_congr rfl fun u hu => by rw [ite_eq_right (mem_erase.mp hu).1]
  rw [hsum, show (2/(8/5) : ℝ) = 5/4 by norm_num, show (1/(4/3) : ℝ) = 3/4 by norm_num] at young
  exact Hgram.trans (diag.trans_le (add_le_add_right young _))

private theorem symbol_abs (m j : ℕ) (t : ℝ) (e : ℤ) :
    shiftSymbol m j t (e.natAbs : ℤ) = shiftSymbol m j t e := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · rfl
  · simp [shiftSymbol, neg_div]

private theorem amplitude_abs (m : ℕ) (F : Finset ℕ) (P : ShiftParameters) (e : ℤ) :
    amplitudeEnvelope m F P (e.natAbs : ℤ) = amplitudeEnvelope m F P e := by
  simp only [amplitudeEnvelope, recoverySymbol, Int.natAbs_natCast, symbol_abs]

private theorem measure_abs (m : ℕ) (F : Finset ℕ) (P : ShiftParameters) (e : ℤ) :
    measureEnvelope m F P (e.natAbs : ℤ) = measureEnvelope m F P e := by
  simp only [measureEnvelope, Int.natAbs_natCast, symbol_abs]

private theorem measure_period (m : ℕ) (F : Finset ℕ) (P : ShiftParameters) (d : ℕ) :
    measureEnvelope m F P ((2^m+d : ℕ) : ℤ) = measureEnvelope m F P d := by
  have hc (j : ℕ) : |Real.cos (Real.pi * (2^m+d : ℕ) / 2^(m-j))| =
      |Real.cos (Real.pi * d / 2^(m-j))| := by
    have he : (2:ℝ)^m = 2^(m-(m-j)) * 2^(m-j) := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.sub_le _ _)]
    have h : Real.pi * (2^m+d : ℕ) / 2^(m-j) =
        Real.pi*d/2^(m-j) + ((2^(m-(m-j)) : ℕ) : ℝ)*Real.pi := by
      push_cast; rw [he]; field_simp; ring
    rw [h, Real.cos_add_nat_mul_pi, abs_mul]; simp
  have hs (j : ℕ) : shiftSymbol m j (P.s j) ((2^m+d : ℕ) : ℤ) = shiftSymbol m j (P.s j) d := by
    unfold shiftSymbol
    push_cast
    rw [show 2*Real.pi*2^j*(2^m+d)/2^m = 2*Real.pi*2^j*d/2^m + ((2^j : ℕ) : ℝ)*(2*Real.pi)
      by push_cast; field_simp; ring, Real.cos_add_nat_mul_two_pi]
  simp only [measureEnvelope, Int.natAbs_natCast, freqCosProd, hc, hs]

private theorem prior_lifts {ι : Type*} [Fintype ι] (r : ι → ℕ) (μ : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 ≤ μ i) (N : ℕ) (β : ℝ) (hb : 0 ≤ β)
    (prior : ∀ d, 0 < d → d < N → (∑ i, if r i ∣ d then μ i else 0) ≤ β)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ i, μ i * ∑ h ∈ (returnWindow N (r i)).erase 0, f (h*(r i:ℤ)).natAbs) ≤
      2 * β * ∑ d ∈ range N, f d := by
  classical
  let D := (range N).erase 0
  have single (i : ι) : (∑ h ∈ (returnWindow N (r i)).erase 0, f (h*(r i:ℤ)).natAbs) ≤
      2 * ∑ d ∈ D, if r i ∣ d then f d else 0 := by
    let enc (h : ℤ) := (decide (h < 0), (h*(r i:ℤ)).natAbs)
    let H := (returnWindow N (r i)).erase 0
    let M := D.filter (r i ∣ ·)
    have inj : Function.Injective enc := by
      intro x y he
      have he₁ := congrArg Prod.fst he
      have he₂ := congrArg Prod.snd he
      simp only [enc, Int.natAbs_mul, Int.natAbs_natCast] at he₁ he₂
      have he₃ := Nat.eq_of_mul_eq_mul_right (hr i) he₂
      by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp_all <;> omega
    have sub : H.image enc ⊆ (univ : Finset Bool) ×ˢ M := by
      rintro _ hy
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hy
      obtain ⟨hn, hw⟩ := mem_erase.mp hh
      have hl := (mem_filter.mp hw).2
      rw [← Int.natCast_natAbs] at hl
      apply mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_range.mpr ?_⟩, ?_⟩⟩
      · simp [enc, hn, (hr i).ne']
      · exact_mod_cast hl
      · simp [enc, Int.natAbs_mul]
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun b : Bool × ℕ => f b.2) sub
      (fun b _ _ => hf b.2)
    rw [sum_image inj.injOn, sum_product] at hle
    simpa [enc, M, sum_filter, two_mul] using hle
  calc
    _ ≤ ∑ i, μ i * (2 * ∑ d ∈ D, if r i ∣ d then f d else 0) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (single i) (hm i)
    _ = 2 * ∑ d ∈ D, (∑ i, if r i ∣ d then μ i else 0) * f d := by
      simp only [mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_congr rfl fun i _ => by
        split <;> ring
    _ ≤ 2 * ∑ d ∈ D, β * f d := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_right _ (hf d)
      exact prior d (Nat.pos_of_ne_zero (mem_erase.mp hd).1) (mem_range.mp (mem_erase.mp hd).2)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun d _ _ => hf d)) (by positivity)

private theorem mean_holder {ι : Type*} [Fintype ι] (μ X Y : ι → ℝ)
    (hm : ∀ i, 0 ≤ μ i) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) :
    (∑ i, μ i * (X i ^ (5/8 : ℝ) * Y i ^ (3/8 : ℝ))) ≤
      (∑ i, μ i * X i) ^ (5/8 : ℝ) * (∑ i, μ i * Y i) ^ (3/8 : ℝ) := by
  let f i := (μ i * X i) ^ (5/8 : ℝ)
  let g i := (μ i * Y i) ^ (3/8 : ℝ)
  have hc : Real.HolderConjugate (8/5) (8/3) := Real.holderConjugate_iff.mpr (by norm_num)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ (f := f) (g := g) hc
    (fun i _ => Real.rpow_nonneg (mul_nonneg (hm i) (hX i)) _)
    (fun i _ => Real.rpow_nonneg (mul_nonneg (hm i) (hY i)) _)
  have hfg i : f i * g i = μ i * (X i ^ (5/8 : ℝ) * Y i ^ (3/8 : ℝ)) := by
    dsimp [f,g]
    rw [Real.mul_rpow (hm i) (hX i), Real.mul_rpow (hm i) (hY i), mul_mul_mul_comm,
      ← Real.rpow_add_of_nonneg (hm i) (by norm_num) (by norm_num),
      show (5/8+3/8 : ℝ) = 1 by norm_num, Real.rpow_one]
  simp only [hfg, f, g, ← Real.rpow_mul (mul_nonneg (hm _) (hX _)),
    ← Real.rpow_mul (mul_nonneg (hm _) (hY _))] at h
  norm_num at h
  exact h

/-- Unnormalized Fourier moment over one complete dyadic grid. -/
noncomputable def gridMoment (m : ℕ) (f : ℤ → ℝ) (p : ℝ) : ℝ :=
  ∑ d ∈ range (2^m), f d ^ p

private theorem mean_sqrt {ι : Type*} [Fintype ι] (μ X : ι → ℝ)
    (hm : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hX : ∀ i, 0 ≤ X i) :
    ∑ i, μ i * Real.sqrt (X i) ≤ Real.sqrt (∑ i, μ i * X i) := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg univ (p := 2) (by norm_num) μ
    (fun i => Real.sqrt (X i)) hm (fun _ => Real.sqrt_nonneg _)
  simp only [hs, Real.one_rpow, one_mul, Real.rpow_two, Real.sq_sqrt (hX _)] at h
  simpa only [← one_div, ← Real.sqrt_eq_rpow] using h

private theorem return_le_envelope (m r : ℕ) (F : Finset ℕ) (P : ShiftParameters) {i : ℤ}
    (hi : i ∈ (returnWindow (2^m) r).erase 0) :
    returnAmplitude m r F P i ≤ amplitudeEnvelope m F P (i*r) := by
  unfold returnAmplitude amplitudeEnvelope aSeq
  rw [ite_eq_left hi]
  apply div_le_div_of_nonneg_right _ (recovery_pos ..).le
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (sub_le_self _ (by
    change 0 ≤ ((i*(r:ℤ)).natAbs : ℝ) / (2^m : ℕ)
    positivity))

private theorem sqrt_young {z d a b : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : z ≤ d + a ^ (5/4 : ℝ) * b ^ (3/4 : ℝ)) :
    Real.sqrt z ≤ Real.sqrt d + a ^ (5/8 : ℝ) * b ^ (3/8 : ℝ) := by
  have hx : (a^(5/8:ℝ))^2 = a^(5/4:ℝ) := by rw [← Real.rpow_mul_natCast ha]; norm_num
  have hy : (b^(3/8:ℝ))^2 = b^(3/4:ℝ) := by rw [← Real.rpow_mul_natCast hb]; norm_num
  rw [← hx, ← hy] at h
  apply Real.sqrt_le_iff.mpr ⟨by positivity, h.trans ?_⟩
  nlinarith only [Real.sq_sqrt hd, mul_nonneg (Real.sqrt_nonneg d)
    (mul_nonneg (Real.rpow_nonneg ha (5/8)) (Real.rpow_nonneg hb (3/8)))]

/-- Mean square-root chi-square under the finite divisor prior. Each signed
return costs two lifts, and the doubled difference window costs four. -/
theorem preconditioned_sqrt_chiSq_expectation {ι G : Type*} [Fintype ι] [Group G] [DecidableEq G]
    (a : ι → G) (μ : ι → ℝ) {m : ℕ} (F : Finset ℕ) (P : ShiftParameters) (β : ℝ)
    (hr : ∀ i, 0 < orderOf (a i)) (hm : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    (hb : 0 ≤ β) (hF : F ⊆ range m)
    (prior : ∀ d : ℕ, 0 < d → d < 2*2^m →
      (∑ i, if orderOf (a i) ∣ d then μ i else 0) ≤ β) :
    let D := amplitudeEnvelope m F P
    let E := measureEnvelope m F P
    (∑ i, μ i * Real.sqrt (marginalChiSq m (shorProb (a i) (2^m)) F)) ≤
      Real.sqrt (2*β*E 0*gridMoment m D 2) +
      (2*β*gridMoment m D (8/5))^(5/8 : ℝ) * (4*β*gridMoment m E (4/3))^(3/8 : ℝ) := by
  let r i := orderOf (a i)
  let D := amplitudeEnvelope m F P
  let E := measureEnvelope m F P
  let A (p : ℝ) i := ∑ h ∈ (returnWindow (2^m) (r i)).erase 0,
    returnAmplitude m (r i) F P h ^ p
  let B i := ∑ u ∈ (returnWindow (2*2^m) (r i)).erase 0, E (u*r i) ^ (4/3 : ℝ)
  have ha (i : ι) (h : ℤ) : 0 ≤ returnAmplitude m (r i) F P h :=
    div_nonneg (aSeq_nonneg ..) (recovery_pos ..).le
  have hA (p : ℝ) (i : ι) : 0 ≤ A p i := sum_nonneg fun h _ => Real.rpow_nonneg (ha i h) _
  have hB (i : ι) : 0 ≤ B i := sum_nonneg fun _ _ => Real.rpow_nonneg (envelope_nonneg ..) _
  have hE : 0 ≤ E 0 := envelope_nonneg ..
  have lah (p : ℝ) (hp : 0 ≤ p) : ∑ i, μ i * A p i ≤ 2*β*gridMoment m D p := by
    refine le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun h hh => Real.rpow_le_rpow (ha i h) (return_le_envelope _ _ F P hh) hp)
      (hm i))) ?_
    have h := prior_lifts r μ hr hm (2^m) β hb (fun d hd hd' => prior d hd (by omega))
      (fun n => D n ^ p) (fun _ => Real.rpow_nonneg (amplitude_nonneg ..) _)
    simpa only [D, gridMoment, amplitude_abs] using h
  have lbh : ∑ i, μ i * B i ≤ 4*β*gridMoment m E (4/3) := by
    have h := prior_lifts r μ hr hm (2*2^m) β hb prior (fun n => E n ^ (4/3 : ℝ))
      (fun _ => Real.rpow_nonneg (envelope_nonneg ..) _)
    simp only [E, measure_abs] at h
    refine h.trans_eq ?_
    rw [two_mul (2^m : ℕ), sum_range_add]
    simp only [measure_period, gridMoment, E]
    ring
  have point (i : ι) : Real.sqrt (marginalChiSq m (shorProb (a i) (2^m)) F) ≤
      Real.sqrt (E 0 * A 2 i) + A (8/5) i ^ (5/8 : ℝ) * B i ^ (3/8 : ℝ) := by
    apply sqrt_young (mul_nonneg hE (hA 2 i)) (hA _ _) (hB _)
    simpa only [A, Real.rpow_two, B, E, r] using preconditioned_chiSq_le_young (a i) (hr i) F hF P
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i) (hm i)).trans ?_
  simp only [mul_add, sum_add_distrib]
  apply add_le_add
  · refine (mean_sqrt μ _ hm hs (fun i => mul_nonneg hE (hA 2 i))).trans (Real.sqrt_le_sqrt ?_)
    simp only [mul_left_comm (μ _) (E 0), ← mul_sum]
    calc
      E 0 * _ ≤ E 0 * _ := mul_le_mul_of_nonneg_left (lah 2 (by norm_num)) hE
      _ = _ := by ring
  · refine (mean_holder μ (A (8/5)) B hm (hA _) hB).trans ?_
    apply mul_le_mul
    · exact Real.rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (hm i) (hA _ i))
        (lah _ (by norm_num)) (by norm_num)
    · exact Real.rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (hm i) (hB i)) lbh (by norm_num)
    · exact Real.rpow_nonneg (sum_nonneg fun i _ => mul_nonneg (hm i) (hB i)) _
    · exact Real.rpow_nonneg (mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => Real.rpow_nonneg (amplitude_nonneg ..) _)) _

/-! ## Packed transfer certificate

Each hexadecimal numeral lists fixed-width entries with bin zero in the least significant
field. The vector tables store each entry minus one. This lets the field width certify
positivity and an upper bound for every bin.
-/
private def packedEntry (width data i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight data (Nat.mul width i)) (2 ^ width)

private def cosLower (i : ℕ) : ℕ :=
  packedEntry 16 0x6400ad00ea012c016f01a801e402230264029e02de03190359039403d1040f044c048904c605020541057d05ba05f60633066f06ac06e907240761079d07d908160851088d08c909050941097c09b809f30a2e0a6a0aa50ae00b1b0b560b900bcb0c060c400c7a0cb40ced0d280d610d9b0dd50e0d0e470e800eb70ef20f280f620f9b0fd3100b1043107b10b210ea11211158118f11c611fc12321269129f12d5130a1340137513aa13df14141449147d14b114e51519154c157f15b315e51618164b167d16af16e117131744177517a617d7180718381867189718c718f619251954198319b119df1a0c1a3a1a671a941ac11aed1b191b441b6c1b9f1bc21bf11c1f1c481c741c9d1cc71cf01d191d421d6b1d931dbb1de31e0a1e311e581e7e1ea51eca1ef01f161f3a1f5f1f841fa81fcc1fef201220352058207a209c20bd20df2100212021412161218121a021bf21de21fc221a223822552273228f22ac22c822e322ff231a2335234f23692383239c23b523ce23e623fe2416242c2444245b24712487249d24b224c724db24ef25032516252a253c254f256125722584259525a525b525c525d525e425f22601260f261c262a26362643264f265b26662672267c26862690269a26a326ac26b426bc26c426cc26d226d926df26e526ea26ef26f426f826fc2700270327062708270a270c270d270e270f2710 i

private def cosUpper (i : ℕ) : ℕ :=
  packedEntry 16 0x65008e00c900ff013d017701b401ef022d026902a702e30321035d039a03d704150451048d04c905070544058005bc05fa0637067306af06eb0728076507a007dd08190854089108cc09080943097f09ba09f60a310a6c0aa70ae20b1e0b580b930bcd0c070c420c7c0cb70cf10d2a0d640d9d0dd70e110e4a0e830ebd0ef30f2e0f660f9e0fd6100e1045107d10b510ec1123115a119111c811fe1235126b12a112d7130c1342137713ac13e11416144b147f14b314e7151b154e158215b515e8161b164d167f16b116e317151746177717a817d9180a183a186a189918c918f919271956198519b319e11a0f1a3d1a6a1a971ac41af21b1d1b4c1b7c1ba01bd21bf91c231c4c1c761ca01cca1cf31d1c1d441d6d1d951dbd1de51e0c1e331e5a1e811ea71ecc1ef21f171f3c1f611f851fa91fcd1ff120142037205a207b209e20bf20e02101212221422162218221a221c121df21fe221c223922572274229122ad22c922e52300231c23362351236b2385239e23b723d023e82401241824302446245d24732489249e24b324c824dd24f125052518252b253e2550256225742585259625a625b725c725d625e525f426022610261e262b263826442651265c26682673267d26882692269b26a426ad26b626be26c526cd26d426da26e126e626ec26f126f526fa26fe270127052707270a270c270e270f271027102710 i

private def endpointDepth (i : ℕ) : ℕ :=
  packedEntry 16 0x8000700080006000800070008000500080007000800060008000700080004000800070008000600080007000800050008000700080006000800070008000300080007000800060008000700080005000800070008000600080007000800040008000700080006000800070008000500080007000800060008000700080002000800070008000600080007000800050008000700080006000800070008000400080007000800060008000700080005000800070008000600080007000800030008000700080006000800070008000500080007000800060008000700080004000800070008000600080007000800050008000700080006000800070008000100080007000800060008000700080005000800070008000600080007000800040008000700080006000800070008000500080007000800060008000700080003000800070008000600080007000800050008000700080006000800070008000400080007000800060008000700080005000800070008000600080007000800020008000700080006000800070008000500080007000800060008000700080004000800070008000600080007000800050008000700080006000800070008000300080007000800060008000700080005000800070008000600080007000800040008000700080006000800070008000500080007000800060008000700080000 i

private def weightAmp0 (i : ℕ) : ℕ :=
  packedEntry 16 0x7000c0014001d0028003500430052006300740088009b00b100c600dd00f5010e01270141015c0179019601b301d101f10211023102520273029602ba02dd03020327034c0373039903c103e80411043a0464048e04b804e3050f053b0567059505c205ef061e064d067c06ac06db070c073c076e07a007d1080308370867089c08d009030937096b099f09d40a0a0a3f0a740aaa0ae10b170b4d0b850bbc0bf30c2a0c610c9a0cd10d090d420d7a0db40dec0e250e5e0e970ecf0f090f430f7c0fb60fef10281062109c10d6110f1149118311bd11f71231126b12a412de13181351138b13c513fe1437147114ab14e4151d1556159115c816041642167116b216e5171c1752178a17c217f918301867189d18d4190a1940197719ac19e11a171a4d1a811ab41ae91b1d1b501b841bb71bea1c1c1c4f1c811cb31ce51d141d461d761da51dd51e051e331e621e901ebf1eec1f181f461f721f9d1fc91ff4202020492073209d20c520ef2116213f2166218d21b321d921ff22232249226d229122b322d622f8231a233a235a237b239b23ba23d923f624142431244d2469248524a024bb24d424ee2507251f2536254e2564257a259025a525b925cc25e125f2260526162626263826482656266426732681268e269926a626b126ba26c526cd26d726df26e526ed26f426f926ff27022707270a270d270f271027102710 i

private def weightAmp1 (i : ℕ) : ℕ :=
  packedEntry 16 0x8000d00170021002f003e004e006000740088009e00b500ce00e70102011d013b01580176019501b601d701f9021c02400265028a02b002d602fe0327034f037903a303cd03f904240451047d04ab04d8050705360565059505c505f706270659068a06bc06ef07220756078907bc07f008240859088f08c308f9092f0962099a09cf0a050a3b0a710aa70ade0b150b4b0b810bb80bef0c260c5d0c940ccb0d020d390d6f0da60ddd0e140e4a0e810eb80eee0f250f5b0f910fc70ffe10331069109f10d31108113d117211a711db120f1243127712ab12de13121343137713aa13db140d143f147014a114d2150315331563159315c415f116241658167d16b216dd17081732175f178b17b717e2180d18371862188c18b618e019081931195a198219aa19d019f71a1e1a441a6a1a8f1ab41ad91afe1b221b461b6a1b8b1baf1bd01bf11c131c341c541c741c951cb51cd41cf21d111d2f1d4b1d691d861da31dbe1dda1df61e101e2c1e451e601e791e921eaa1ec31edb1ef21f0b1f211f381f4d1f631f781f8d1fa11fb51fc91fdd1ff020032015202720392049205a206b207b208b209a20aa20b920c720d420e220ef20fc210921152121212c21382142214d21572160216a2174217b2183218c2194219b21a121a921af21b421bb21bf21c421c921cc21d121d421d621da21dc21de21e021e221e221e321e321e3 i

private def weightAmp2 (i : ℕ) : ℕ :=
  packedEntry 16 0xb00130020002f00420056006d008500a100bd00dc00fc011e01410166018c01b401dc0205022f025c028a02b702e603170348037a03ac03df04130449047d04b404eb0521055a059105ca0602063c067506af06ea0724075e079907d60810084c088708c108fe0939097509b109eb0a270a610a9d0ad80b130b4d0b890bc00bfc0c360c6e0ca60cdf0d160d4e0d860dbd0df30e2a0e5f0e950eca0eff0f330f670f9a0fcc0fff10301061109210c210f311211150117e11ac11d812061231125d128812b212db1304132d1355137c13a313ca13f01416143a145e148114a514c814e9150b152c154c156c158c15ab15c915e716051624163e165f1680169416b216cd16e216f71711172817401756176e1783179917ae17c317d817ec180018141827183a184b185d186e187f189118a118b118c018d118df18ee18fe190a191919261933193f194d195819641970197d19881992199d19a719b119bb19c519cf19d719e019e919f119fb1a021a0b1a121a1a1a211a281a2f1a361a3d1a431a491a4f1a551a5a1a601a651a6a1a6f1a741a791a7e1a821a861a8a1a8e1a921a961a9a1a9d1aa01aa41aa81aaa1aad1ab01ab31ab61ab91abb1abd1abf1ac21ac31ac61ac81ac91acb1acd1ace1acf1ad01ad21ad41ad41ad61ad71ad71ad91ad91ada1ada1ada1adb1adc1adb1add1adc1add1adc1add1adc1adc1adb1adb i

private def weightAmp3 (i : ℕ) : ℕ :=
  packedEntry 16 0x90010001b002800380049005d0071008900a100bc00d700f40112013101510174019601ba01de0205022c0253027b02a602d102fc03270354038203b103df040f043f046f04a104d205050537056b059e05d30607063c067106a706de0713074a078007b707ef0826085e089608cd0905093c097509ae09e60a1e0a570a8c0ac70aff0b360b6e0ba50bdc0c140c4c0c830cba0cf10d280d5e0d940dcb0e010e370e6c0ea10ed60f0a0f3f0f730fa70fdb100e1040107310a510d61109113a116a119b11cb11fa12291258128712b412e2130f133c1369139513c013ea141614411469149314bd14e4150d1534155d158315a915d015f7161b1644166e168916b216d416f41712173517551776179617b717d517f5181318311850186d188a18a718c418e018fa19161930194a1964197d199619b019c919e019f81a101a261a3e1a531a691a7e1a941aa81abd1ad11ae61af91b0b1b1f1b311b431b551b671b781b891b991baa1bb91bca1bd91be91bf71c061c141c221c301c3d1c4c1c581c651c711c7d1c891c951c9f1caa1cb51cc01ccb1cd51cde1ce81cf21cfb1d041d0d1d151d1d1d251d2e1d361d3c1d441d4b1d511d581d5f1d651d6b1d701d771d7b1d811d861d8a1d8f1d941d981d9b1d9f1da41da71daa1dad1db11db31db61db81dbb1dbd1dbe1dc01dc21dc21dc51dc51dc61dc71dc81dc71dc81dc71dc7 i

private def weightAmp4 (_ : ℕ) : ℕ := 10000

private def edgeAmp (i : ℕ) : ℕ :=
  packedEntry 16 0x4e204e204e204e2021ec21ec1ae71dd15b1c5b1c5b1c5b1c271d271d1aed1dd64f4c4f4c4f4c4f4c221222121b051df366ff66ff66ff66ff272127211af21dda4e494e494e494e4921fe21fe1af51de15bf15bf15bf15bf1278227821b2f1e1f5036503650365036227622761b551e4b76ec76ec76ec76ec2d9c2d9c1f332291 i

private def vectorAmp : ℕ → ℕ
  | 0 => 0x5e035e125dfe5de55dd45dc35dad5d9d5d7e5d625d3f5d225cf15cd25ca15c835c425c1a5bdf5bb25b645b315ae15aae5a4b5a1559bb597e590e58d0586d582557a9575f56ea569f561655c3554754f454605407537d5324527f5222518f5130507f501c4f7b4f164e604df94d544ceb4c274bb94b0b4a9b49d8496548bb4845476946fa464645cf44f9447c43be4345426f41f8413d40bf3fe63f683ea93e2e3d513cd73c1b3b9e3acc3a503997391c384437c9371836a135d6355f34b1344033703302325931e9312e30c530252fbb2f042ea52e132db32d0b2cb32c2e2bda2b3e2af02a7d2a2f29b2296f290928cf2860282d27e327b7276e274d2721270f
  | 1 => 0x684268506838681b680c67f867e167cc67aa678f67646747671066f066ba66966653662565e565b1655e652664cf6495642e63ee6389634662ce6285621b61c7613f60ec606b60145f805f1f5e925e345d935d2c5c915c275b765b045a6359ef593058b65803578856bd564355875507542f53a752e3525c517f50f350304f9c4ea74e1c4d494cb44bc24b284a4c49b548bf4828474e46af45b5451344374399429941fe411c407d3f883eec3e0c3d6e3c733bd53b013a66397838da380b3774367f35ef3523349133b43329326531db310530812fd32f4f2e8b2e142d732d042c4f2be22b542aee2a5929ff2985293728b42872281527dc2785275b2726270f
  | 2 => 0x4e514e574e494e3d4e2d4e244e124e094dec4ddf4dbd4db04d834d744d494d384cff4ceb4cb64c9c4c574c3d4bf74bdc4b884b6c4b1c4afd4a9c4a7c4a284a004994496c490b48e6486a483f47d547aa472846fb4688465b45cc4597451e44ed44594423439f436b42d1429b421041dc413840fe406d40343f8f3f533ec63e893dd13d993d073cca3c163bd63b3a3afe3a4b3a0e39773937387e383d37a7376936ae367035da359a34ed34b0341633d6332532e63258321a3175313730ae30752fc82f902f062ecb2e342dfd2d7c2d462cb12c7e2c0b2bd82b4c2b1d2ab42a892a0829dd2980295928ed28cb2879285a27fe27e227a5278c274e273c2719270f
  | 3 => 0x28d928d928da28da28d928d928d828d828d628d628d328d328d028d028d028d028cc28cc28ca28ca28c628c628c328c328bd28bd28b928b928b428b428b228b228a928a928a528a5289e289e289a289a28932893288f288f2885288528802880287628762870287028672867286128612857285728502850284628462842284228332833282f282f2820282028182818280b280b2804280427f727f727ef27ef27e127e127da27da27ce27ce27c727c727b727b727b127b127a327a3279c279c278c278c27852785277827782770277027612761275b275b274e274e274a274a273a273a27352735272a272a27262726271b271b2719271927132713270f270f
  | 4 => 0x3c133c1c3c0f3c013bfe3bf53bed3be53bdd3bcf3bc63bb73ba93b9b3b8a3b7a3b663b523b403b293b123af93adf3ac63aa83a8d3a713a533a313a1239f139cd39ab3985395f3939391238e838c13898386c383f381137e637b437853756372836f236c1368d365c362535f235bc3587354d351734de34a7346c343333fd33c2337f334a330d32d232923253321631db319b3160312230e330a2306430272fea2fa92f6d2f2e2ef02eb12e752e372dfb2dba2d7c2d422d072ccb2c902c572c1f2bdf2baa2b712b392b012acd2a992a632a2b29fc29cb299b2968293e291028e628b6289028682841281c27fa27d727ba2799278027662751273727272718270f
  | 5 => 0x42a542af429e428c428c42814277426b42614252424442344222421041fb41e841d141b741a0418441694149412a410c40e740c440a0407c4052402b40053fd63fa93f7e3f4c3f1c3eeb3eb83e843e513e1a3de33da93d703d333cf63cbb3c7e3c3e3bfc3bbb3b7a3b333af33aac3a693a1f39d8398f394838f938b13868381b37c7377e372f36e0368d363e35ec359c354834fa34a8345433ff33aa335a330832b13261320b31b83164311430c0306f30192fc82f782f282ed72e852e382deb2d962d4d2d002cb52c692c212bd82b912b452b032ac32a7e2a3c29ff29c3298a294b291328de28a92878284a281a27f427c727a6278127662744272e271a270f
  | 6 => 0x34c034c734bc34b134b134ab34a634a1349a3492348b34823478346f34633459344d343e343334233414340433f433e433cf33be33aa33983381336c335a33403329331232f832e032c532ab328f32773259323c3220320431e231c231a53187316531433123310430de30bf309b307b30553031300c2feb2fc32f9e2f7c2f582f2c2f082ee22ebb2e932e6a2e432e1d2df42dce2da82d802d542d2d2d042cde2cb32c8d2c652c3e2c152bef2bc82b9f2b752b4e2b292b042adc2ab62a922a6e2a422a2029fb29d729b22991296f294c2927290728e828c828a72889286b28522830281527fc27e127c927b1279a27862770275e274d273e272a27202714270f
  | 7 => 0x272f272f272f272f272f272f272f272f272f272f272f272f272e272e272e272e272e272e272e272e272e272e272e272e272d272d272d272d272c272c272c272c272b272b272b272b272b272b272b272b272a272a272a272a2728272827282728272727272727272727262726272627262725272527252725272427242724272427232723272327232721272127212721271f271f271f271f271e271e271e271e271c271c271c271c271b271b271b271b271927192719271927182718271827182716271627162716271427142714271427122712271227122712271227122712271027102710271027102710271027102710271027102710270f270f270f270f
  | 8 => 0x4d894d954d854d724d674d5a4d494d3d4d2c4d174cfd4ce74cca4cb44c8f4c794c504c324c074be54bb44b8e4b554b2e4af14ac94a874a5b4a1549e649a04969491f48e748924859480247c4476c472e46d1468e462a45e84581453b44d2448b441f43d4435f431342a2425341dd418d411540c140453ff13f773f1f3ea73e4e3dc63d723cef3c953c103bb23b283ace3a4a39f0396a390a38843825379a373f36b5365a35d3357534f23496340f33b2332e32d1325331f93177311e30a2304d2fcc2f7a2f002eab2e352de82d732d232cb02c682bff2bb62b4b2b092aab2a6b2a0929ce297a294028f028bd28742847280227dc27a627862755273c271d270f
  | 9 => 0x55ff560c55f855e155d855c855b755a55593557e555d55465526550c54e454c7549c54795449542153eb53bf537f5352531152e052945260521351dc518f514e50f750b7505950134fb24f684f014eb84e4e4e004d8f4d3c4cca4c724bfd4ba34b294acb4a4849e849644906487c481a478e47264696462e459d453144a3443243944328428d421a417e410840663ff23f523ede3e3e3dc43d233ca73c043b8c3ae83a7139cb395038b2383b3795371d367c3604356a34f1345533dc334532d3323531c8313130c130312fc82f362ece2e412ddd2d5f2cf92c782c1d2baa2b552ade2a8b2a2229d52973292f28d328992845281127cd27a2276827472720270f
  | 10 => 0x3feb3ff03fe73fdd3fd53fce3fc13fbb3fac3fa23f8c3f833f6b3f623f453f393f193f0d3ee93ed73eb23ea03e713e5f3e313e1e3de83dd53da03d8b3d543d393cfe3ce33ca13c883c433c263be03bc33b7a3b5c3b0f3af13aa13a7f3a2e3a0d39bd3998393f391d38c638a13846382337c837a03740371a36bd36943637360d35a5357f351e34f43490346433fc33d4336e334532e032b4324d322031ba318f312630fc3099306c300a2fe02f7a2f4d2eea2ebe2e5f2e342dd42da92d4d2d262cc42c9e2c402c172bbf2b992b412b1a2ac62aa22a532a2f29df29bd29752957290b28ed28ae289128512839280027ea27b3279f27752762273d272f2717270f
  | 11 => 0x282828282829282928272827282728272826282628242824282228222821282128202820281e281e281c281c28192819281728172814281428112811280e280e280b280b28082808280328032800280027fc27fc27f927f927f427f427ef27ef27ec27ec27e627e627e127e127dd27dd27d827d827d227d227cd27cd27c827c827c127c127bd27bd27b627b627af27af27aa27aa27a427a4279d279d2796279627902790278a278a27842784277d277d27762776277027702769276927642764275c275c27552755274f274f2748274827422742273b273b2734273427302730272a272a27242724271f271f271b271b271427142714271427142714270f270f
  | 12 => 0x3b423b4b3b3e3b303b2e3b253b1d3b163b0f3b013af73ae93add3acf3abe3aaf3a9d3a893a773a613a4c3a333a1a3a0139e639cb39b03993397439553936391338f338cf38a93884385f3837381137e837bf37943768373c371036e236b436863656362535f235c2358f355d352834f534bf348a3453341d33e733af337b3341330532cf3294325a322131e331a7316d313230f830bc307f304430072fcb2f902f542f192edb2e9f2e652e2a2dee2db32d7a2d3d2d052ccb2c932c592c212beb2bb22b7d2b462b0f2adb2aa92a762a412a0e29e029b129822953292928fc28d428a92883285d2837281327f227cf27b42794277b2762274d273727272718270f
  | 13 => 0x41be41c841b641a541a5419941914185417c416e415f414f413f412e411a410740f140d840c140a5408b406d404e4030400e3fed3fc93fa63f7f3f593f333f063edc3eb03e813e523e243df13dbe3d8d3d583d233cea3cb33c7a3c3f3c043bc93b8c3b4c3b0c3acc3a893a4b3a0539c4397e393938f138ac3863381c37d53789373b36f436a53658360b35bd356d352034d03483343333e23392333f32f132a13250320131ad315c310d30bf306c301c2fce2f7e2f312ee32e962e462dfa2daf2d602d192cce2c842c3c2bf72bb02b6a2b242ae32aa42a622a2329e829ac2975293b290528cf289c286c283f281127eb27c127a0277d27612744272e271a270f
  | 14 => 0x3408340f340433fa33fa33f433f033ea33e433dc33d533cd33c533bc33b033a7339c338e33833373336633573346333633253314330132ef32db32c832b5329d32883271325832413229320f31f531dd31c231a7318b316f31533134311830fa30dc30bc309d307e305c303d301b2ffb2fda2fb72f942f722f502f2c2f0b2ee72ec12e9e2e7a2e542e302e092de32dbe2d992d742d4f2d282d022cdc2cb52c902c6a2c452c1e2bf82bd32bae2b882b612b3e2b182af42acf2aab2a862a632a402a1b29fa29d629b329922972294f292e290f28f028d128b228952878285b28422824280b27f127d827c127aa27932781276c27592749273a272a27202714270f
  | 15 => 0x270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f
  | _ => 0

private def weightLaw0 (_ : ℕ) : ℕ := 10000

private def weightLaw1 (i : ℕ) : ℕ :=
  packedEntry 16 0x1c841c851c861c881c8a1c8c1c8f1c931c971c9b1ca01ca51cab1cb11cb71cbe1cc61cce1cd61cdf1ce91cf21cfc1d071d121d1e1d2a1d361d431d501d5e1d6c1d7b1d8a1d991da91dba1dca1ddb1ded1dff1e121e241e371e4b1e5f1e741e891e9e1eb41eca1ee01ef71f0f1f261f3e1f561f6f1f881fa21fbc1fd71ff2200b20282043205f207b209820b520d220f0210e212d214b216a218a21a921c921e9220a222b224c226d228f22b122d322f62318233b235f238223a623ca23ee24122437245c248124a624cc24f12517253d2564258a25b125d825ff2626264d2674269c26c326eb2713273b2763278b27b427dc2804282d2857287e28aa28d728f82927294d2975299d29c629ef2a172a402a692a922abb2ae32b0d2b352b5e2b872baf2bd82c002c292c512c792ca12cc92cf12d192d412d682d902db72dde2e052e2c2e522e782e9f2ec52eeb2f102f362f5b2f802fa52fc92fee301230353059307c309f30c230e431063128314a316b318c31ad31cd31ed320c322c324c3269328832a632c332e032fd331933353351336c338733a133bb33d533ee3407341f3437344e3465347c349234a834bd34d234e634fa350d3520353235443556356735773587359635a535b435c235cf35dc35e935f43600360b3615361f36283631363a36413649364f3655365b366036653669366c366f36723673367536763676 i

private def weightLaw2 (i : ℕ) : ℕ :=
  packedEntry 16 0xca20ca30ca60ca90cae0cb40cba0cc20ccb0cd50ce00cec0cf90d070d160d260d370d490d5c0d700d860d9d0db40dcc0de60e010e1d0e390e570e760e960eb70eda0efd0f210f460f6c0f940fbc0fe61011103d106a109710c610f71128115a118e11c211f7122e1265129f12d91313134f138c13cb140a144a148c14d015101557159c15e21629167116ba17051751179e17eb183a188918da192c197e19d11a261a7b1ad21b291b821bda1c341c8f1ceb1d481da51e041e631ec31f251f851fe8204c20b02114217a21e0224722af2317238023eb245524c0252c25982605267326e0274f27be282d289e290e298029f02a622ad42b4c2bb92c372cb52d132d9a2e052e782eea2f5f2fd4304930bf313531a932203295330d338233f9346e34e5355c35d1364736bd373237a8381e38933908397e39f13a653adb3b4e3bc03c353ca73d183d8a3dfb3e6c3edc3f4c3fbb402a40974105417241de424942b5431f438843f1445944c04527458c45f0465346b74718477a47da483a489a48f4495349ac4a064a5f4ab54b0d4b634bb74c0b4c5b4cac4cfc4d4a4d984de44e2e4e784ec04f064f4c4f914fd350145054509350d0510c5146517f51b651ec52215253528552b452e25310533b5365538c53b353d753fc541d543d545c5479549554ae54c554dd54f155055515552655345540554a5554555c5562556655685568 i

private def weightLaw3 (i : ℕ) : ℕ :=
  packedEntry 16 0x1c941c951c971c991c9c1c9f1ca31ca71cad1cb21cb91cc01cc71ccf1cd81ce11ceb1cf61d011d0d1d191d261d331d421d511d601d701d801d911da31db51dc81ddb1def1e041e191e2e1e451e5b1e731e8b1ea31ebc1ed61ef01f0b1f261f421f5e1f7b1f981fb61fd41ff42013203320542075209620b820db20fe21232145216b218f21b521db22012227224f2277229f22c822f1231a2344236e239923c423f0241c2448247524a324d024fe252c255b258a25b925e92619264a267b26ab26dd270f2740277227a527d8280b283e287228a628da290e2943297829ac29e22a172a4d2a822ab82aee2b252b5b2b922bc82bff2c362c6f2ca42ce02d1c2d492d892dbc2df32e292e602e982ecf2f072f3e2f752fad2fe4301d3054308b30c230fa31313168319f31d6320d3243327a32b032e7331d3352338833be33f33428345e349234c634fb352e3562359535c935fb362e3660369236c436f537263757378737b737e638153844387338a038ce38fb39283954398039ab39d73a023a2a3a553a7d3aa53acd3af43b1b3b423b683b8d3bb23bd63bfa3c1d3c3f3c613c823ca33cc33ce33d023d213d3e3d5b3d783d943daf3dca3de43dfd3e153e2d3e453e5b3e713e863e9b3eaf3ec23ed53ee63ef73f083f183f273f353f423f4f3f5c3f673f713f7b3f843f8d3f943f9c3fa23fa83fac3fb03fb43fb63fb83fb93fb9 i

private def weightLaw4 (i : ℕ) : ℕ :=
  packedEntry 16 0x1600230037004c0065007e009a00b600d500f401160137015a017d01a101c601ed021302390261028a02b402dd03070333035f038a03b603e30411043f046d049c04cb04fa052b055b058c05bc05ee061f0652068406b606e9071c0751078407b807ec08200855088a08c008f5092a0960099509cc0a020a390a6f0aa70adb0b140b4b0b820bb90bf00c270c5f0c970cce0d060d3e0d760dae0de60e1e0e560e8e0ec70efe0f370f6f0fa70fdf10181051108910c110f91131116911a111d912111249128112b812ef1327135f139613cd1404143c147314aa14e01516154d158415b915ef1625165a169016c516fb17301764179917cf1802183a1872189d18d919071939196a199d19cf1a021a331a651a951ac71af71b281b591b881bb81be81c181c461c741ca31cd01cfe1d2c1d591d851db21ddf1e0b1e361e621e8b1eb71ee11f0a1f341f5e1f861fae1fd720002027204d2074209b20c020e6210b213021542178219c21be21e2220422272248226a228a22aa22cb22ea230a2328234723642382239f23bb23d723f2240e24292443245d2476248f24a824c024d724ef2505251c25312547255c25702584259825aa25bd25cf25e025f226012613262126312640264d265c266926752681268d269926a326ad26b726c126c926d226d926e126e726ed26f326f926fd270227052709270b270e270f271027102710 i

private def edgeLaw (i : ℕ) : ℕ :=
  packedEntry 16 0x2aa62aa62aa62aa6697f697f716c73ab286428642864286454e854e8667b61bf28722872287228725d6e5d6e68aa6715279b279b279b279b4cfd4cfd63915d6c273227322732273260f460f4683d6a4e2729272927292729504b504b62fa5e6827302730273027305a835a83656663dc27282728272827284af84af861d15bc5 i

private def vectorLaw : ℕ → ℕ
  | 0 => 0x264e2651264f264c264e264d264d264e264d264d264f264f265126512652265226542654265726572658265a265b265c265d265f266126622663266626662668266b266c266e26702672267426762678267a267c267f2681268326852688268a268d268f2691269426962698269b269d26a026a226a526a826aa26ad26b026b226b426b626b926bb26be26c026c326c526c726c926cc26ce26d226d426d526d726db26dc26df26e126e426e526e726e926ec26ed26ef26f026f226f426f626f826f926fb26fc26fd26fe270027012702270427052706270727092709270a270b270c270c270c270d270e270e270f270f270f270f2710271127102710270f270f
  | 1 => 0x23e223e723e323df23e223e123e223e423e523e723ea23ec23f023f323f623f923fd24012406240a240f24132418241e2424242924302435243c24432449244f2457245f2466246d2476247d2485248d2496249f24a724b024b924c224cb24d524de24e724f224fb2504250e25182522252c25362540254a2554255f256b2574257e25882592259c25a625b125bb25c425ce25d725e225eb25f7260026092612261d2626262f26382642264a2653265b2664266c2674267c2684268c2694269b26a226a926af26b526bc26c226c826cd26d426d926df26e326e726ec26f026f526f826fb26fe2701270427052709270b270c270d270f270f270f270f270f270f
  | 2 => 0x270f270f270f270f270e270e270e270e270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270e270e270d270d270e270e270e270e270e270e270e270e270e270e270e270e270f270f270f270f270f270f270f270f270e270e270f270f270f270f270e270e270e270e270f270f270f270f270e270e270e270e270e270e270f270f270f270f270e270e270f270f270f270f270f270f270e270e270d270d270e270e270d270d270d270d270d270d270d270d270d270d270c270c270c270c270d270d270e270e270c270c270f270f27112711270f270f
  | 3 => 0x3158315b3155314e314e314a314831453142313c31393133312e31293122311d311731103108310030f830ee30e430db30d130c630bb30b030a53099308d307e307230643055304730383028301830092ffa2fe92fd72fc62fb42fa12f902f7c2f682f542f402f2c2f172f032eed2ed82ec32ead2e952e7e2e682e502e392e212e062def2dd52dbc2da12d872d6b2d522d372d1c2d012ce42cc82cac2c902c732c582c3b2c1d2bff2be12bc42ba62b872b6a2b4a2b2d2b0e2af02ad12ab12a952a732a552a362a1529f729d829b929992979295b293c291c28ff28e128c428a7288428672849282c281227f727d927bf27a6278e2774275e2743272f271b270f
  | 4 => 0x29eb29ed29eb29e829e729e729e529e529e229e229e029df29dd29dd29da29d929d629d629d229d229cd29cd29c729c729c229c229bc29bb29b529b529ae29ae29a829a829a029a029962996298e298e29842985297b297c2972297229672967295d295d2950295029452946293a293a292d292d29202920291329132908290728f828f828eb28eb28dc28dc28cd28cc28be28bd28ae28ae289f289e288e288e287e287e286e286d285e285d284c284c283b283b282b282a281b281a280a280927f727f727e627e527d427d427c327c227b127b027a127a1278e278e277e277e276d276c275e275d274d274c273f273f272f272f2724272427182718270f270f
  | 5 => 0x2937293d293829322933293129302931292f292f292d292e292c292e292c292d292a292d2928292b2927292a292429282923292629212924291e2923291d2920291b29202918291d2914291929112916290d29122909290f2906290b2900290628fd290228f628fc28f228f828ec28f228e528eb28de28e528d828de28d428d928c928d028c228c828b928bf28af28b428a628ab289b28a0289128962885288a2879287e286e287228612866285328582845284a2838283c282b282f281d2821280b280f27fb27ff27eb27ee27da27dd27c827cb27b827ba27a427a6279327962781278227702771275d275d274d274d27392739272a272a271a271a270f270f
  | 6 => 0x29d129d329d129cf29ce29cd29cc29cc29c929c929c629c629c329c329c029c129bc29bd29b829b929b429b429ad29ad29a829a829a229a2299c299c29952995298f298e29872987297e297e29752975296d296c29642963295a295a294f294f2945294429392938292e292e29232922291629152909290928fc28fc28f228f128e228e228d628d528c728c628b728b728a928a9289b289a288c288b287c287b286c286b285c285c284c284c283d283c282c282b281b281b280c280b27fc27fc27ea27ea27d927d927c927c927b927b827a827a6279827982786278627782777276727662759275827492749273c273c272d272c2722272227182718270f270f
  | 7 => 0x3a2f3a323a2b3a223a1f3a1a3a143a103a0639fe39f539ec39e039d939ca39c239b039a63992398639723964394a393d3925391538fa38ea38cd38bc389d3888386938553831381c37f737e037ba37a4377c37623737371e36f336d636aa368d36603643361035f335c035a3356e354f351934fa34c134a034683446340f33ec33ad338d3350332d32ed32c832863262322431fd31bd31943152312b30e830c0307c3054300f2fe62fa12f792f332f082ec32e972e532e292de42db92d732d4a2cff2cd62c912c652c1f2bf52baf2b842b3d2b152ad12aa62a5f2a3729f629d0298a2964292528ff28bf289b285f283d280127e227ad2790275e2744271f270f
  | 8 => 0x27722774277327702770276f276f276f276e276e276f276f276e276e276e276f276e276e276f276f276d276e276e276f276c276e276e276f276c276e276f2770276c276d276e276f276c276d276e276f276b276d276d276f276a276b276c276e2769276a276b276d2768276a276a276c2768276a276a276c276627682769276a27632765276527672760276127622764275c275e276027602759275a275b275c27542755275727572751275227532754274b274b274d274e2746274627472748273f274027402741273a273a273a273b2731273227322733272b272b272b272c2722272327232723271d271d271d271d271527152716271627102710270f270f
  | 9 => 0x259025952591258c258e258c258e258f258f259025922594259525972599259c259d25a025a325a725a725aa25ae25b325b325b725bc25c125c125c725cd25d225d225d825dd25e425e425ea25f025f725f725fe2604260c260b26122619262126202628263026382637263f2646264e264e2657265e26672665266e2677267e267b2684268b26942690269926a026a826a526ad26b526bd26b926c126c926d026cb26d326da26e126de26e526ed26f326ec26f226fa270026fa27002707270d2705270b270f2714270f27142718271c27132717271c271f2718271b271f27222718271a271d271f2718271a271c271d2714271427162717270f2710270f270f
  | 10 => 0x27b827b827b927b927b727b727b727b727b627b627b527b527b427b427b327b327b327b327b227b227b127b127b027b027ae27ae27ad27ad27ab27ab27ab27ab27a727a727a627a627a427a427a327a3279f279f279f279f279a279a279a279a27952795279527952790279027902790278c278c278c278c2787278727862786277e277e277e277e2778277827772777277027702770277027692769276927692761276127612761275a275a275a275a2751275127512751274a274a274a274a2741274127412741273927392739273927302730273027302729272927292729272027202720272027192719271a271a271127112714271427112711270f270f
  | 11 => 0x33ae33b133ac33a433a2339e339b33983392338c3388338133793373336c3366335b3353334b334233343329331d3313330232f632e932dd32ca32bc32af329e328932793269325932423230321e320d31f231de31ca31b7319a31843170315a313a3124310c30f630d330bd30a5308d306a30523036301c2ff82fde2fc42fa82f7d2f632f462f2b2f002ee32ec42ea82e7c2e5e2e402e202df32dd42db42d942d682d482d252d042cd82cb72c962c742c442c202c002bdf2bb02b8e2b6a2b4a2b172af62ad22aae2a812a5f2a3d2a1a29e929c829a6298329552934291328f428c228a4288228632839281c27fc27df27b7279d2781276a27472731271c270f
  | 12 => 0x2c422c452c432c402c3d2c3c2c3a2c3a2c342c332c302c2f2c292c282c232c232c1b2c1a2c142c132c092c082bff2bff2bf12bf12be82be72bd82bd72bce2bcd2bbb2bba2baf2bae2b9a2b992b8d2b8c2b762b752b682b672b502b4e2b402b3e2b262b252b132b122af92af82ae72ae52acb2ac92ab72ab52a992a982a862a842a632a622a4f2a4d2a2e2a2c2a182a1629f529f329df29dd29bc29b929a429a2297f297d2968296629462943292d292b2906290428ef28ed28cb28c928b428b2288d288b2875287428512850283a28382814281227fe27fd27db27d927c627c527a327a1278f278e2770276e275d275d273f273e27302730271b271a270f270f
  | 13 => 0x2d102d162d112d0a2d092d062d042d052cff2cfe2cfb2cfa2cf22cf22ced2cee2ce42ce62cdd2cdf2cd12cd22cc82cca2cb92cba2cb12cb22c9f2ca22c962c972c812c832c762c782c5f2c602c532c552c392c3c2c2c2c2f2c112c142c012c052be52be82bd42bd72bb52bb92ba42ba72b842b872b702b742b4e2b522b3e2b402b142b172b012b032ada2add2ac32ac52a9b2a9d2a832a862a592a5c2a412a442a142a1729fd29ff29d229d429b729b929882989296e2970294129432929292b28f628f828dc28dd28af28b02894289428632864284a284a281a281c2802280227d327d327bb27bb27912790277a277927502750273c273b271d271d270f270f
  | 14 => 0x2be12be32be22bdf2bdd2bdb2bd92bd92bd52bd42bd12bd02bca2bc92bc52bc52bbd2bbd2bb62bb62bad2bac2ba32ba22b962b952b8d2b8d2b7f2b7e2b752b742b632b622b592b582b452b442b392b372b252b232b172b152b012aff2af12af02ad92ad82ac82ac62aaf2aad2a9f2a9d2a842a832a722a702a562a552a452a432a232a232a122a1029f429f229de29dc29be29bd29aa29a729892987297329712951294f293b293a291b29192905290328e028de28cb28c928aa28a8289528932870286f285a28592839283828232821280027fe27ec27eb27cb27c927b827b727972796278527842767276727572757273a273a272d272d27192719270f270f
  | 15 => 0x415f4163415b4152414a4144413d41374127411d4112410740f240e840d340c940ae40a040864077405440424020400f3fe63fd13fad3f983f683f523f2a3f0f3ed73ebd3e903e753e373e193de73dca3d873d663d2e3d0e3cc53ca13c663c433bf43bcf3b8d3b683b143aee3aaa3a833a2a3a0239b8398f3933390738bf3893382937ff37b13785371f36f0369b366e360535d53581354f34e334b1345b342833ba3387332f32fc328e325b320131cc3159312330cc309730282ff32f9a2f672ef02ebd2e642e2e2dc02d8c2d352d002c8e2c5c2c072bd32b672b362ae42ab52a482a1929cb299d293c291128c5289c283f281b27d927b7276e274f2722270f
  | _ => 0

private def weightDiag0 (i : ℕ) : ℕ :=
  packedEntry 16 0x2000300050007000b000f0014001900200027002f00370041004b00560061006e007b0088009700a600b600c700d800eb00fe01110125013a01500167017e019601ae01c701e101fc02170233024f026d028b02a902c802e80309032a034c036e039103b503d903fe0424044a0470049804bf04e80511053b0565059005b905e70612063f066c069a06c706f607260755078507b607e70819084a087d08b008e30917094a097f09b409e90a1e0a550a8b0ac20af80b300b680b9f0bd80c110c490c830cbc0cf50d2f0d690da40dde0e190e540e900ecc0f070f430f7e0fba0ff81033106f10ad10e91126116311a011dd121a1257129712d213141357138a13d114081445148014bd14fa1538157515b215ee162b166816a416e1171d1759179617d3180e1848188418bf18fa1935196f19aa19e41a1f1a581a921acc1b021b3d1b741bab1be31c1b1c511c881cbf1cf61d2b1d5f1d951dc91dfc1e311e641e971ec91efa1f2c1f5d1f8f1fbe1fee201e204d207a20a820d621022130215a218721af21da2203222c2254227b22a322ca22f02316233a235e238223a523c723e9240a242b244a246a248924a624c324e124fc25172532254c2565257d259625ac25c325d925ed260226162628263a264b265d266d267b268b269926a526b326bd26c926d326db26e526ed26f326fb26ff27052709270d270f271027102710 i

private def weightDiag1 (i : ℕ) : ℕ :=
  packedEntry 16 0x2000300050008000d00120018001e0026002f00380043004e005a006800760085009400a500b600c900dc00f00104011b0131014801600179019301ae01c901e50202021f023e025d027d029d02bf02e003030326034a036f039403bb03e00408042f0457048004aa04d404ff05290555058005ad05db060806360665069206c306f207220752078207b207e408160848087a08ac08df09130946097a09ad09e10a160a4a0a7f0ab30ae80b1d0b530b890bbe0bf30c290c5f0c940cca0d000d360d6c0da20dd70e0d0e430e790eae0ee40f1a0f500f860fbb0ff01025105a109010c410f8112e1161119611ca11fe12321265129912ce12ff1336136f139713d113ff142e145c148e14be14ef151e154e157c15ac15db160916381666169316c116ee171b17461772179d17c817f4181e18481872189c18c518ee1917193d1966198c19b219d919ff1a241a4a1a6f1a941ab81adb1aff1b211b431b661b871ba91bc91be91c091c281c491c661c851ca31cc11cdd1cfa1d171d321d4f1d691d841d9d1db71dd01de91e001e181e301e481e5e1e751e8a1e9f1eb51ec91edd1ef11f041f171f291f3c1f4e1f5e1f6f1f801f8f1f9f1fae1fbc1fcb1fd81fe71ff22000200c20162023202e20372041204b2055205e2065206e2075207b20842088208f20942098209e20a220a520aa20ab20af20b020b320b320b420b420b3 i

private def weightDiag2 (i : ℕ) : ℕ :=
  packedEntry 16 0x200040008000c0013001a0024002e003a00460055006500760088009c00b100c700de00f70110012c01480165018301a401c501e60208022c02510277029d02c502ee03160341036b039703c303f1041e044d047c04ab04db050c053e056f05a205d40606063a066e06a306d7070b0740077407aa07df0815084a088108b408eb09210956098b09c009f50a2a0a600a940ac90afd0b320b660b990bce0c010c340c670c990ccb0cfd0d2e0d5f0d900dc10df10e200e4f0e7e0eab0eda0f080f340f610f8d0fb70fe2100d10371060108910b110da11021129114f1174119a11c011e31207122b124d126f129112b412d412f41314133613531376139a13b013d113ee1405141c14381451146c1484149e14b514ce14e514fc1514152a15401555156b1580159315a715ba15cd15e015f216041615162716381649165a166716781687169516a316b216bf16cd16da16e816f41700170d17181722172e17391744174e17581762176b1776177e17881790179917a117a917b117b817c117c817cf17d617dc17e217e817ee17f317f918001805180a180f18141819181d18211826182a182e18311836183a183d184018441846184a184d184f1852185418581859185c185e185f18621864186518671868186a186c186c186e186f187018721871187318731873187418751875187618751876187618761876187618751874 i

private def weightDiag3 (i : ℕ) : ℕ :=
  packedEntry 16 0x200040007000a00100016001d0025002f003a004600520061006f0080009100a300b700cb00e000f7010e0126013f015a0176019201af01cc01ec020c022c024e0270029302b802dc03020327034f0376039f03c703f1041b04460472049e04cb04f705250553058205b105e106100641067106a206d407060737076b079b07cf080208350868089b08ce090209360969099d09d10a050a3a0a6d0aa20ad60b0a0b3e0b710ba60bd90c0d0c400c740ca80cda0d0d0d400d730da50dd80e090e3b0e6d0e9e0ece0eff0f2f0f600f8f0fbe0fed101d104c107a10a810d411021130115b118711b311de12091234125f128812b112db1305132c1358138613a413d113f61418143a145f148314a814cb14ee1510153315541576159815b815d915f91619163816551674169216af16cd16e917051721173d17581773178e17a617c117da17f2180b1823183a185218691880189618ab18c218d718ea190019141928193a194d196019721986199619a919b919cb19da19eb19fb1a0a1a1b1a291a381a461a541a611a6f1a7b1a881a941aa11aad1ab91ac41acf1adb1ae51aef1afa1b041b0d1b161b201b291b311b3a1b421b491b511b591b601b671b6d1b751b7a1b811b871b8b1b921b971b9b1ba01ba41baa1bae1bb11bb51bb91bbb1bbf1bc11bc41bc71bc81bcb1bcd1bcd1bd01bd01bd21bd21bd31bd31bd41bd31bd2 i

private def weightDiag4 (_ : ℕ) : ℕ := 10000

private def edgeDiag (i : ℕ) : ℕ :=
  packedEntry 16 0x4e204e204e204e2029f829f82bfd282c5623562356235623271527152bff282e4e384e384e384e3829ff29ff2c0528335b825b825b825b82271527152c00282f4e204e204e204e2029f829f82bfd282c5627562756275627271627162c00282f4e414e414e414e412a042a042c0a283863446344634463442acc2acc2fde2bb8 i

private def vectorDiag : ℕ → ℕ
  | 0 => 0x4c754c834c6b4c564c4a4c3c4c2a4c1a4bff4be94bca4bb14b8b4b724b464b2c4af84ad54aa24a784a394a0d49c8499d4951492048d448a04849481447c44784472346e54686464545d74591452e44e94476442a43bb437142f742a3423241e14160410a408940363fb13f5d3edd3e863dfb3da33d1b3cc23c343bd83b5a3afc3a633a0a398339283896383537ac374f36c0366635e1358434f4349a341833bf333032d9325e32053184312e30b730632fe22f8e2f202ed22e5d2e102da52d5f2ceb2ca92c492c032ba42b662b0f2ad32a762a4229fa29c82979294c290d28e3289d28792847282727f727dd27b5279f27762766274f2742272827222714270f
  | 1 => 0x57165725570956ee56e156cd56ba56a5568a566d564a562d560255e255b2558f5554552954ef54be5476543e53f253ba5363532752cf528c522c51e9518d513a50cf507d500c4fb94f3e4ee44e724e154d904d2f4cac4c4c4bbb4b524aca4a5d49c7495948be485047b4474146a84633458f4514447243f8434e42d2423541b740fe40853fdd3f5d3eab3e293d7a3cfc3c4e3bcc3b263aa339f0396f38cb384d379a371d367f3601355d34e5344933cf332c32b5322531b2311c30ac30242fbb2f272ec42e462de32d632d092c972c402bc72b772b172acb2a662a2329cf29932938290228be288c284f282627f327d327a0278527632750273227262715270f
  | 2 => 0x3c193c1e3c143c083bfe3bf53be93be53bcd3bc53baf3ba73b863b7b3b5e3b553b2d3b223afb3aec3abc3aac3a7a3a6b3a2d3a1d39e439d43991397f3944392a38e238ca38843870381e380437bb37a3374f373336e436cc366d365035fe35e235823565350834ee348b3470341333f6338f3370331132f6328f3271321731f93188316a310f30f13086306830072fec2f812f652f0d2eee2e862e6a2e112df42d8d2d712d1f2d012ca62c8c2c392c1f2bc22ba92b5d2b462af32adb2a972a832a2d2a1929db29c5297e296c2932291f28e128d328a0288f285b284c2825281a27e527dc27bc27b0278e2786276d27672749274527352731271d271a2710270f
  | 3 => 0x272827282729272927292729272927292727272727262726272527252726272627252725272527252727272727252725272427242723272327252725272527252723272327222722272227222721272127232723272227222721272127222722271f271f271f271f271e271e27202720271e271e271d271d271e271e27202720271c271c271e271e271d271d271b271b271a271a27192719271927192718271827172717271827182718271827172717271627162717271727162716271627162713271327132713271227122712271227112711271127112710271027112711270f270f270f270f270e270e270f270f270d270d2711271127112711270f270f
  | 4 => 0x37663770375f3751374f3746373f3737372d37203715370736f936eb36da36cc36ba36a63694367c3666364e3633361b360235e735ca35ae358d35703551352d350c34eb34c534a2347c3454342f340933e033b6338c33633339330932e032b432873257322631f931c8319b3168313a310a30db30a73076304430122fe22fae2f7a2f4b2f152ee32eb02e7b2e472e142de22db12d7e2d4c2d192ce92cb72c872c572c262bf52bc62b9a2b6c2b3f2b122ae52ab72a8e2a642a3b2a1129e829c4299b29782952292b290c28ea28c928a82888286d28512835281c280427eb27d427bb27a727942782277527672756274b273d2734272b2724271b27182713270f
  | 5 => 0x3f1a3f253f103efd3efb3eed3ee53ed83ecd3eba3eac3e9a3e873e743e5d3e493e2f3e153dfc3dde3dbe3d9c3d793d573d343d103ce83cc03c953c6d3c423c0f3be33bb23b7d3b4c3b193ae23aae3a763a3e3a0339c8398e3950391038d338943854381237ce378c3747370436bd3678363335eb35a4355c351434ca3484343733eb33a53356330b32bf3274322531dc3193314730fc30ae306330182fcf2f852f3c2ef42eaa2e612e1c2dd82d912d4b2d082cc22c822c412c012bc12b842b492b0b2ad32a992a602a2b29f829c52994295f2932290728da28b2288c28662844281e280027e027c327ad2795277d276b275627482738272d2722271b2713270f
  | 6 => 0x2f132f1a2f0f2f032f052eff2efb2ef72ef12ee92ee52ede2ed62ece2ec72ebe2eb62ead2ea32e972e8b2e7e2e712e652e582e4b2e3c2e2e2e1d2e0f2dff2dec2ddd2dca2db72da62d932d7e2d6d2d592d452d302d1a2d062cf02cda2cc52cad2c972c802c682c522c382c232c0a2bf32bdb2bc32ba92b922b7c2b632b4c2b332b192b002ae62acd2ab62a9a2a812a6a2a522a3b2a232a0a29ef29d929c129aa2992297d2965294e29392923290c28f728e328cc28b928a52891287e286b285a2845283528242810280227f327e227d427c327b727aa279b27922786277927722762275a274f27452743273b2734272f27262724271e271c271627132711270f
  | 7 => 0x270e270e270e270e270f270f270f270f270e270e270e270e270d270d270d270d270e270e270e270e270d270d270d270d270e270e270e270e270d270d270d270d270e270e270e270e270d270d270d270d270d270d270d270d270e270e270e270e270d270d270d270d270d270d270d270d270e270e270e270e270e270e270e270e270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270e270e270e270e270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270d270c270c270c270c270e270e270e270e270d270d270d270d270e270e270e270e270f270f270f270f270f270f270f270f
  | 8 => 0x4372437f436b4359434f4344433643294317430642ed42d742c042ab42894274424e4232420b41e941bf419c41684145410f40e840af40864048401d3fdf3fab3f693f383eed3ebb3e6c3e333de73db03d5f3d223ccd3c903c3c3bf73ba33b613b073ac33a603a1f39bf397c391938d53874382e37c6377e371c36d23671362535bc3574350e34c3345d341033a6335c32fa32b1324a3200319b315330ee30a830462ffe2fa02f592eff2eba2e5f2e1b2dc32d7e2d2e2cef2c9b2c5c2c0c2bd52b842b4e2b072acd2a8b2a592a1729e729a6297e2947291d28e528c02892286f2840282327fd27e227bf27aa278d277b275d2750274027362725271f2714270f
  | 9 => 0x4cd24cdf4cc94cb14ca74c964c874c764c634c494c2c4c164bf84bde4bb84b9b4b6d4b4a4b1b4af34ac04a924a544a2549e749b44971493b48f148bb4870482b47e0479c474246fd46a2465745fc45b0455044fd4497444743dc4384431b42c1425341f8417f412440af40513fd83f783f003e9c3e1c3db73d3b3cd53c5a3bf03b6a3b073a843a1b3995392b38a0383937ba375136ce366235dd357434f2348b340933a3332632bf324531e4316931043090302d2fbf2f602eef2e942e2b2dd62d6a2d182cb52c642c052bbc2b632b1c2ac32a832a3829f829ad29752935290428c2289728612837280b27e827c027a62780276b27522742272d27232715270f
  | 10 => 0x346e3473346b346034593453344b3448343b343634273422340e340733f433ee33d633cf33b533aa338e3384336133573334332a330232f832d132c6329e328c326332533223321731e631d431a3319331633151311b310c30d330c1308a30783040302e2fee2fde2fa22f922f522f402f042ef02eb02e9f2e622e4e2e122dfe2dbb2da82d6c2d582d172d032cc12cb02c722c602c242c0f2bd22bc02b832b712b342b212ae92ad62aa02a902a582a472a112a0129ce29bf298b297c294e29422910290328d828ca289f2894286c2860283a2832280f280427e427db27c027b9279a2794277f27772761275c274a2747273527332728272527192717270f270f
  | 11 => 0x2722272227232723272227222722272227212721271f271f271f271f27202720272027202720272027202720271e271e271e271e271e271e271e271e271e271e271d271d271e271e271d271d271d271d271d271d271c271c271c271c271c271c271c271c271a271a271a271a271a271a271a271a2718271827182718271a271a271727172719271927182718271627162717271727162716271427142714271427132713271327132713271327132713271327132713271327112711271227122710271027102710270f270f270e270e270e270e270e270e270d270d270e270e270c270c270d270d270c270c270e270e270a270a270e270e27132713270f270f
  | 12 => 0x3761376b375a374c37493741373a37323729371d3711370336f736e936d836ca36b636a2369036783663364b3631361935fe35e435c635aa358b356e354f352a350a34e834c2349f34793452342c340633de33b3338933613337330732de32b132843255322531f831c7319a31673139310830d830a43074304330112fe12fad2f792f492f142ee22eaf2e7a2e472e152de22db12d7e2d4c2d192cea2cb72c872c582c282bf72bc72b9a2b6c2b3f2b122ae62ab82a8f2a652a3d2a1329ea29c5299d297a2955292e290f28ed28cb28ab288b287028542838281d280627ec27d627bf27ac27982786277527672756274b273d2734272b2724271b27182713270f
  | 13 => 0x3f143f1f3f0b3ef83ef63ee83ee03ed33ec93eb63ea83e963e853e713e5b3e463e2b3e123df83dda3dbb3d9a3d773d553d303d0c3ce43cbc3c923c6a3c3f3c0c3be13bb03b7b3b493b163ae03aab3a733a3b3a0039c5398c394e390e38d138913851381037cb378a3745370236bc3677363135e935a13559351134c83481343633ea33a43355330a32be3273322431db3191314630fb30af306430182fcf2f862f3c2ef42eab2e612e1d2dd82d922d4b2d0a2cc42c842c422c022bc32b862b4b2b0d2ad52a9b2a622a2d29fa29c7299529622935290a28de28b4288e286728462821280327e327c627ad2795277d276b275627482738272d2722271b2713270f
  | 14 => 0x2f0f2f162f0a2eff2f002efa2ef72ef22eed2ee62ee12eda2ed42ecc2ec52ebc2eb32ea92ea02e942e892e7c2e6f2e632e542e472e392e2b2e1b2e0d2dfd2dea2ddb2dc82db42da42d912d7c2d6a2d572d432d2d2d182d042cee2cd72cc32cab2c962c7f2c672c502c372c222c092bf22bda2bc22ba82b912b7b2b622b4b2b322b182b002ae72ace2ab62a9a2a812a6a2a532a3b2a232a0a29f129da29c229ab2993297e2966294f293a2924290e28f828e528ce28bb28a728932880286c285c2847283828262813280527f527e427d627c627ba27ad279f27932787277a27732766275d275327492743273b2734272f27262724271e271c271627132711270f
  | 15 => 0x270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f270f
  | _ => 0

private def potentialYoung (i : ℕ) : ℕ :=
  packedEntry 32 0x12dee13012dee13012dee13012dee1302a9547e02a9547e0109981d01d741a404943549049435490494354904943549027702ab027702ab01232ae201a60daa02855611028556110285561102855611046455570464555701f0222d03188a1f04c63c2704c63c2704c63c2704c63c270143e8830143e8830098968000d03a5a i

private def budgetYoung (b : ℕ) : ℕ := if b = 0 then 722654 else 6980703

private def potentialDiag (i : ℕ) : ℕ :=
  packedEntry 32 0xa8e83c00a8e83c00a8e83c00a8e83c00abcdcc00abcdcc00b4123200a472bc00bd5b1c00bd5b1c00bd5b1c00bd5b1c00aa7e6500aa7e6500af478c00a0138c00b43c5c00b43c5c00b43c5c00b43c5c00b73aad00b73aad00c00daa00af64a000c001e300c001e300c001e300c001e300a1403700a1403700a5e43500989680 i

private def budgetDiag (b : ℕ) : ℕ := if b = 0 then 112715 else 213416

/-! ## Integer verification of the folded transfer on 128 bins -/

private inductive MomentKind | amp | law | diag deriving DecidableEq

private def fixedDigit (e : ℕ) := e / 4 % 2

private def letter (e : ℕ) : ℕ :=
  if fixedDigit e = 1 then 4 else if e/2%2 = 1 then e/8%2 else if e%2 = 1 then 2 else 3

private def tInt : ℕ → ℕ
  | 1 => 93
  | 2 => 264
  | 3 => 185
  | _ => 0

private def sInt : ℕ → ℕ
  | 1 => 238
  | 2 => 615
  | 3 => 292
  | _ => 0

private def costDen (c : ℕ) := max 1 (1000 * sInt c)
private def costNum (c : ℕ) := costDen c + (tInt c)^2
private def massNum (c : ℕ) := costNum c * (1000 + sInt c)
private def massDen (c : ℕ) := costDen c * 1000

private def weight : MomentKind → ℕ → ℕ → ℕ
  | .amp, 0 => weightAmp0
  | .amp, 1 => weightAmp1
  | .amp, 2 => weightAmp2
  | .amp, 3 => weightAmp3
  | .amp, 4 => weightAmp4
  | .law, 0 => weightLaw0
  | .law, 1 => weightLaw1
  | .law, 2 => weightLaw2
  | .law, 3 => weightLaw3
  | .law, 4 => weightLaw4
  | .diag, 0 => weightDiag0
  | .diag, 1 => weightDiag1
  | .diag, 2 => weightDiag2
  | .diag, 3 => weightDiag3
  | .diag, 4 => weightDiag4
  | _, _ => fun _ => 0

private def vectorData : MomentKind → ℕ → ℕ
  | .amp => vectorAmp
  | .law => vectorLaw
  | .diag => vectorDiag

-- The 32 history states share 16 vector rows. Each nibble selects one row.
private def vec (k : MomentKind) (s i : ℕ) : ℕ :=
  packedEntry 16 (vectorData k (packedEntry 4 0xffffeedcbbbbaa987777665433332210 s)) i + 1

private def edgeFactor : MomentKind → ℕ → ℕ
  | .amp => edgeAmp
  | .law => edgeLaw
  | .diag => edgeDiag

private def low (i : ℕ) : ℤ := if i ≤ 256 then cosLower i else -(cosUpper (512-i) : ℤ)
private def high (i : ℕ) : ℤ := if i ≤ 256 then cosUpper i else -(cosLower (512-i) : ℤ)

private def upperNum (k : MomentKind) (c i : ℕ) : ℤ :=
  if c = 4 then (if k = .law then cosUpper i else 10000)
  else if k = .law then costNum c * (10000000 + (sInt c : ℤ) * high (2*i))
  else 1000 * (cosUpper i : ℤ)

private def lowerDen (k : MomentKind) (c i : ℕ) : ℤ :=
  if c = 4 then 10000 else if k = .law then costDen c * 10000000
  else 10000000 + (tInt c : ℤ) * low (2*i+2)

private def powerNum : MomentKind → ℕ | .amp => 8 | .law => 4 | .diag => 2
private def powerDen : MomentKind → ℕ | .amp => 5 | .law => 3 | .diag => 1

private def rowMassNum (k : MomentKind) (c : ℕ) := if k = .diag then massNum c else 1
private def rowMassDen (k : MomentKind) (c : ℕ) := if k = .diag then massDen c else 1

private def RowCheck (k : MomentKind) (e i : ℕ) : Prop :=
  let c := letter e
  rowMassNum k c * (weight k c i * vec k (e/2) (i/2) +
    weight k c (255-i) * vec k (e/2) (127-i/2)) ≤
      rowMassDen k c * edgeFactor k e * vec k (e%32) i

private instance (k : MomentKind) (e i : ℕ) : Decidable (RowCheck k e i) :=
  inferInstanceAs (Decidable (_ ≤ _))

private def WeightCheck (k : MomentKind) (c i : ℕ) : Prop :=
  let n := upperNum k c i
  let d := lowerDen k c i
  0 ≤ n ∧ 0 < d ∧ n^(powerNum k) * 10000^(powerDen k) ≤
    (weight k c i : ℤ)^(powerDen k) * d^(powerNum k)

private instance (k : MomentKind) (c i : ℕ) : Decidable (WeightCheck k c i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

-- Counting down feeds literal bin indices to the kernel at each successor.
private def checkBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && checkBelow f n

private theorem checkBelow_spec {f : ℕ → Bool} {n i : ℕ}
    (h : checkBelow f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih hr hi
    · exact hl

private theorem row_checked (k : MomentKind) {e i : ℕ} (he : e < 64) (hi : i < 128) :
    RowCheck k e i := by
  have h : checkBelow (fun e => checkBelow (fun i => decide (RowCheck k e i)) 128) 64 = true := by
    cases k <;> decide +kernel
  have row := checkBelow_spec h he
  exact of_decide_eq_true (checkBelow_spec row hi)

private theorem weight_checked (k : MomentKind) {c i : ℕ} (hc : c < 5) (hi : i < 256) :
    WeightCheck k c i := by
  have h : checkBelow (fun c => checkBelow (fun i => decide (WeightCheck k c i)) 256) 5 = true := by
    cases k <;> decide +kernel
  have row := checkBelow_spec h hc
  exact of_decide_eq_true (checkBelow_spec row hi)

private theorem vector_bounds (k : MomentKind) (s i : ℕ) :
    1 ≤ vec k s i ∧ vec k s i ≤ 1000000 := by
  exact ⟨Nat.succ_le_succ (Nat.zero_le _),
    (Nat.succ_le_of_lt (Nat.mod_lt _ (by decide : 0 < 2^16))).trans (by decide)⟩

private def doubled (j : ℕ) : ℕ := if j ≤ 128 then 2*j else 512-2*j

private theorem endpoint_rows : ∀ i : Fin 257, let j := i.val
    j ≠ 0 → j ≠ 256 →
    endpointDepth (doubled j) < endpointDepth j ∧
    2 * (cosLower j : ℤ)^2 ≤ 10000 * (10000 +
      (if j ≤ 128 then (cosLower (doubled j) : ℤ) else -(cosUpper (doubled j) : ℤ))) ∧
    10000 * (10000 + (if j ≤ 128 then (cosUpper (doubled j) : ℤ) else -(cosLower (doubled j) : ℤ)))
      ≤ 2 * (cosUpper j : ℤ)^2 := by decide +kernel

private theorem endpoint_bounds (j : ℕ) (hj : j ≤ 256) :
    (cosLower j : ℝ) ≤ 10000 * Real.cos (Real.pi * j / 512) ∧
      10000 * Real.cos (Real.pi * j / 512) ≤ (cosUpper j : ℝ) := by
  by_cases hz : j = 0
  · subst j
    change (10000 : ℝ) ≤ _ ∧ _ ≤ 10000
    norm_num
  by_cases he : j = 256
  · subst j
    rw [show cosLower 256 = 0 by decide, show cosUpper 256 = 0 by decide]
    rw [show Real.pi * (↑(256 : ℕ) : ℝ) / 512 = Real.pi / 2 by norm_num; ring,
      Real.cos_pi_div_two]
    norm_num
  obtain ⟨hrank, hlo, hhi⟩ := endpoint_rows ⟨j, by omega⟩ hz he
  let x := Real.pi * j / 512
  have hjr : (j : ℝ) ≤ 256 := by exact_mod_cast hj
  have hx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc
    ⟨by dsimp [x]; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) j)],
      by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left hjr Real.pi_pos.le]⟩
  have hdb : doubled j ≤ 256 := by unfold doubled; split <;> omega
  obtain ⟨hl, hu⟩ := endpoint_bounds (doubled j) hdb
  have hdouble := Real.cos_two_mul x
  have hnn : (0 : ℝ) ≤ cosUpper j := by positivity
  by_cases hhalf : j ≤ 128
  · simp only [ite_eq_left hhalf] at hlo hhi
    have hxe : Real.pi * (doubled j : ℝ) / 512 = 2 * x := by simp [doubled, hhalf, x]; ring
    rw [hxe, hdouble] at hl hu
    have h₁ : 2 * (cosLower j : ℝ)^2 ≤ 10000 * (10000 + (cosLower (doubled j) : ℝ)) := by
      exact_mod_cast hlo
    have h₂ : 10000 * (10000 + (cosUpper (doubled j) : ℝ)) ≤ 2 * (cosUpper j : ℝ)^2 := by
      exact_mod_cast hhi
    change _ ≤ 10000 * Real.cos x ∧ 10000 * Real.cos x ≤ _
    constructor <;> nlinarith only [h₁, h₂, hx, hl, hu, hnn]
  · simp only [ite_eq_right hhalf] at hlo hhi
    have hxe : Real.pi * (doubled j : ℝ) / 512 = Real.pi - 2 * x := by
      simp only [doubled, ite_eq_right hhalf, Nat.cast_sub (show 2*j ≤ 512 by omega), Nat.cast_mul,
        Nat.cast_ofNat, x]
      ring
    rw [hxe, Real.cos_pi_sub, hdouble] at hl hu
    have h₁ : 2 * (cosLower j : ℝ)^2 ≤ 10000 * (10000 + -(cosUpper (doubled j) : ℝ)) := by
      exact_mod_cast hlo
    have h₂ : 10000 * (10000 + -(cosLower (doubled j) : ℝ)) ≤ 2 * (cosUpper j : ℝ)^2 := by
      exact_mod_cast hhi
    change _ ≤ 10000 * Real.cos x ∧ 10000 * Real.cos x ≤ _
    constructor <;> nlinarith only [h₁, h₂, hx, hl, hu, hnn]
termination_by endpointDepth j


private theorem half_bounds (j : ℕ) (hj : j ≤ 512) :
    (low j : ℝ) ≤ 10000 * Real.cos (Real.pi * j / 512) ∧
      10000 * Real.cos (Real.pi * j / 512) ≤ (high j : ℝ) := by
  by_cases h : j ≤ 256
  · simpa only [low, high, ite_eq_left h, Int.cast_natCast] using endpoint_bounds j h
  have hb := endpoint_bounds (512-j) (by omega)
  have he : Real.pi * (512-j : ℕ) / 512 = Real.pi - Real.pi * j / 512 := by
    rw [Nat.cast_sub hj]; push_cast; ring
  rw [he, Real.cos_pi_sub] at hb
  simp only [low, high, ite_eq_right h, Int.cast_neg, Int.cast_natCast]
  constructor <;> linarith

private theorem cos_bin {i : ℕ} (hi : i < 256) {x : ℝ}
    (hl : (i : ℝ) ≤ 512*x) (hr : 512*x ≤ i+1) :
    |Real.cos (Real.pi*x)| ≤ (cosUpper i : ℝ)/10000 ∧
    (low (2*i+2) : ℝ)/10000 ≤ Real.cos (2*Real.pi*x) ∧
    Real.cos (2*Real.pi*x) ≤ (high (2*i) : ℝ)/10000 := by
  have hir : (i : ℝ) ≤ 255 := by exact_mod_cast (show i ≤ 255 by omega)
  have hx : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hx' : x ≤ 1/2 := by linarith
  have hm {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      Real.cos (Real.pi*b) ≤ Real.cos (Real.pi*a) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ha)
      (by simpa using mul_le_mul_of_nonneg_left hb Real.pi_pos.le)
      (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)
  have h₁ := hm (a := i/512) (b := x) (by positivity) (by linarith) (by linarith)
  have h₂ := hm (a := 2*x) (b := (2*i+2)/512) (by positivity) (by linarith) (by linarith)
  have h₃ := hm (a := (2*i)/512) (b := 2*x) (by positivity) (by linarith) (by linarith)
  have h₄ := (endpoint_bounds i (by omega)).2
  have h₅ := (half_bounds (2*i+2) (by omega)).1
  have h₆ := (half_bounds (2*i) (by omega)).2
  push_cast at h₅ h₆
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [mul_nonneg Real.pi_pos.le hx,
    Real.pi_pos], by nlinarith [mul_le_mul_of_nonneg_left hx' Real.pi_pos.le]⟩)]
  ring_nf at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

private noncomputable def raw (k : MomentKind) (c : ℕ) (g u : ℝ) : ℝ :=
  if c = 4 then (if k = .law then g else 1)
  else if k = .law then ((costNum c : ℝ)/costDen c) * (1 + (sInt c : ℝ)/1000*u)
  else g / (1 + (tInt c : ℝ)/1000*u)

private theorem param_bounds {c : ℕ} (hc : c < 5) :
    tInt c < 1000 ∧ sInt c < 1000 ∧ (sInt c = 0 → tInt c = 0) ∧
    (costNum c : ℝ)/costDen c = 1 + ((tInt c : ℝ)/1000)^2 / ((sInt c : ℝ)/1000) := by
  interval_cases c <;> norm_num [tInt,sInt,costNum,costDen]

private theorem raw_nonneg (k : MomentKind) {c : ℕ} (hc : c < 5) (x : ℝ) :
    0 ≤ raw k c |Real.cos (Real.pi*x)| (Real.cos (2*Real.pi*x)) := by
  have hb := param_bounds hc
  have hp (a : ℕ) (ha : a < 1000) : 0 < 1 + (a:ℝ)/1000 * Real.cos (2*Real.pi*x) := by
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2*Real.pi*x)) (show 0 ≤ (a:ℝ)/1000 by positivity)
    have h' : (a:ℝ) < 1000 := by exact_mod_cast ha
    linarith
  unfold raw
  split_ifs
  · exact abs_nonneg _
  · exact zero_le_one
  · exact mul_nonneg (by positivity) (hp _ hb.2.1).le
  · exact div_nonneg (abs_nonneg _) (hp _ hb.1).le

private noncomputable def exponent (k : MomentKind) : ℝ := (powerNum k : ℝ)/powerDen k

private noncomputable def digit (k : MomentKind) (c : ℕ) (x : ℝ) : ℝ :=
  (rowMassNum k c : ℝ)/rowMassDen k c *
    raw k c |Real.cos (Real.pi*x)| (Real.cos (2*Real.pi*x)) ^ exponent k

private theorem real_weight_bound {k : MomentKind} {c i : ℕ} (hc : c < 5) (hi : i < 256)
    (x : ℝ) (hl : (i : ℝ) ≤ 512*x) (hr : 512*x ≤ i+1) :
    digit k c x ≤ (rowMassNum k c : ℝ)/rowMassDen k c * ((weight k c i : ℝ)/10000) := by
  obtain ⟨hn,hd,hw⟩ := weight_checked k hc hi
  have hden : 0 < (lowerDen k c i : ℝ) := by exact_mod_cast hd
  have hnum : 0 ≤ (upperNum k c i : ℝ) := by exact_mod_cast hn
  obtain ⟨hg,hu,hu'⟩ := cos_bin hi hl hr
  let g := |Real.cos (Real.pi*x)|
  let u := Real.cos (2*Real.pi*x)
  have hraw : raw k c g u ≤ (upperNum k c i : ℝ)/lowerDen k c i := by
    by_cases hf : c = 4
    · by_cases hk : k = .law
      · simpa only [raw, upperNum, lowerDen, ite_eq_left hf, ite_eq_left hk, Int.cast_natCast,
          Int.cast_ofNat, g] using hg
      · simp [raw, upperNum, lowerDen, hf, hk]
    by_cases hk : k = .law
    · simp only [raw, upperNum, lowerDen, ite_eq_right hf, ite_eq_left hk, Int.cast_mul,
        Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
      calc
        _ ≤ ((costNum c : ℝ)/costDen c) * (1 + sInt c/1000 * ((high (2*i):ℝ)/10000)) := by
          gcongr
        _ = _ := by ring
    · simp only [raw, upperNum, lowerDen, ite_eq_right hf, ite_eq_right hk, Int.cast_mul,
        Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at hden ⊢
      have hpos : 0 < 1 + tInt c/1000 * ((low (2*i+2):ℝ)/10000) := by linarith
      calc
        _ ≤ ((cosUpper i : ℝ)/10000) / (1+tInt c/1000*((low (2*i+2):ℝ)/10000)) := by
          apply div_le_div₀ (by positivity) hg hpos
          gcongr
        _ = _ := by apply (div_eq_div_iff hpos.ne' hden.ne').mpr; ring
  have hp : powerDen k ≠ 0 := by cases k <;> decide
  have he : 0 ≤ exponent k := by unfold exponent; positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Real.rpow_le_rpow (raw_nonneg k hc x) hraw he).trans ?_
  apply le_of_pow_le_pow_left₀ hp (by positivity)
  rw [← Real.rpow_mul_natCast (div_nonneg hnum hden.le), exponent, div_mul_cancel₀ _
    (Nat.cast_ne_zero.mpr hp), Real.rpow_natCast, div_pow, div_pow]
  apply (div_le_div_iff₀ (pow_pos hden _) (by positivity)).mpr
  exact_mod_cast hw

private def bit (F : Finset ℕ) (n : ℕ) : ℕ := if n ∈ F then 1 else 0
private def history (F : Finset ℕ) : ℕ → ℕ
  | 0 => 2*bit F 0 + bit F 1
  | n+1 => (2*history F n + bit F (n+2)) % 32

private def edge (F : Finset ℕ) (n : ℕ) := 2*history F n + bit F (n+2)

private theorem bit_le (F : Finset ℕ) (n : ℕ) : bit F n ≤ 1 := by unfold bit; split <;> decide

private theorem history_lt (F : Finset ℕ) (n : ℕ) : history F n < 32 := by
  cases n with
  | zero => dsimp [history]; have := bit_le F 0; have := bit_le F 1; omega
  | succ n => exact Nat.mod_lt _ (by decide)

private theorem edge_lt (F : Finset ℕ) (n : ℕ) : edge F n < 64 := by
  unfold edge
  have := history_lt F n
  have := bit_le F (n+2)
  omega

private theorem edge_src (F : Finset ℕ) (n : ℕ) : edge F n / 2 = history F n := by
  unfold edge; have := bit_le F (n+2); omega

private theorem edge_bit (F : Finset ℕ) (n : ℕ) : fixedDigit (edge F n) = bit F n := by
  have h (j : ℕ) : history F j % 4 = 2*bit F j + bit F (j+1) := by
    induction j with
    | zero =>
      change (2*bit F 0 + bit F 1)%4 = 2*bit F 0 + bit F 1
      have := bit_le F 0; have := bit_le F 1; omega
    | succ j ih =>
      change (2*history F j + bit F (j+2))%32%4 = 2*bit F (j+1) + bit F (j+2)
      have := bit_le F (j+1); have := bit_le F (j+2); omega
  unfold fixedDigit edge
  have := h n
  have := bit_le F n; have := bit_le F (n+1); have := bit_le F (n+2)
  omega

private theorem letter_lt (e : ℕ) : letter e < 5 := by unfold letter; split_ifs <;> omega

private theorem fixed_iff (F : Finset ℕ) (n : ℕ) : letter (edge F n) = 4 ↔ n ∈ F := by
  by_cases h : n ∈ F
  · simp [letter, edge_bit, bit, h]
  · have hz : fixedDigit (edge F n) = 0 := by simp [edge_bit, bit, h]
    have hn : letter (edge F n) ≠ 4 := by
      unfold letter
      rw [hz, ite_eq_right (by decide : (0:ℕ) ≠ 1)]
      split_ifs <;> omega
    simp [hn,h]

private noncomputable def edgeProduct (k : MomentKind) (F : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ range n, (edgeFactor k (edge F j) : ℝ)/10000

private noncomputable def wordIntegrand (k : MomentKind) (F : Finset ℕ) (n : ℕ) (y : ℝ) : ℝ :=
  ∏ j ∈ range n, digit k (letter (edge F j)) (y/2^(n-j))

private noncomputable def wordSum (k : MomentKind) (F : Finset ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ range (2^n), wordIntegrand k F n (d+x)

private theorem integrand_step (k : MomentKind) (F : Finset ℕ) (n : ℕ) (y : ℝ) :
    wordIntegrand k F (n+1) y =
      digit k (letter (edge F n)) (y/2) * wordIntegrand k F n (y/2) := by
  unfold wordIntegrand
  rw [prod_range_succ, Nat.add_sub_cancel_left, pow_one, mul_comm]
  congr 1
  apply prod_congr rfl
  intro j hj
  have he : n+1-j = (n-j)+1 := by have := mem_range.mp hj; omega
  rw [he, pow_succ, div_div, mul_comm (2:ℝ)]

private theorem digit_period (k : MomentKind) (c n : ℕ) (x : ℝ) :
    digit k c (n+x) = digit k c x := by
  unfold digit
  rw [show Real.pi*(n+x) = Real.pi*x + n*Real.pi by ring, Real.cos_add_nat_mul_pi, abs_mul,
    show 2*Real.pi*(n+x) = 2*Real.pi*x + n*(2*Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
  simp

private theorem digit_symm (k : MomentKind) (c : ℕ) (x : ℝ) : digit k c (1-x) = digit k c x := by
  unfold digit
  rw [mul_sub, mul_one, Real.cos_pi_sub, abs_neg, mul_sub, mul_one, Real.cos_two_pi_sub]

open private sum_parity from ShorResearch.ReadoutPhaseTransition

private theorem word_step (k : MomentKind) (F : Finset ℕ) (n : ℕ) (x : ℝ) :
    wordSum k F (n+1) x =
      digit k (letter (edge F n)) (x/2) * wordSum k F n (x/2) +
      digit k (letter (edge F n)) ((1+x)/2) * wordSum k F n ((1+x)/2) := by
  simp only [wordSum, pow_succ', sum_parity, integrand_step, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  push_cast
  rw [show (2*(d:ℝ)+x)/2 = d+x/2 by ring,
    show (2*(d:ℝ)+1+x)/2 = d+(1+x)/2 by ring, digit_period, digit_period]

private theorem word_symm (k : MomentKind) (F : Finset ℕ) (n : ℕ) (x : ℝ) :
    wordSum k F n (1-x) = wordSum k F n x := by
  induction n generalizing x with
  | zero => simp [wordSum,wordIntegrand]
  | succ n ih =>
    rw [word_step, word_step]
    rw [show (1-x)/2 = 1-(1+x)/2 by ring, show (1+(1-x))/2 = 1-x/2 by ring,
      digit_symm, digit_symm, ih, ih, add_comm]

private theorem massDen_pos (k : MomentKind) (c : ℕ) : 0 < rowMassDen k c := by
  unfold rowMassDen massDen costDen
  split <;> omega

private theorem digit_nonneg (k : MomentKind) {c : ℕ} (hc : c < 5) (x : ℝ) :
    0 ≤ digit k c x := mul_nonneg (by positivity) (Real.rpow_nonneg (raw_nonneg _ hc _) _)

private theorem real_row (k : MomentKind) (F : Finset ℕ) (n i : ℕ) (hi : i < 128) (x : ℝ)
    (hl : (i:ℝ) ≤ 256*x) (hu : 256*x ≤ i+1) :
    digit k (letter (edge F n)) (x/2) * vec k (history F n) (i/2) +
      digit k (letter (edge F n)) ((1-x)/2) * vec k (history F n) (127-i/2) ≤
        (edgeFactor k (edge F n) : ℝ)/10000 * vec k (history F (n+1)) i := by
  let e := edge F n
  let c := letter e
  have h₀ := real_weight_bound (k := k) (letter_lt e) (show i < 256 by omega) (x/2)
    (by linarith) (by linarith)
  have h₁ := real_weight_bound (k := k) (letter_lt e) (show 255-i < 256 by omega) ((1-x)/2)
    (by rw [Nat.cast_sub (by omega : i ≤ 255)]; push_cast; linarith)
    (by rw [Nat.cast_sub (by omega : i ≤ 255)]; push_cast; linarith)
  have h := row_checked k (edge_lt F n) hi
  change rowMassNum k c * (_ + _) ≤ rowMassDen k c * edgeFactor k e * vec k (history F (n+1)) i at h
  rw [edge_src] at h
  have hc : (rowMassNum k c : ℝ) * ((weight k c i : ℝ) * vec k (history F n) (i/2) +
      (weight k c (255-i) : ℝ) * vec k (history F n) (127-i/2)) ≤
      rowMassDen k c * (edgeFactor k e : ℝ) * vec k (history F (n+1)) i := by exact_mod_cast h
  refine (add_le_add (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (vec k (history F n) (i/2) : ℝ)))
    (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (vec k (history F n) (127-i/2) : ℝ)))).trans ?_
  change (rowMassNum k c : ℝ)/rowMassDen k c * _ * _ + _ ≤ _
  have hd : (0:ℝ) < rowMassDen k c := by exact_mod_cast massDen_pos k c
  dsimp only [c] at *
  field_simp
  linarith only [hc]

private theorem word_bound (k : MomentKind) (F : Finset ℕ) (n i : ℕ) (hi : i < 128)
    (x : ℝ) (hl : (i:ℝ) ≤ 256*x) (hu : 256*x ≤ i+1) :
    wordSum k F n x ≤ edgeProduct k F n * vec k (history F n) i := by
  induction n generalizing x i with
  | zero =>
    simp only [wordSum,wordIntegrand,pow_zero,range_zero,prod_empty,sum_range_one,edgeProduct,one_mul]
    exact_mod_cast (vector_bounds k (history F 0) i).1
  | succ n ih =>
    have hfloor : (2*(i/2) : ℕ) ≤ i := by omega
    have hfloor' : i+1 ≤ 2*(i/2)+2 := by omega
    have h₀ : (2:ℝ)*(i/2 : ℕ) ≤ i := by exact_mod_cast hfloor
    have h₁ : (i:ℝ)+1 ≤ 2*(i/2 : ℕ)+2 := by exact_mod_cast hfloor'
    have l := ih (i/2) (by omega) (x/2) (by linarith) (by linarith)
    have r := ih (127-i/2) (by omega) ((1-x)/2)
      (by rw [Nat.cast_sub (by omega : i/2 ≤ 127)]; push_cast; linarith)
      (by rw [Nat.cast_sub (by omega : i/2 ≤ 127)]; push_cast; linarith)
    rw [word_step, show (1+x)/2 = 1-(1-x)/2 by ring, digit_symm, word_symm]
    have hz : 0 ≤ edgeProduct k F n := prod_nonneg fun _ _ => by positivity
    refine (add_le_add (mul_le_mul_of_nonneg_left l (digit_nonneg k (letter_lt _) _))
      (mul_le_mul_of_nonneg_left r (digit_nonneg k (letter_lt _) _))).trans ?_
    rw [mul_left_comm _ (edgeProduct k F n), mul_left_comm _ (edgeProduct k F n),
      ← mul_add]
    refine (mul_le_mul_of_nonneg_left (real_row k F n i hi x hl hu) hz).trans_eq ?_
    simp only [edgeProduct, prod_range_succ, mul_assoc]

/-- The four free-bit parameter choices, in thousandths, determined by the
history ending two positions past the processed digit. Membership in the finite
mask supplies zero padding on the right. -/
noncomputable def maskParameters (F : Finset ℕ) : ShiftParameters where
  t j := tInt (letter (edge F j)) / (1000 : ℝ)
  s j := sInt (letter (edge F j)) / (1000 : ℝ)
  tBounds j := ⟨by positivity, (div_lt_one (by norm_num)).mpr (by
    exact_mod_cast (param_bounds (letter_lt (edge F j))).1)⟩
  sBounds j := ⟨by positivity, (div_lt_one (by norm_num)).mpr (by
    exact_mod_cast (param_bounds (letter_lt (edge F j))).2.1)⟩
  zero j h := by
    have hz : sInt (letter (edge F j)) = 0 := by simpa using h
    simp [(param_bounds (letter_lt (edge F j))).2.2.1 hz]

private theorem mask_cost (F : Finset ℕ) (j : ℕ) :
    shiftCost (maskParameters F) j =
      (costNum (letter (edge F j)) : ℝ)/costDen (letter (edge F j)) :=
  (param_bounds (letter_lt (edge F j))).2.2.2.symm

private theorem grid_symbol (m j d : ℕ) (hj : j ∈ range m) (t : ℝ) :
    shiftSymbol m j t d = 1+t * Real.cos (2*Real.pi*((d:ℝ)/2^(m-j))) := by
  unfold shiftSymbol
  rw [Int.cast_natCast, show (2:ℝ)^m = 2^(m-j)*2^j by
    rw [← pow_add, Nat.sub_add_cancel (mem_range.mp hj).le]]
  congr 3
  field_simp

private noncomputable def gridRaw (k : MomentKind) (m : ℕ) (F : Finset ℕ) (d j : ℕ) : ℝ :=
  let x := (d:ℝ)/2^(m-j)
  raw k (letter (edge F j)) |Real.cos (Real.pi*x)| (Real.cos (2*Real.pi*x))

private theorem amp_factorization (m d : ℕ) (F : Finset ℕ) (hF : F ⊆ range m) :
    (∏ j ∈ range m, gridRaw .amp m F d j) = amplitudeEnvelope m F (maskParameters F) d := by
  rw [← prod_sdiff hF, prod_eq_one (s := F) (fun j hj => ?_), mul_one]
  · unfold amplitudeEnvelope freqCosProd recoverySymbol
    rw [← prod_div_distrib, Int.natAbs_natCast]
    apply prod_congr rfl
    intro j hj
    rw [grid_symbol _ _ _ (mem_sdiff.mp hj).1]
    simp only [gridRaw, raw, ite_eq_right (mt (fixed_iff F j).mp (mem_sdiff.mp hj).2),
      reduceCtorEq, ite_false, maskParameters, mul_div_assoc]
  · simp [gridRaw, raw, (fixed_iff F j).mpr hj]

private theorem law_factorization (m d : ℕ) (F : Finset ℕ) (hF : F ⊆ range m) :
    (∏ j ∈ range m, gridRaw .law m F d j) = measureEnvelope m F (maskParameters F) d := by
  have hcomp : range m \ (range m \ F) = F := by
    ext j; have := @hF j; simp only [mem_sdiff]; tauto
  rw [← prod_sdiff hF, mul_comm, measureEnvelope, freqCosProd, hcomp, Int.natAbs_natCast]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [gridRaw, raw, (fixed_iff F j).mpr hj, mul_div_assoc]
  · apply prod_congr rfl
    intro j hj
    rw [mask_cost, grid_symbol _ _ _ (mem_sdiff.mp hj).1]
    simp [gridRaw, raw, (mt (fixed_iff F j).mp (mem_sdiff.mp hj).2), maskParameters]

private theorem diag_mass (m : ℕ) (F : Finset ℕ) (hF : F ⊆ range m) :
    (∏ j ∈ range m, (rowMassNum .diag (letter (edge F j)) : ℝ)/rowMassDen .diag (letter (edge F j))) =
      measureEnvelope m F (maskParameters F) 0 := by
  change _ = measureEnvelope m F (maskParameters F) ((0:ℕ):ℤ)
  rw [← law_factorization m 0 F hF]
  apply prod_congr rfl
  intro j _
  let c := letter (edge F j)
  change (massNum c : ℝ)/massDen c = raw .law c _ _
  by_cases hc : c = 4
  · norm_num [hc, massNum,massDen,costNum,costDen,sInt,tInt,raw]
  · simp only [raw, ite_eq_right hc, ↓reduceIte, Nat.cast_zero, zero_div, mul_zero,
      Real.cos_zero, mul_one, massNum, massDen, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring

private theorem moment_id (k : MomentKind) (m : ℕ) (F : Finset ℕ) (hF : F ⊆ range m) :
    wordSum k F m 0 =
      (if k = .diag then measureEnvelope m F (maskParameters F) 0 else 1) *
        gridMoment m (if k = .law then measureEnvelope m F (maskParameters F)
          else amplitudeEnvelope m F (maskParameters F)) (exponent k) := by
  simp only [wordSum, wordIntegrand, add_zero, digit, prod_mul_distrib, gridMoment, mul_sum]
  apply sum_congr rfl
  intro d _
  change _ * (∏ j ∈ range m, gridRaw k m F d j ^ exponent k) = _
  rw [Real.finsetProd_rpow _ (gridRaw k m F d) (fun j _ => raw_nonneg k (letter_lt _) _)]
  cases k with
  | amp => simp [rowMassNum,rowMassDen,amp_factorization _ _ _ hF]
  | law => simp [rowMassNum,rowMassDen,law_factorization _ _ _ hF]
  | diag =>
    have hraw (j : ℕ) : gridRaw .diag m F d j = gridRaw .amp m F d j := by
      simp [gridRaw,raw]
    simp only [hraw, diag_mass _ _ hF, amp_factorization _ _ _ hF, reduceCtorEq, ↓reduceIte]

private theorem moment_bound (k : MomentKind) (m : ℕ) (F : Finset ℕ) :
    wordSum k F m 0 ≤ 1000000 * edgeProduct k F m := by
  have h := word_bound k F m 0 (by decide) 0 (by norm_num) (by norm_num)
  have hv : (vec k (history F m) 0 : ℝ) ≤ 1000000 := by
    exact_mod_cast (vector_bounds k (history F m) 0).2
  exact h.trans ((mul_le_mul_of_nonneg_left hv (prod_nonneg fun _ _ => by positivity)).trans_eq (mul_comm ..))

private theorem pot_rows : ∀ i : Fin 64, let e := i.val
    edgeAmp e ^ 5 * edgeLaw e ^ 3 * potentialYoung (e/2) * 100000 ≤
      10000^8 * budgetYoung (fixedDigit e) * potentialYoung (e%32) ∧
    edgeDiag e * potentialDiag (e/2) * 100000 ≤
      10000 * budgetDiag (fixedDigit e) * potentialDiag (e%32) := by decide +kernel

private theorem pot_bounds : ∀ i : Fin 32, 1 ≤ potentialYoung i ∧ potentialYoung i ≤ 10^8 ∧
    1 ≤ potentialDiag i ∧ potentialDiag i ≤ 10^8 := by decide +kernel

private theorem rational_power {a b n z : ℕ} (hb : 0 < b) (hn : 0 < n)
    (h : a^n ≤ 2^z * b^n) : (a:ℝ)/b ≤ (2:ℝ)^((z:ℝ)/n) := by
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_natCast, div_pow]
  apply (div_le_iff₀ (pow_pos (by exact_mod_cast hb) _)).mpr
  exact_mod_cast h

private theorem budget_young {b : ℕ} (hb : b ≤ 1) :
    (budgetYoung b : ℝ)/100000 ≤ (2:ℝ)^((294+337*(b:ℝ))/103) := by
  interval_cases b
  · convert rational_power (a := budgetYoung 0) (b := 100000) (n := 103) (z := 294)
      (by decide) (by decide) (by decide +kernel) using 1; norm_num
  · convert rational_power (a := budgetYoung 1) (b := 100000) (n := 103) (z := 631)
      (by decide) (by decide) (by decide +kernel) using 1; norm_num

private theorem budget_diag {b : ℕ} (hb : b ≤ 1) :
    (budgetDiag b : ℝ)/100000 ≤ (2:ℝ)^((7+37*(b:ℝ))/40) := by
  interval_cases b
  · convert rational_power (a := budgetDiag 0) (b := 100000) (n := 40) (z := 7)
      (by decide) (by decide) (by decide +kernel) using 1; norm_num
  · convert rational_power (a := budgetDiag 1) (b := 100000) (n := 40) (z := 44)
      (by decide) (by decide) (by decide +kernel) using 1; norm_num

private theorem walk_rate (m : ℕ) (F : Finset ℕ) (hF : F ⊆ range m) (A B : ℝ)
    (cost : ℕ → ℝ) (φ : ℕ → ℕ) (hc : ∀ j, 0 ≤ cost j)
    (hp : ∀ s < 32, 1 ≤ φ s ∧ φ s ≤ 10^8)
    (step : ∀ n, cost n * φ (history F n) ≤ (2:ℝ)^(A+B*bit F n) * φ (history F (n+1))) :
    (∏ j ∈ range m, cost j) ≤ (10:ℝ)^8 * 2^(A*m+B*F.card) := by
  have h := deBruijn_multiplicative_word_bound m (history F) cost
    (fun j => (2:ℝ)^(A+B*bit F j)) (fun s => (φ s:ℝ)) (fun j _ => hc j)
    (by intros; positivity) (fun j _ => step j)
  have hs : (∑ j ∈ range m, (bit F j : ℝ)) = F.card := by
    simp only [bit, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_boole,
      filter_mem_eq_inter, inter_eq_right.mpr hF]
  rw [← Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2), sum_add_distrib, ← mul_sum, hs,
    sum_const, card_range, nsmul_eq_mul, mul_comm (m:ℝ)] at h
  calc
    _ ≤ (∏ j ∈ range m, cost j) * φ (history F 0) := le_mul_of_one_le_right
      (prod_nonneg fun j _ => hc j) (by exact_mod_cast (hp _ (history_lt F 0)).1)
    _ ≤ _ := h
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hp _ (history_lt F m)).2) (by positivity)

private theorem graph_growth (m : ℕ) (F : Finset ℕ) (hF : F ⊆ range m) (hk : 20*F.card ≤ 7*m) :
    edgeProduct .diag F m ≤ (10:ℝ)^8 * 2^(((1/2:ℝ)-1/10000)*m) ∧
    edgeProduct .amp F m ^ 5 * edgeProduct .law F m ^ 3 ≤
      (10:ℝ)^8 * 2^(4*((1:ℝ)-1/10000)*m) := by
  let mult (k : MomentKind) (n : ℕ) := (edgeFactor k (edge F n) : ℝ)/10000
  have hd (n : ℕ) : mult .diag n * potentialDiag (history F n) ≤
      (2:ℝ)^((7:ℝ)/40 + (37:ℝ)/40*bit F n) * potentialDiag (history F (n+1)) := by
    let e := edge F n
    have h := (pot_rows ⟨e,edge_lt ..⟩).2
    change edgeDiag (edge F n) * potentialDiag (edge F n/2) * 100000 ≤
      10000 * budgetDiag (fixedDigit (edge F n)) * potentialDiag (history F (n+1)) at h
    rw [edge_src, edge_bit] at h
    have h' : (edgeDiag (edge F n):ℝ)*potentialDiag (history F n)*100000 ≤
        10000*budgetDiag (bit F n)*(potentialDiag (history F (n+1)):ℝ) := by exact_mod_cast h
    refine le_trans (b := ((budgetDiag (bit F n):ℝ)/100000) * potentialDiag (history F (n+1))) ?_ ?_
    · change (edgeDiag (edge F n):ℝ)/10000 * _ ≤ _; linarith only [h']
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      convert budget_diag (bit_le F n) using 2; ring
  have hy (n : ℕ) : (mult .amp n^5 * mult .law n^3) * potentialYoung (history F n) ≤
      (2:ℝ)^((294:ℝ)/103 + (337:ℝ)/103*bit F n) * potentialYoung (history F (n+1)) := by
    let e := edge F n
    have h := (pot_rows ⟨e,edge_lt ..⟩).1
    change edgeAmp (edge F n)^5 * edgeLaw (edge F n)^3 * potentialYoung (edge F n/2) * 100000 ≤
      10000^8 * budgetYoung (fixedDigit (edge F n)) * potentialYoung (history F (n+1)) at h
    rw [edge_src,edge_bit] at h
    have h' : (edgeAmp (edge F n):ℝ)^5 * (edgeLaw (edge F n):ℝ)^3 * potentialYoung (history F n)*100000 ≤
        (10000:ℝ)^8 * budgetYoung (bit F n) * potentialYoung (history F (n+1)) := by exact_mod_cast h
    refine le_trans (b := ((budgetYoung (bit F n):ℝ)/100000) * potentialYoung (history F (n+1))) ?_ ?_
    · change ((edgeAmp (edge F n):ℝ)/10000)^5 * ((edgeLaw (edge F n):ℝ)/10000)^3 * _ ≤ _
      linarith only [h']
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      convert budget_young (bit_le F n) using 2; ring
  have hkr : 20*(F.card:ℝ) ≤ 7*(m:ℝ) := by exact_mod_cast hk
  constructor
  · refine (walk_rate m F hF _ _ _ potentialDiag (fun j => by dsimp [mult]; positivity)
      (fun s hs => (pot_bounds ⟨s,hs⟩).2.2) hd).trans ?_
    gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) m]
  · have hw := walk_rate m F hF _ _ _ potentialYoung (fun j => by dsimp [mult]; positivity)
      (fun s hs => ⟨(pot_bounds ⟨s,hs⟩).1,(pot_bounds ⟨s,hs⟩).2.1⟩) hy
    rw [prod_mul_distrib, prod_pow, prod_pow] at hw
    refine hw.trans ?_
    gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem physical_moments (m : ℕ) (F : Finset ℕ) (hF : F ⊆ range m) (hk : 20*F.card ≤ 7*m) :
    let D := amplitudeEnvelope m F (maskParameters F)
    let E := measureEnvelope m F (maskParameters F)
    E 0 * gridMoment m D 2 ≤ (10:ℝ)^14 * 2^(((1/2:ℝ)-1/10000)*m) ∧
    gridMoment m D (8/5) ^ 5 * gridMoment m E (4/3) ^ 3 ≤
      (10:ℝ)^56 * 2^(4*((1:ℝ)-1/10000)*m) := by
  have hd := moment_bound .diag m F
  have ha := moment_bound .amp m F
  have hb := moment_bound .law m F
  rw [moment_id .diag m F hF] at hd
  rw [moment_id .amp m F hF] at ha
  rw [moment_id .law m F hF] at hb
  simp only [reduceCtorEq, ↓reduceIte, one_mul, exponent, powerNum, powerDen,
    Nat.cast_ofNat, Nat.cast_one, div_one] at ha hb hd
  obtain ⟨rd,ry⟩ := graph_growth m F hF hk
  have h₁ : 0 ≤ gridMoment m (amplitudeEnvelope m F (maskParameters F)) (8/5) :=
    sum_nonneg fun _ _ => Real.rpow_nonneg (amplitude_nonneg ..) _
  have h₂ : 0 ≤ gridMoment m (measureEnvelope m F (maskParameters F)) (4/3) :=
    sum_nonneg fun _ _ => Real.rpow_nonneg (envelope_nonneg ..) _
  constructor
  · exact hd.trans (by linarith only [rd])
  · refine (mul_le_mul (pow_le_pow_left₀ h₁ ha 5) (pow_le_pow_left₀ h₂ hb 3)
      (pow_nonneg h₂ _) (pow_nonneg (h₁.trans ha) _)).trans ?_
    linarith only [ry]

private theorem combine_moments {β d x y u v : ℝ} (hb : 0 ≤ β) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : 0 ≤ v) (hd : d ≤ 10^14 * u) (hxy : x^5*y^3 ≤ 10^56*v^8) :
    Real.sqrt (2*β*d) + (2*β*x)^(5/8:ℝ) * (4*β*y)^(3/8:ℝ) ≤
      10^8 * (Real.sqrt (β*u) + β*v) := by
  rw [mul_add]
  apply add_le_add
  · calc
      _ ≤ Real.sqrt (2*10^14 * (β*u)) := Real.sqrt_le_sqrt (by
        linarith only [mul_le_mul_of_nonneg_left hd hb])
      _ = Real.sqrt (2*10^14) * Real.sqrt (β*u) := Real.sqrt_mul (by norm_num) _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)
  · have hprod : x^(5/8:ℝ)*y^(3/8:ℝ) ≤ 10^7*v := by
      apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
      rw [mul_pow, ← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hy, mul_pow]
      norm_num at hxy ⊢
      exact hxy
    have h₄ : 0 ≤ 4*β := by positivity
    calc
      _ ≤ (4*β*x)^(5/8:ℝ) * (4*β*y)^(3/8:ℝ) := by gcongr; linarith
      _ = 4*β * (x^(5/8:ℝ)*y^(3/8:ℝ)) := by
        rw [Real.mul_rpow h₄ hx, Real.mul_rpow h₄ hy, mul_mul_mul_comm,
          ← Real.rpow_add_of_nonneg h₄ (by norm_num) (by norm_num),
          show (5/8+3/8:ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ 4*β*(10^7*v) := mul_le_mul_of_nonneg_left hprod h₄
      _ ≤ _ := by nlinarith only [mul_nonneg hb hv]

/-- Every prescribed mask of density at most seven twentieths satisfies the finite
square-root chi-square estimate under the divisor prior on the doubled window. -/
theorem prescribed_sqrt_chiSq_beats_fourteen_fortyfirsts :
    ∃ C : ℝ, 0 < C ∧ ∃ η : ℝ, 0 < η ∧
      ∀ {ι G : Type*} [Fintype ι] [Group G] [DecidableEq G]
        (a : ι → G) (μ : ι → ℝ) (m : ℕ) (F : Finset ℕ) (β : ℝ),
        (∀ i, 0 < orderOf (a i)) → (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 → 0 ≤ β →
        F ⊆ range m → 20*F.card ≤ 7*m →
        (∀ d : ℕ, 0 < d → d < 2*2^m → (∑ i, if orderOf (a i) ∣ d then μ i else 0) ≤ β) →
        (∑ i, μ i * Real.sqrt (marginalChiSq m (shorProb (a i) (2^m)) F)) ≤
          C * (Real.sqrt (β * 2^(((1/2:ℝ)-η)*m)) + β * 2^(((1:ℝ)-η)*m/2)) := by
  refine ⟨10^8, by norm_num, 1/10000, by norm_num, ?_⟩
  intro ι G _ _ _ a μ m F β hr hm hs hβ hF hk prior
  let P := maskParameters F
  let D := amplitudeEnvelope m F P
  let E := measureEnvelope m F P
  obtain ⟨hd,hy⟩ := physical_moments m F hF hk
  have he := preconditioned_sqrt_chiSq_expectation a μ F P β hr hm hs hβ hF prior
  change _ ≤ Real.sqrt (2*β*E 0*gridMoment m D 2) + _ at he
  rw [mul_assoc (2*β)] at he
  refine he.trans (combine_moments hβ (sum_nonneg fun _ _ => Real.rpow_nonneg (amplitude_nonneg ..) _)
    (sum_nonneg fun _ _ => Real.rpow_nonneg (envelope_nonneg ..) _) (by positivity) hd ?_)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  convert hy using 3; push_cast; ring

/-- Mean total variation obeys half the square-root chi-square bound at the
same prescribed-mask density. -/
theorem prescribed_tv_beats_fourteen_fortyfirsts :
    ∃ C : ℝ, 0 < C ∧ ∃ η : ℝ, 0 < η ∧
      ∀ {ι G : Type*} [Fintype ι] [Group G] [DecidableEq G]
        (a : ι → G) (μ : ι → ℝ) (m : ℕ) (F : Finset ℕ) (β : ℝ),
        (∀ i, 0 < orderOf (a i)) → (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 → 0 ≤ β →
        F ⊆ range m → 20*F.card ≤ 7*m →
        (∀ d : ℕ, 0 < d → d < 2*2^m → (∑ i, if orderOf (a i) ∣ d then μ i else 0) ≤ β) →
        (∑ i, μ i * marginalTV m (shorProb (a i) (2^m)) F) ≤
          (1/2:ℝ) * (C * (Real.sqrt (β * 2^(((1/2:ℝ)-η)*m)) + β * 2^(((1:ℝ)-η)*m/2))) := by
  obtain ⟨C,hC,η,hη,h⟩ := prescribed_sqrt_chiSq_beats_fourteen_fortyfirsts
  refine ⟨C,hC,η,hη,?_⟩
  intro ι G _ _ _ a μ m F β hr hm hs hβ hF hk prior
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h a μ m F β hr hm hs hβ hF hk prior) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (marginalTV_le_half_sqrt_chiSq ..) (hm i)

#print axioms threeShift_weighted_cauchy_schwarz
#print axioms deBruijn_multiplicative_word_bound
#print axioms seven_twentieths_gt_fourteen_fortyfirsts
#print axioms signedLikelihood_on_assignment
#print axioms preconditioned_chiSq_le_weighted_integral
#print axioms preconditioned_chiSq_le_young
#print axioms preconditioned_sqrt_chiSq_expectation
#print axioms prescribed_sqrt_chiSq_beats_fourteen_fortyfirsts
#print axioms prescribed_tv_beats_fourteen_fortyfirsts

end ShorResearch.PreconditionedReadout
