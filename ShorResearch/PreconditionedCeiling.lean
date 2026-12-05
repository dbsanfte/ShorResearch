import ShorResearch.WhiteBoxAlgebraBarriers

/-!
# Labelled Fourier recovery on a finite cyclic grid

Label weights are charged before coincident shifts are combined. Overlaps and their
Fourier identities are stated for finite subsets of the grid. The cosine product
takes the fixed bits as its argument, so a queried mask `F` gives free amplitude
`freqCosProd m F`. The ceiling proof works on the full grid, with threshold
`t₀ = 2000` uniform in the period, label type, shifts and Young exponent.
-/

namespace ShorResearch.PreconditionedCeiling

open Finset ShorResearch.ReadoutPhaseTransition
open private residueChar residueChar_conj residueChar_val char_orthogonal
  sum_residues normSq_sum from ShorResearch.WhiteBoxAlgebraBarriers

variable {ι : Type*} [Fintype ι] {Q : ℕ} [NeZero Q]

/-- Fourier symbol of complex weights on labelled shifts, with positive exponential phase. -/
noncomputable def labelledSymbol (shift : ι → ZMod Q) (H : ι → ℂ) (d : ZMod Q) : ℂ :=
  ∑ i, H i * residueChar Q (d * shift i)

/-- Squared recovery cost relative to the positive label weights. -/
noncomputable def recoveryCost (Λ : ι → ℝ) (H : ι → ℂ) : ℝ :=
  ∑ i, ‖H i‖ ^ 2 / Λ i

/-- Nonnegative label weights and a recovery of cost at most one carried by their support. -/
structure RecoveryBudget (Λ : ι → ℝ) (H : ι → ℂ) : Prop where
  /-- Every label has nonnegative mass. -/
  nonneg : ∀ i, 0 ≤ Λ i
  /-- Recovery vanishes on null labels. -/
  supported : ∀ i, Λ i = 0 → H i = 0
  /-- Total weighted squared norm. -/
  cost : recoveryCost Λ H ≤ 1

/-- Averaging two recoveries on a shared budget preserves feasibility. At every frequency
where both symbols are positive reals the reciprocal loses at most a factor of two. -/
theorem twoRecovery_shared_budget_bound (shift : ι → ZMod Q) {Λ : ι → ℝ} {Y D : ι → ℂ}
    (hY : RecoveryBudget Λ Y) (hD : RecoveryBudget Λ D) :
    let H := fun i => (Y i + D i) / 2
    RecoveryBudget Λ H ∧ ∀ (d : ZMod Q) (y s : ℝ), 0 < y → 0 < s →
      labelledSymbol shift Y d = y → labelledSymbol shift D d = s →
      labelledSymbol shift H d = ((y+s)/2 : ℝ) ∧
        2 / (y+s) ≤ 2/y ∧ 2 / (y+s) ≤ 2/s := by
  dsimp only
  constructor
  · refine ⟨hY.nonneg, fun i hi => by simp [hY.supported i hi, hD.supported i hi], ?_⟩
    calc
      _ ≤ ∑ i, (‖Y i‖^2 / Λ i + ‖D i‖^2 / Λ i) / 2 := by
        apply sum_le_sum
        intro i _
        rw [norm_div, Complex.norm_ofNat]
        have h := pow_le_pow_left₀ (norm_nonneg (Y i + D i)) (norm_add_le (Y i) (D i)) 2
        calc
          _ ≤ ((‖Y i‖^2 + ‖D i‖^2)/2) / Λ i := by
            apply div_le_div_of_nonneg_right _ (hY.nonneg i)
            nlinarith [sq_nonneg (‖Y i‖ - ‖D i‖)]
          _ = _ := by ring
      _ = (recoveryCost Λ Y + recoveryCost Λ D)/2 := by
        rw [← sum_div, sum_add_distrib, recoveryCost, recoveryCost]
      _ ≤ 1 := by linarith [hY.cost, hD.cost]
  · intro d y s hy hs h₁ h₂
    refine ⟨?_, div_le_div_of_nonneg_left (by norm_num) hy (by linarith),
      div_le_div_of_nonneg_left (by norm_num) hs (by linarith)⟩
    push_cast
    rw [← h₁, ← h₂]
    simp only [labelledSymbol, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun _ _ => by ring

/-- Positions at which the lower mechanical word of slope `a/b` increments. -/
def mechanicalMask (a b t : ℕ) : Finset ℕ :=
  (range (b*t)).filter fun j => j*a/b < (j+1)*a/b

/-- Total positive mass of labels with a given shift. -/
noncomputable def shiftMass (shift : ι → ZMod Q) (Λ : ι → ℝ) (z : ZMod Q) : ℝ :=
  ∑ i, if shift i = z then Λ i else 0

/-- Fraction of elements of a digit set whose translate by the shift stays in the set. -/
noncomputable def overlap (X : Finset (ZMod Q)) (z : ZMod Q) : ℝ :=
  ((X.filter fun x => x - z ∈ X).card : ℝ) / X.card

/-- The normalized uniform Fourier amplitude of a finite set of assignments. -/
noncomputable def setAmplitude (X : Finset (ZMod Q)) (d : ZMod Q) : ℝ :=
  ‖∑ x ∈ X, residueChar Q (d*x)‖ / X.card

/-- Probability weight proportional to the squared set amplitude. -/
noncomputable def spectralWeight (X : Finset (ZMod Q)) (d : ZMod Q) : ℝ :=
  ‖∑ x ∈ X, residueChar Q (d*x)‖ ^ 2 / (Q * (X.card : ℝ))

private theorem char_norm (z : ZMod Q) : ‖residueChar Q z‖ = 1 := by
  rw [← residueChar_val, ShorResearch.WhiteBoxAlgebraBarriers.addChar, Complex.norm_exp]
  simp only [Complex.div_natCast_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  simp

private theorem char_sub (d x y : ZMod Q) :
    residueChar Q (d*(x-y)) = residueChar Q (d*x) * starRingEnd ℂ (residueChar Q (d*y)) := by
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, residueChar_conj]

private theorem orthogonal (z : ZMod Q) :
    ∑ d : ZMod Q, residueChar Q (d*z) = if z = 0 then (Q : ℂ) else 0 := by
  rw [← char_orthogonal, sum_residues (fun d => residueChar Q (d*z))]

private theorem weight_transform (X : Finset (ZMod Q)) (z : ZMod Q) :
    ∑ d : ZMod Q, (spectralWeight X d : ℂ) * residueChar Q (d*z) = overlap X z := by
  classical
  have hcount (y : ZMod Q) : (∑ x ∈ X, if x-y+z=0 then (Q:ℂ) else 0) =
      if y-z ∈ X then (Q:ℂ) else 0 := by
    simp_rw [show ∀ x : ZMod Q, x-y+z=0 ↔ x=y-z by
      intro x; constructor <;> intro he <;> linear_combination he]
    rw [sum_ite_eq']
  unfold spectralWeight overlap
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [normSq_sum, ← char_sub, div_mul_eq_mul_div, ← sum_div]
  simp_rw [sum_mul, ← AddChar.map_add_eq_mul, ← mul_add]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ) (t := X), orthogonal]
  rw [sum_comm]
  simp_rw [hcount]
  rw [← sum_filter]
  simp [nsmul_eq_mul]
  rw [mul_comm _ (Q : ℂ), mul_div_mul_left _ _ (NeZero.ne (Q : ℂ))]

omit [NeZero Q] in
private theorem overlap_zero {X : Finset (ZMod Q)} (hX : X.Nonempty) : overlap X 0 = 1 := by
  simp [overlap, hX.card_ne_zero]

private theorem weight_nonneg (X : Finset (ZMod Q)) (d : ZMod Q) : 0 ≤ spectralWeight X d := by
  unfold spectralWeight
  positivity

private theorem weight_sum {X : Finset (ZMod Q)} (hX : X.Nonempty) : ∑ d, spectralWeight X d = 1 := by
  have h := weight_transform X 0
  simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, overlap_zero hX] at h
  exact_mod_cast h

private theorem mass_sum (shift : ι → ZMod Q) (Λ : ι → ℝ) (f : ZMod Q → ℝ) :
    ∑ x, shiftMass shift Λ x * f x = ∑ i, Λ i * f (shift i) := by
  simp only [shiftMass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Every atom of the pushforward measure is visible in the mean Fourier magnitude under
the squared queried spectrum. The finite set can be any nonempty assignment set. -/
theorem atom_visible_to_queried_spectrum (shift : ι → ZMod Q) {Λ : ι → ℝ}
    (hΛ : ∀ i, 0 ≤ Λ i) {V : Finset (ZMod Q)} (hV : V.Nonempty) (x : ZMod Q) :
    shiftMass shift Λ x ≤ ∑ d, spectralWeight V d * ‖labelledSymbol shift (fun i => Λ i) d‖ := by
  have invPhase (d : ZMod Q) : (spectralWeight V d : ℂ) *
      labelledSymbol shift (fun i => Λ i) d * residueChar Q (-(d*x)) =
      ∑ i, (Λ i : ℂ) * ((spectralWeight V d : ℂ) * residueChar Q (d*(shift i-x))) := by
    simp only [labelledSymbol, mul_sum, sum_mul, char_sub, residueChar_conj]
    exact sum_congr rfl fun _ _ => by ring
  have h := calc
    (∑ d, (spectralWeight V d : ℂ) * labelledSymbol shift (fun i => Λ i) d *
        residueChar Q (-(d*x))) = _ := sum_congr rfl fun d _ => invPhase d
    _ = ∑ i, (Λ i : ℂ) * overlap V (shift i-x) := by
      rw [sum_comm]
      simp_rw [← mul_sum, weight_transform]
  have lower : shiftMass shift Λ x ≤ ∑ i, Λ i * overlap V (shift i-x) := by
    apply sum_le_sum
    intro i _
    split_ifs with hi
    · simp [hi, overlap_zero hV]
    · exact mul_nonneg (hΛ i) (by unfold overlap; positivity)
  have upper := norm_sum_le univ (fun d => (spectralWeight V d : ℂ) *
    labelledSymbol shift (fun i => Λ i) d * residueChar Q (-(d*x)))
  rw [h] at upper
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at upper
  simpa only [norm_mul, char_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg V _)] using le_trans (lower.trans (le_abs_self _)) upper

private theorem spectral_energy (shift : ι → ZMod Q) (H : ι → ℂ) (X : Finset (ZMod Q)) :
    ((∑ d, spectralWeight X d * ‖labelledSymbol shift H d‖^2 : ℝ) : ℂ) =
      ∑ i, ∑ j, H i * starRingEnd ℂ (H j) * overlap X (shift i-shift j) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, labelledSymbol, normSq_sum, map_mul, mul_sum]
  have factor (d : ZMod Q) (i j : ι) :
      (spectralWeight X d : ℂ) * (H i * residueChar Q (d*shift i) *
        (starRingEnd ℂ (H j) * starRingEnd ℂ (residueChar Q (d*shift j)))) =
      H i * starRingEnd ℂ (H j) * ((spectralWeight X d : ℂ) *
        residueChar Q (d*(shift i-shift j))) := by rw [char_sub]; ring
  simp_rw [factor]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [← mul_sum, weight_transform]

private theorem overlap_neg (X : Finset (ZMod Q)) (z : ZMod Q) : overlap X (-z) = overlap X z := by
  have h := congrArg (starRingEnd ℂ) (weight_transform X z)
  simp only [map_sum, map_mul, Complex.conj_ofReal, residueChar_conj, ← mul_neg] at h
  rw [weight_transform] at h
  exact Complex.ofReal_injective h

private theorem schur_energy (shift : ι → ZMod Q) {Λ : ι → ℝ} {H : ι → ℂ}
    (hb : RecoveryBudget Λ H) (X : Finset (ZMod Q)) :
    ∃ x : ZMod Q, ∑ d, spectralWeight X d * ‖labelledSymbol shift H d‖^2 ≤
      ∑ z, shiftMass shift Λ z * overlap X (x-z) := by
  let K (i j : ι) := overlap X (shift i-shift j)
  let c (i : ι) := ‖H i‖^2 / Λ i
  have Ksym (i j : ι) : K i j = K j i := by
    simpa only [K, neg_sub] using (overlap_neg X (shift i-shift j)).symm
  have Kn (i j : ι) : 0 ≤ K i j := by dsimp [K, overlap]; positivity
  have am (i j : ι) : 2 * ‖H i‖ * ‖H j‖ ≤ c i * Λ j + c j * Λ i := by
    rcases (hb.nonneg i).eq_or_lt with hi | hi
    · simp [c, ← hi, hb.supported i hi.symm]
    rcases (hb.nonneg j).eq_or_lt with hj | hj
    · simp [c, ← hj, hb.supported j hj.symm]
    dsimp [c]
    field_simp
    nlinarith only [sq_nonneg (‖H i‖ * Λ j - ‖H j‖ * Λ i)]
  let row (x : ZMod Q) := ∑ i, Λ i * overlap X (x-shift i)
  obtain ⟨x, _, hx⟩ := exists_max_image univ row univ_nonempty
  refine ⟨x, ?_⟩
  rw [mass_sum]
  change _ ≤ row x
  have bound := norm_sum_le univ (fun i => ∑ j, H i * starRingEnd ℂ (H j) * (K i j : ℂ))
  rw [← spectral_energy shift H X, Complex.norm_real, Real.norm_eq_abs] at bound
  have absbound := (le_abs_self _).trans (bound.trans (sum_le_sum fun i _ => norm_sum_le _ _))
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Kn _ _)] at absbound
  refine absbound.trans ?_
  have swap : (∑ i, ∑ j, c j * Λ i * K i j) = ∑ i, ∑ j, c i * Λ j * K i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Ksym]
  have dbl := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    sum_le_sum (s := (univ : Finset ι)) fun j _ => mul_le_mul_of_nonneg_right (am i j) (Kn i j)
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at dbl
  have swap' : (∑ i, ∑ j, c j * (Λ i * K i j)) = ∑ i, c i * row (shift i) := by
    simpa only [mul_assoc, ← mul_sum, row, K] using swap
  change _ ≤ (∑ i, c i * row (shift i)) + _ at dbl
  rw [swap'] at dbl
  have rpos : 0 ≤ row x := sum_nonneg fun i _ => mul_nonneg (hb.nonneg i) (by unfold overlap; positivity)
  have hbnd := calc
    (∑ i, c i * row (shift i)) ≤ ∑ i, c i * row x := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hx _ (mem_univ _)) (div_nonneg (sq_nonneg _) (hb.nonneg i))
    _ = (∑ i, c i) * row x := (sum_mul ..).symm
    _ ≤ 1 * row x := mul_le_mul_of_nonneg_right hb.cost rpos
  simp only [mul_assoc, ← mul_sum]
  linarith

private theorem jensen_eight (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    (∑ i, w i * v i)^8 ≤ ∑ i, w i * v i ^ 8 := by
  have js (f : ι → ℝ) : (∑ i, w i * f i)^2 ≤ ∑ i, w i * f i ^ 2 := by
    let a := ∑ i, w i * f i
    have h := sum_nonneg (s := univ) fun i _ => mul_nonneg (hw i) (sq_nonneg (f i - a))
    simp_rw [show ∀ i, w i * (f i - a)^2 = w i * f i^2 - 2 * (w i * f i) * a + w i * a^2
      by intro i; ring, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hn] at h
    change a ^ 2 ≤ _
    change 0 ≤ _ - 2 * a * a + 1 * a^2 at h
    linarith
  have h₂ := pow_le_pow_left₀ (sq_nonneg _) (js v) 2
  have h₄ := h₂.trans (js (fun i => v i ^ 2))
  have h₈ := (pow_le_pow_left₀ (sq_nonneg _) h₄ 2).trans (js (fun i => (v i ^ 2)^2))
  simpa only [← pow_mul] using h₈

private theorem diag_mean {X : Finset (ZMod Q)} (hX : X.Nonempty) (h : ZMod Q → ℝ)
    (hs : ∀ d, 0 < setAmplitude X d → 0 < h d)
    {L : ℝ} (hL : 0 < L) (hd : ∑ d, (setAmplitude X d / h d)^2 ≤ L) :
    (Q / (X.card : ℝ)) / L ≤ ∑ d, spectralWeight X d * h d ^ 2 := by
  let N := Q / (X.card : ℝ)
  let A := setAmplitude X
  have hq : (0:ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hc : (0:ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hn' : 0 < N := div_pos hq hc
  have mass (d : ZMod Q) : A d ^ 2 = N * spectralWeight X d := by
    dsimp [A, N, setAmplitude, spectralWeight]
    field_simp
  have tot : ∑ d, A d^2 = N := by simp_rw [mass, ← mul_sum, weight_sum hX, mul_one]
  have cancel (d : ZMod Q) : A d / h d * (A d * h d) = A d^2 := by
    rcases (show 0 ≤ A d from div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)).eq_or_lt with ha | ha
    · simp [← ha]
    · field_simp [(hs d ha).ne']
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun d => A d / h d) (fun d => A d * h d)
  simp_rw [cancel, tot, mul_pow, mass, mul_assoc, ← mul_sum] at cs
  have en : 0 ≤ ∑ d, spectralWeight X d * h d^2 :=
    sum_nonneg fun d _ => mul_nonneg (weight_nonneg _ _) (sq_nonneg _)
  have bnd := cs.trans (mul_le_mul_of_nonneg_right hd (mul_nonneg hn'.le en))
  apply (div_le_iff₀ hL).mpr
  nlinarith only [bnd, hn']

/-- A diagonal budget forces a large atom in shift space. With grid size `2^m`, a free
cube of size `2^(m-k)` and budget `2^(m/2)`, the numerator is `2^(8*(k-m/2))`. -/
theorem precond_diag_forces_atom (shift : ι → ZMod Q) {Λ : ι → ℝ} {H : ι → ℂ}
    (hb : RecoveryBudget Λ H) (hΛ : ∑ i, Λ i = 1) {X : Finset (ZMod Q)} (hX : X.Nonempty)
    (hs : ∀ d, 0 < setAmplitude X d → 0 < ‖labelledSymbol shift H d‖)
    {L : ℝ} (hL : 0 < L) (hd : ∑ d, (setAmplitude X d / ‖labelledSymbol shift H d‖)^2 ≤ L) :
    let r := Q / (X.card : ℝ) / L
    let energy := ∑ d, spectralWeight X d * ‖labelledSymbol shift H d‖^2
    r ≤ energy ∧ (∃ x, energy ≤ ∑ z, shiftMass shift Λ z * overlap X (x-z)) ∧
      ∃ z, r^8 / (∑ v, overlap X v ^ 8) ≤ shiftMass shift Λ z := by
  have lo := diag_mean hX _ hs hL hd
  obtain ⟨x, hx⟩ := schur_energy shift hb X
  refine ⟨lo, ⟨x, hx⟩, ?_⟩
  let w := shiftMass shift Λ
  have hw (z) : 0 ≤ w z := sum_nonneg fun i _ => by split <;> simp [hb.nonneg]
  have hn : ∑ z, w z = 1 := by simpa only [mul_one, hΛ, w] using mass_sum shift Λ (fun _ => 1)
  obtain ⟨z, _, hz⟩ := exists_max_image univ w univ_nonempty
  refine ⟨z, ?_⟩
  have hpos : 0 < ∑ v, overlap X v^8 := sum_pos' (fun _ _ => by positivity)
    ⟨0, mem_univ _, by simp [overlap_zero hX]⟩
  apply (div_le_iff₀ hpos).mpr
  calc
    _ ≤ (∑ v, w v * overlap X (x-v))^8 := pow_le_pow_left₀ (by positivity) (lo.trans hx) 8
    _ ≤ ∑ v, w v * overlap X (x-v)^8 := jensen_eight w _ hw hn
    _ ≤ ∑ v, w z * overlap X (x-v)^8 := sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (hz _ (mem_univ v)) (by positivity)
    _ = _ := by
      rw [← mul_sum]
      exact congrArg (w z * ·) ((Equiv.subLeft x).sum_comp (fun v => overlap X v ^ 8))

/-! ## Entropy elimination -/

/-- Shannon entropy of finite weights, using natural logarithms and the zero-mass convention. -/
noncomputable def entropy (p : ι → ℝ) : ℝ := -∑ i, p i * Real.log (p i)

private theorem log_sum (p w v : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 < p i → 0 < w i ∧ Real.log (w i) = v i) :
    0 < ∑ i, w i ∧ entropy p + ∑ i, p i * v i ≤ Real.log (∑ i, w i) := by
  obtain ⟨i, _, hi⟩ := (sum_pos_iff_of_nonneg (s := univ) (fun i _ => hp i)).mp
    (show 0 < ∑ i, p i by rw [hn]; norm_num)
  let W := ∑ i, w i
  have hW : 0 < W := sum_pos' (fun i _ => hw i) ⟨i, mem_univ _, (hs i hi).1⟩
  refine ⟨hW, ?_⟩
  have step (j : ι) : p j * v j - p j * Real.log (p j) - p j * Real.log W ≤ w j / W - p j := by
    rcases (hp j).eq_or_lt with h | h
    · simpa [← h] using div_nonneg (hw j) hW.le
    obtain ⟨hw', hv⟩ := hs j h
    have l := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (div_pos (div_pos hw' hW) h)) h.le
    rw [Real.log_div (div_pos hw' hW).ne' h.ne', Real.log_div hw'.ne' hW.ne', hv,
      mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at l
    linarith
  have total := sum_le_sum (s := univ) (fun i _ => step i)
  simp only [sum_sub_distrib, ← sum_mul, ← sum_div, hn, one_mul] at total
  change _ ≤ W / W - 1 at total
  rw [div_self hW.ne'] at total
  unfold entropy
  change _ ≤ Real.log W
  linarith

/-- Eliminating a positive amplitude on its support by three finite log-sum inequalities.
The two marginal applications cancel the joint contribution of `log f` exactly. -/
theorem fourFactor_logSum_entropy_lower (A B f : ZMod Q → ℝ) (P : ZMod Q × ZMod Q → ℝ)
    (hp : ∀ t, 0 ≤ P t) (hn : ∑ t, P t = 1) (hf : ∀ d, 0 ≤ f d)
    (hfpos : ∀ d, 0 < A d → 0 < f d)
    (hs : ∀ d e, 0 < P (d,e) → 0 < A d ∧ 0 < A e ∧ 0 < B (d-e)) :
    let X := fun d => ∑ e, P (d,e)
    let Y := fun e => ∑ d, P (d,e)
    entropy P + entropy X / 2 + entropy Y / 2 +
        ∑ d, ∑ e, P (d,e) * Real.log (A d^2 * A e^2 * B (d-e)^2) ≤
      Real.log ((∑ d, ∑ e, f d * f e * B (d-e)^2) *
        ∑ d with 0 < A d, A d^4 / f d^2) := by
  classical
  let X (d) := ∑ e, P (d,e)
  let Y (e) := ∑ d, P (d,e)
  let w (t : ZMod Q × ZMod Q) := f t.1 * f t.2 * B (t.1-t.2)^2
  let g (d) := if 0 < A d then A d^4 / f d^2 else 0
  let v (d) := 4 * Real.log (A d) - 2 * Real.log (f d)
  have hg (d) : 0 ≤ g d := by dsimp [g]; split <;> positivity
  have gv (d) (h : 0 < A d) : 0 < g d ∧ Real.log (g d) = v d := by
    simp only [g, ite_eq_left h]
    exact ⟨div_pos (pow_pos h _) (pow_pos (hfpos d h) _), by
      rw [Real.log_div (pow_ne_zero _ h.ne') (pow_ne_zero _ (hfpos d h).ne'), Real.log_pow,
        Real.log_pow]; rfl⟩
  obtain ⟨hw, hj⟩ := log_sum P w
    (fun t => Real.log (f t.1) + Real.log (f t.2) + 2 * Real.log (B (t.1-t.2))) hp hn
    (fun t => mul_nonneg (mul_nonneg (hf _) (hf _)) (sq_nonneg _)) (by
      rintro ⟨d,e⟩ h
      obtain ⟨ha,hb,hc⟩ := hs d e h
      have h₁ := hfpos _ ha
      have h₂ := hfpos _ hb
      exact ⟨mul_pos (mul_pos h₁ h₂) (sq_pos_of_pos hc), by
        simp only [w, Real.log_mul (mul_pos h₁ h₂).ne' (pow_ne_zero _ hc.ne'),
          Real.log_mul h₁.ne' h₂.ne', Real.log_pow, Nat.cast_ofNat]⟩)
  have xsum : ∑ d, X d = 1 := (Fintype.sum_prod_type P).symm.trans hn
  have ysum : ∑ e, Y e = 1 := sum_comm.trans xsum
  obtain ⟨hG, hx⟩ := log_sum X g v (fun d => sum_nonneg fun e _ => hp (d,e)) xsum hg (by
    intro d hd
    obtain ⟨e, _, he⟩ := (sum_pos_iff_of_nonneg (s := univ) (fun e _ => hp (d,e))).mp hd
    exact gv d (hs d e he).1)
  have hy := (log_sum Y g v (fun e => sum_nonneg fun d _ => hp (d,e)) ysum hg (by
    intro e he
    obtain ⟨d, _, hd⟩ := (sum_pos_iff_of_nonneg (s := univ) (fun d _ => hp (d,e))).mp he
    exact gv e (hs d e hd).2.1)).2
  rw [sum_filter]
  change entropy P + entropy X / 2 + entropy Y / 2 + _ ≤
    Real.log ((∑ d, ∑ e, w (d,e)) * ∑ d, g d)
  rw [← Fintype.sum_prod_type w, Real.log_mul hw.ne' hG.ne']
  simp only [X, Y, sum_mul] at hx hy
  rw [sum_comm (f := fun e d => P (d,e) * v e)] at hy
  rw [Fintype.sum_prod_type] at hj
  have combine (d e : ZMod Q) :
      P (d,e) * Real.log (A d^2 * A e^2 * B (d-e)^2) =
        P (d,e) * (Real.log (f d) + Real.log (f e) + 2 * Real.log (B (d-e))) +
        P (d,e) * v d / 2 + P (d,e) * v e / 2 := by
    rcases (hp (d,e)).eq_or_lt with he | he
    · simp [← he]
    obtain ⟨h₁,h₂,h₃⟩ := hs d e he
    rw [Real.log_mul (mul_pos (sq_pos_of_pos h₁) (sq_pos_of_pos h₂)).ne'
      (pow_ne_zero _ h₃.ne'), Real.log_mul (pow_ne_zero _ h₁.ne') (pow_ne_zero _ h₂.ne')]
    simp only [Real.log_pow, Nat.cast_ofNat, v]
    ring
  simp_rw [combine, sum_add_distrib, ← sum_div]
  linarith

/-! ## Binary assignments and the four-factor Gram bound -/

open private sum_two_pow_lt_of_subset_range testBit_sum_two_pow from ShorResearch.ScatteredReadout
open private wave avg_sum_phase norm_bitAverage maskWord mask_length mask_count sum_parity
  avg_step avg_zero from ShorResearch.ReadoutPhaseTransition

private def assignment (m : ℕ) (S : Finset ℕ) : ZMod (2^m) :=
  ((∑ j ∈ S, 2^j : ℕ) : ZMod (2^m))

/-- Residues whose binary digits are supported on the indicated positions. -/
def digitSet (m : ℕ) (S : Finset ℕ) : Finset (ZMod (2^m)) := S.powerset.image (assignment m)

private theorem assign_inj {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range m) :
    Set.InjOn (assignment m) S.powerset := by
  intro U hU V hV he
  have h := congrArg ZMod.val he
  simp only [assignment, ZMod.val_natCast_of_lt (sum_two_pow_lt_of_subset_range
    ((mem_powerset.mp hU).trans hS)), ZMod.val_natCast_of_lt (sum_two_pow_lt_of_subset_range
    ((mem_powerset.mp hV).trans hS))] at h
  ext j
  simpa only [testBit_sum_two_pow, decide_eq_decide] using congrArg (fun n : ℕ => n.testBit j) h

/-- The assignment set has one element for every subset of its digit positions. -/
theorem digitSet_card {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range m) :
    (digitSet m S).card = 2^S.card := (card_image_of_injOn (assign_inj hS)).trans (card_powerset S)

/-- The repository cosine product takes the fixed positions as its mask argument. -/
theorem setAmplitude_eq_freqCosProd {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range m)
    (d : ZMod (2^m)) : setAmplitude (digitSet m S) d = freqCosProd m (range m \ S) d.val := by
  have hw : residueChar (2^m) d = wave m (d.val : ℤ) := by
    rw [← residueChar_val, ShorResearch.WhiteBoxAlgebraBarriers.addChar, wave]
    push_cast
    rfl
  have term (T : Finset ℕ) : residueChar (2^m) (d * assignment m T) =
      wave m (d.val : ℤ) ^ (∑ j ∈ T, 2^j : ℕ) := by
    rw [← hw, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
    rfl
  have normAvg := norm_bitAverage (m := m) (range m \ S) (d.val : ℤ)
  rw [Finset.sdiff_sdiff_eq_self hS] at normAvg
  unfold setAmplitude
  rw [digitSet_card hS, digitSet, sum_image (assign_inj hS)]
  simp_rw [term, avg_sum_phase]
  rw [norm_mul, norm_pow, Complex.norm_ofNat, Nat.cast_pow, Nat.cast_ofNat, normAvg,
    Int.natAbs_natCast, mul_div_cancel_left₀ _ (by positivity)]

private theorem weighted_test {κ : Type*} [Fintype κ] {Λ : κ → ℝ} {H : κ → ℂ}
    (hb : RecoveryBudget Λ H) (T : κ → ℂ) :
    ‖∑ i, H i * T i‖^2 ≤ ∑ i, Λ i * ‖T i‖^2 := by
  let r (i : κ) := Real.sqrt (Λ i)
  have hr (i) : r i ^ 2 = Λ i := Real.sq_sqrt (hb.nonneg i)
  have ident (i) : ‖H i‖ / r i * (r i * ‖T i‖) = ‖H i‖ * ‖T i‖ := by
    by_cases h : r i = 0
    · have hi : Λ i = 0 := by rw [← hr, h]; norm_num
      simp [hb.supported i hi]
    · field_simp
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖H i‖ / r i) (fun i => r i * ‖T i‖)
  simp_rw [ident, div_pow, mul_pow, hr] at cs
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ (fun i => H i * T i)) 2
  simp only [norm_mul] at hn
  exact (hn.trans cs).trans ((mul_le_mul_of_nonneg_right hb.cost
    (sum_nonneg fun i _ => mul_nonneg (hb.nonneg i) (sq_nonneg (‖T i‖)))).trans_eq (one_mul _))

private def diffShift (shift : ι → ZMod Q) (ij : ι × ι) := shift ij.1 - shift ij.2

private noncomputable def pairWeight (H : ι → ℂ) (ij : ι × ι) := H ij.1 * starRingEnd ℂ (H ij.2)

private theorem pair_symbol (shift : ι → ZMod Q) (H : ι → ℂ) (d : ZMod Q) :
    labelledSymbol (diffShift shift) (pairWeight H) d = (‖labelledSymbol shift H d‖^2 : ℝ) := by
  simp only [labelledSymbol, normSq_sum, Fintype.sum_prod_type, diffShift, pairWeight, map_mul, char_sub]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem pair_budget {Λ : ι → ℝ} {H : ι → ℂ} (hb : RecoveryBudget Λ H) :
    RecoveryBudget (fun ij : ι × ι => Λ ij.1 * Λ ij.2) (pairWeight H) := by
  refine ⟨fun t => mul_nonneg (hb.nonneg _) (hb.nonneg _), ?_, ?_⟩
  · rintro ⟨i,j⟩ h
    rcases mul_eq_zero.mp h with hi | hj
    · simp [pairWeight, hb.supported i hi]
    · simp [pairWeight, hb.supported j hj]
  · have hn : 0 ≤ recoveryCost Λ H := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hb.nonneg i)
    calc
      _ = recoveryCost Λ H * recoveryCost Λ H := by
        simp only [recoveryCost, Fintype.sum_prod_type, pairWeight, norm_mul, Complex.norm_conj,
          mul_pow, mul_div_mul_comm, ← mul_sum, ← sum_mul]
      _ ≤ 1 := by simpa using mul_le_mul hb.cost hb.cost hn zero_le_one

private noncomputable def polynomial (a : ZMod Q → ℝ) (z : ZMod Q) : ℂ :=
  ∑ d, (a d : ℂ) * residueChar Q (d*z)

private theorem tensor_test (shift : ι → ZMod Q) {Λ : ι → ℝ} {H : ι → ℂ}
    (hb : RecoveryBudget Λ H) (a : ZMod Q → ℝ) (x : ZMod Q) :
    ‖polynomial (fun d => a d * ‖labelledSymbol shift H d‖^2) x‖^2 ≤
      ∑ ij : ι × ι, (Λ ij.1 * Λ ij.2) * ‖polynomial a (x+diffShift shift ij)‖^2 := by
  refine le_trans (le_of_eq ?_) (weighted_test (pair_budget hb) _)
  congr 2
  simp only [polynomial, Complex.ofReal_mul]
  simp_rw [← pair_symbol shift H]
  simp only [labelledSymbol, mul_sum, sum_mul,
    mul_add, AddChar.map_add_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun ij _ => sum_congr rfl fun d _ => by ring

private theorem energy_identity {κ : Type*} [Fintype κ] (s : κ → ZMod Q) (w : κ → ℝ)
    (a : ZMod Q → ℝ) :
    ((∑ i, w i * ‖polynomial a (s i)‖^2 : ℝ) : ℂ) =
      ∑ d, ∑ e, (a d : ℂ) * a e * labelledSymbol s (fun i => w i) (d-e) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, polynomial, normSq_sum, map_mul,
    Complex.conj_ofReal, labelledSymbol, mul_sum]
  have term (i : κ) (d e : ZMod Q) :
      (w i : ℂ) * (a d * residueChar Q (d*s i) * (a e * starRingEnd ℂ (residueChar Q (e*s i)))) =
      a d * a e * (w i * residueChar Q ((d-e)*s i)) := by
    rw [mul_comm (d-e), char_sub, mul_comm (s i) d, mul_comm (s i) e]
    ring
  simp_rw [term]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem product_symbol {κ : Type*} [Fintype κ] (s : κ → ZMod Q) (t : ι → ZMod Q)
    (w : κ → ℝ) (v : ι → ℝ) (d : ZMod Q) :
    labelledSymbol (fun i : κ × ι => s i.1 + t i.2) (fun i => (w i.1 * v i.2 : ℝ)) d =
      labelledSymbol s (fun i => w i) d * labelledSymbol t (fun j => v j) d := by
  simp only [labelledSymbol, Fintype.sum_prod_type, Complex.ofReal_mul, mul_add,
    AddChar.map_add_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem pair_mass_symbol (shift : ι → ZMod Q) (Λ : ι → ℝ) (d : ZMod Q) :
    labelledSymbol (diffShift shift) (fun ij => (Λ ij.1 * Λ ij.2 : ℝ)) d =
      (‖labelledSymbol shift (fun i => Λ i) d‖^2 : ℝ) := by
  rw [← pair_symbol]
  congr 1
  funext i
  simp [pairWeight]

private theorem set_symbol (V : Finset (ZMod Q)) (d : ZMod Q) :
    ‖labelledSymbol (fun j : V => (j : ZMod Q)) (fun _ => ((V.card : ℂ)⁻¹)) d‖ =
      setAmplitude V d := by
  rw [labelledSymbol, ← mul_sum, norm_mul, norm_inv, Complex.norm_natCast, setAmplitude]
  rw [Finset.sum_coe_sort V (fun x => residueChar Q (d*x)), div_eq_inv_mul]

private theorem gram_test (shift : ι → ZMod Q) {Λ : ι → ℝ} {H : ι → ℂ}
    (hb : RecoveryBudget Λ H) (a : ZMod Q → ℝ) (V : Finset (ZMod Q)) :
    let f := fun d => a d * ‖labelledSymbol shift H d‖^2
    (∑ d, ∑ e, f d * f e * setAmplitude V (d-e)^2) ≤
      ∑ d, ∑ e, a d * a e * setAmplitude V (d-e)^2 * ‖labelledSymbol shift (fun i => Λ i) (d-e)‖^2 := by
  let s := diffShift (fun j : V => (j : ZMod Q))
  let w (_ : V × V) := ((V.card : ℝ)⁻¹) * (V.card : ℝ)⁻¹
  let v (ij : ι × ι) := Λ ij.1 * Λ ij.2
  let f (d) := a d * ‖labelledSymbol shift H d‖^2
  have sym (d) : labelledSymbol s (fun j => w j) d = (setAmplitude V d^2 : ℝ) := by
    have h := pair_mass_symbol (fun j : V => (j : ZMod Q)) (fun _ => (V.card : ℝ)⁻¹) d
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, set_symbol, s, w] using h
  have left := energy_identity s w f
  simp_rw [sym] at left
  have right := energy_identity (fun ij : (V × V) × (ι × ι) => s ij.1 + diffShift shift ij.2)
    (fun ij => w ij.1 * v ij.2) a
  simp_rw [product_symbol s (diffShift shift) w v, sym] at right
  simp only [v, pair_mass_symbol, Fintype.sum_prod_type, mul_assoc, ← mul_sum] at right
  have bound := sum_le_sum (s := (univ : Finset (V × V))) (fun i _ => mul_le_mul_of_nonneg_left
    (tensor_test shift hb a (s i)) (show 0 ≤ w i by dsimp [w]; positivity))
  have h₁ : (∑ i, w i * ‖polynomial f (s i)‖^2) = ∑ d, ∑ e, f d * f e * setAmplitude V (d-e)^2 := by
    exact_mod_cast left
  change (∑ d, ∑ e, f d * f e * setAmplitude V (d-e)^2) ≤ _
  rw [← h₁]
  refine bound.trans_eq ?_
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc,
    Fintype.sum_prod_type, mul_sum] using right

private theorem power_id {A h : ℝ} (ha : 0 < A) (hh : 0 < h) (u : ℝ) :
    (A/h)^u * h^2 = A^u * h^(2-u) ∧
    A^4 / (A^u * h^(2-u))^2 = (A/h)^(4-2*u) := by
  constructor
  · rw [Real.div_rpow ha.le hh.le, Real.rpow_sub hh, Real.rpow_two]
    ring
  · rw [Real.div_rpow ha.le hh.le, mul_pow, ← Real.rpow_mul_natCast ha.le,
      ← Real.rpow_mul_natCast hh.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (2-u)*2 = 4-2*u by ring, mul_comm u 2, Real.rpow_sub ha, Real.rpow_ofNat]
    ring

/-- Gram lower bound with an arbitrary complex labelled recovery of cost at most one.
The amplitude vanishes off its support, including at the exponent-zero endpoint. -/
theorem precond_fourFactor_gram_lower {n : ℕ} (G : Finset ℕ) (hG : G ⊆ range n)
    (shift : ι → ZMod (2^n)) {Λ : ι → ℝ} {H : ι → ℂ} (hb : RecoveryBudget Λ H)
    (hs : ∀ d : ZMod (2^n), 0 < freqCosProd n G d.val → 0 < ‖labelledSymbol shift H d‖)
    (u : ℝ) :
    let A := fun d : ZMod (2^n) => freqCosProd n G d.val
    let B := fun d : ZMod (2^n) => freqCosProd n (range n \ G) d.val
    let h := fun d => ‖labelledSymbol shift H d‖
    let D := fun d => A d / h d
    let f := fun d => if 0 < A d then A d ^ u * h d ^ (2-u) else 0
    (∑ d, ∑ e, f d * f e * B (d-e)^2) * (∑ d with 0 < A d, A d^4 / f d^2) ≤
      (∑ d, ∑ e, D d^u * D e^u * B (d-e)^2 * ‖labelledSymbol shift (fun i => Λ i) (d-e)‖^2) *
        (∑ d, D d^(4-2*u)) := by
  dsimp only
  let A (d : ZMod (2^n)) := freqCosProd n G d.val
  let h (d) := ‖labelledSymbol shift H d‖
  let D (d) := A d / h d
  let a (d) := if 0 < A d then D d ^ u else 0
  let f (d) := if 0 < A d then A d ^ u * h d ^ (2-u) else 0
  have hA (d) : 0 ≤ A d := prod_nonneg fun _ _ => abs_nonneg _
  have hD (d) : 0 ≤ D d := div_nonneg (hA d) (norm_nonneg _)
  have ha (d) : 0 ≤ a d := by dsimp [a]; split <;> positivity
  have leD (d) : a d ≤ D d ^ u := by dsimp [a]; split <;> first | exact le_rfl | exact Real.rpow_nonneg (hD _) _
  have hf (d) : a d * h d ^ 2 = f d := by
    by_cases hd : 0 < A d
    · simpa only [a, f, ite_eq_left hd, D] using (power_id hd (hs d hd) u).1
    · simp [a, f, hd]
  have hj := gram_test shift hb a (digitSet n G)
  dsimp only at hj
  change (∑ d, ∑ e, (a d * h d^2) * (a e * h e^2) * _) ≤ _ at hj
  simp_rw [hf, setAmplitude_eq_freqCosProd hG] at hj
  apply mul_le_mul
  · refine hj.trans (sum_le_sum fun d _ => sum_le_sum fun e _ => ?_)
    gcongr
    all_goals first | exact leD _ | exact ha _ | exact Real.rpow_nonneg (hD _) _
  · rw [sum_filter]
    apply sum_le_sum
    intro d _
    by_cases hd : 0 < A d
    · change (if 0 < A d then A d^4 / f d^2 else 0) ≤ D d^(4-2*u)
      rw [ite_eq_left hd, show f d = _ by exact ite_eq_left hd]
      exact (power_id hd (hs d hd) u).2.le
    · change (if 0 < A d then _ else 0) ≤ D d^_
      rw [ite_eq_right hd]
      exact Real.rpow_nonneg (hD _) _
  · exact sum_nonneg fun d _ => div_nonneg (by positivity) (sq_nonneg _)
  · apply sum_nonneg
    intro d _
    apply sum_nonneg
    intro e _
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hD d) u)
      (Real.rpow_nonneg (hD e) u)) (sq_nonneg _)) (sq_nonneg _)

/-! ## Mechanical words and their Fourier moments -/

/-- The number of queried digits in a repeated mechanical period. -/
theorem mechanicalMask_card {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) (t : ℕ) :
    (mechanicalMask a b t).card = a*t := by
  let v (n : ℕ) := n*a/b
  have hm : Monotone v := fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  have step (n) : v (n+1) ≤ v n + 1 := by
    change (n+1)*a/b ≤ n*a/b + 1
    rw [Nat.add_mul, Nat.one_mul]
    calc
      _ ≤ (n*a+b)/b := Nat.div_le_div_right (Nat.add_le_add_left hab _)
      _ = _ := Nat.add_div_right _ hb
  have term (n) : (if v n < v (n+1) then 1 else 0) = v (n+1) - v n := by
    have := hm (Nat.le_succ n)
    have := step n
    split <;> omega
  rw [mechanicalMask, card_filter]
  change (∑ n ∈ range (b*t), if v n < v (n+1) then 1 else 0) = _
  simp_rw [term, sum_range_tsub hm]
  simp [v, Nat.mul_assoc, Nat.mul_div_cancel_left _ hb, Nat.mul_comm t a]

/-- The fourth-to-second moment ratio in the two-bit mechanical word when the
complement is passed as the fixed mask argument. -/
theorem complemented_mask_two_bit_moment :
    let F := mechanicalMask 1 2 1
    let A := freqCosProd 2 (range 2 \ F)
    (∑ d ∈ range 4, A d^4) / (∑ d ∈ range 4, A d^2) = 1 := by
  have bits : range 2 \ (range 2 \ mechanicalMask 1 2 1) = {1} := by decide
  dsimp only
  simp only [freqCosProd, bits, prod_singleton]
  norm_num [sum_range_succ, show Real.pi * 3 / 2 = Real.pi / 2 + 1 * Real.pi by ring,
    Real.cos_add_pi]

/-- The piecewise affine exponent test for a mechanical density in the ceiling interval.
The uniform margin leaves room for the constant losses in the norm estimates. -/
theorem ceiling_affine_margin {ρ u : ℝ} (hρ : 99/200 ≤ ρ) (hu : u ∈ Set.Icc 1 2) :
    let amp := u*ρ + (u-1)*(206/1000)
    let env := (2-u)*(1-ρ) - 49/1000 + (3-2*u)*(if u ≤ 3/2 then 3/40 else 1/5)
    1001/1000 ≤ amp + max 0 env := by
  dsimp only
  have hp := mul_nonneg (show 0 ≤ u-1 by linarith [hu.1]) (sub_nonneg.mpr hρ)
  by_cases h : u ≤ 3/2
  · rw [ite_eq_left h]
    refine le_trans ?_ (add_le_add_right (le_max_right _ _) _)
    nlinarith [hu.1]
  · rw [ite_eq_right h]
    by_cases h' : u ≤ 861/500
    · refine le_trans ?_ (add_le_add_right (le_max_right _ _) _)
      nlinarith
    · refine le_trans ?_ (add_le_add_right (le_max_left _ _) _)
      nlinarith [mul_nonneg (show 0 ≤ u by linarith [hu.1]) (sub_nonneg.mpr hρ)]

private def blocks : List Bool → List Bool
  | [] => []
  | false :: l => true :: false :: blocks l
  | true :: l => true :: false :: false :: blocks l

private theorem word_runs {a b : ℕ} (hb : 0 < b) (ha : 0 < a)
    (h₂ : 2*a ≤ b) (h₃ : b ≤ 3*a) (t : ℕ) :
    ∃ l, maskWord (mechanicalMask a b t) (b*t) = blocks l := by
  let v (n : ℕ) := n*a/b
  let F := mechanicalMask a b t
  have mem (j) (hj : j < b*t) : j ∈ F ↔ v j < v (j+1) := by simp [F, mechanicalMask, hj, v]
  have sep (n) : v (n+2) ≤ v n + 1 := by
    calc
      _ ≤ (n*a+b)/b := Nat.div_le_div_right (by rw [Nat.add_mul]; omega)
      _ = _ := Nat.add_div_right _ hb
  have gap (n) : v n + 1 ≤ v (n+3) := by
    calc
      _ = (n*a+b)/b := (Nat.add_div_right _ hb).symm
      _ ≤ _ := Nat.div_le_div_right (by rw [Nat.add_mul]; omega)
  have zero : 0 ∉ F := by simp [F, mechanicalMask, Nat.div_eq_of_lt (by omega : a < b)]
  have adjacent (j) (hj : j+1 ∈ F) : j ∉ F := by
    have hj' := mem_range.mp (filter_subset _ _ hj)
    rw [mem _ hj'] at hj
    rw [mem _ (by omega)]
    change v (j+1) < v (j+2) at hj
    have := sep j
    omega
  have triple (j) (hj : j+2 < b*t) : j ∈ F ∨ j+1 ∈ F ∨ j+2 ∈ F := by
    rw [mem _ (by omega), mem _ (by omega), mem _ hj]
    change v j < v (j+1) ∨ v (j+1) < v (j+2) ∨ v (j+2) < v (j+3)
    have := gap j
    omega
  have cover (n : ℕ) : n ≤ b*t → (n=0 ∨ n-1 ∈ F) → ∃ l, maskWord F n = blocks l := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn he
      rcases n with _ | n
      · exact ⟨[], rfl⟩
      simp only [Nat.succ_ne_zero, false_or, Nat.add_one_sub_one] at he
      rcases n with _ | n
      · exact (zero he).elim
      have hn' := adjacent n he
      rcases n with _ | n
      · exact ⟨[false], by simp [blocks, maskWord, he, hn']⟩
      by_cases hm : n ∈ F
      · obtain ⟨l, hl⟩ := ih (n+1) (by omega) (by omega) (Or.inr (by simpa using hm))
        refine ⟨false::l, ?_⟩
        change decide _ :: decide _ :: maskWord F (n+1) = _
        rw [decide_eq_true he, decide_eq_false hn', hl]
        rfl
      · have prev : n=0 ∨ n-1 ∈ F := by
          cases n with
          | zero => exact Or.inl rfl
          | succ k =>
            have := triple k (by omega)
            simp only [Nat.add_one_sub_one]
            tauto
        obtain ⟨l, hl⟩ := ih n (by omega) (by omega) prev
        refine ⟨true::l, ?_⟩
        change decide _ :: decide _ :: decide _ :: maskWord F n = _
        rw [decide_eq_true he, decide_eq_false hn', decide_eq_false hm, hl]
        rfl
  apply cover _ le_rfl
  by_cases h : b*t = 0
  · exact Or.inl h
  · right
    rw [mem _ (by omega), Nat.sub_add_cancel (by omega), show v (b*t) = t*a by
      simp [v, Nat.mul_assoc, Nat.mul_div_cancel_left _ hb]]
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    calc
      _ < (b*t)*a := Nat.mul_lt_mul_of_pos_right (by omega) ha
      _ = _ := by ac_rfl

private noncomputable def digit (on : Bool) (x : ℝ) : ℝ :=
  if on then |Real.cos (Real.pi*x/2)| else 1

private noncomputable def wordValue (sel : Bool) : List Bool → ℝ → ℝ
  | [], _ => 1
  | b :: l, x => digit (b == sel) x * wordValue sel l (x/2)

private noncomputable def transfer (on : Bool) (p : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  digit on x ^ p * f (x/2) + digit on (x+1)^p * f ((x+1)/2)

private noncomputable def wordMoment (sel : Bool) (p : ℕ) : List Bool → ℝ → ℝ
  | [], _ => 1
  | b::l, x => transfer (b == sel) p (wordMoment sel p l) x

private theorem word_grid (sel : Bool) (p : ℕ) (l : List Bool) (x : ℝ) :
    (∑ d ∈ range (2^l.length), wordValue sel l ((d:ℝ)+x)^p) = wordMoment sel p l x := by
  induction l generalizing x with
  | nil => simp [wordValue, wordMoment]
  | cons b l ih =>
    simp only [List.length_cons, pow_succ', sum_parity, wordValue, mul_pow, wordMoment, transfer]
    have per (i e : ℕ) : digit (b == sel) ((2*i:ℝ)+e+x) = digit (b == sel) (x+e) := by
      unfold digit
      rw [show Real.pi*(2*i+e+x)/2 = Real.pi*(x+e)/2+i*Real.pi by ring,
        Real.cos_add_nat_mul_pi, abs_mul, abs_pow]
      norm_num
    push_cast
    simp_rw [show ∀ i : ℕ, digit (b == sel) (2*i+x) = digit (b == sel) x by
      intro i; simpa using per i 0, show ∀ i : ℕ, digit (b == sel) (2*i+1+x) =
      digit (b == sel) (x+1) by intro i; simpa using per i 1,
      show ∀ i : ℕ, (2*(i:ℝ)+x)/2 = i+x/2 by intro i; ring,
      show ∀ i : ℕ, (2*(i:ℝ)+1+x)/2 = i+(x+1)/2 by intro i; ring,
      sum_add_distrib, ← mul_sum, ih]

private theorem word_value_prod (sel : Bool) (F : Finset ℕ) (m : ℕ) (x : ℝ) :
    wordValue sel (maskWord F m) x = ∏ j ∈ range m,
      if decide (j ∈ F) = sel then |Real.cos (Real.pi*x / 2^(m-j))| else 1 := by
  induction m generalizing x with
  | zero => simp [maskWord, wordValue]
  | succ n ih =>
    rw [maskWord, wordValue, ih, prod_range_succ, mul_comm]
    congr 1
    · apply prod_congr rfl
      intro j hj
      rw [show n+1-j = (n-j)+1 by have := mem_range.mp hj; omega, pow_succ,
        show Real.pi*(x/2)/2^(n-j) = Real.pi*x/(2^(n-j)*2) by ring]
    · simp [digit]

private theorem mask_moment (sel : Bool) (F : Finset ℕ) (m p : ℕ) (hF : F ⊆ range m) :
    wordMoment sel p (maskWord F m) 0 = ∑ d ∈ range (2^m),
      (freqCosProd m (if sel then range m \ F else F) d)^p := by
  rw [← word_grid, mask_length]
  apply sum_congr rfl
  intro d _
  rw [add_zero, word_value_prod, freqCosProd]
  congr 1
  cases sel
  · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
    rw [← prod_filter]
    congr 1
    ext j
    simp
  · simp only [ite_true, decide_eq_true_eq, Finset.sdiff_sdiff_eq_self hF]
    rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hF]

private theorem transfer_const (on : Bool) (p : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    transfer on p (fun t => c * f t) x = c * transfer on p f x := by unfold transfer; ring

private theorem transfer_mono (on : Bool) (p : ℕ) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) (x : ℝ) :
    transfer on p f x ≤ transfer on p g x := by
  unfold transfer
  have hd (y) : 0 ≤ digit on y := by cases on <;> simp [digit]
  gcongr <;> first | exact h _ | exact pow_nonneg (hd _) _

private theorem transfer_free (p : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    transfer true p f x = |Real.cos (Real.pi*x/2)|^p * f (x/2) +
      |Real.sin (Real.pi*x/2)|^p * f ((x+1)/2) := by
  simp [transfer, digit, show Real.pi*(x+1)/2 = Real.pi*x/2+Real.pi/2 by ring,
    Real.cos_add_pi_div_two]

private theorem transfer_blank (p : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    transfer false p f x = f (x/2) + f ((x+1)/2) := by simp [transfer, digit]

private theorem four_one (x : ℝ) : transfer true 4 (fun _ => 1) x =
    (1 + Real.cos (Real.pi*x)^2)/2 := by
  rw [transfer_free, show Real.pi*x = 2*(Real.pi*x/2) by ring, Real.cos_two_mul]
  rw [show 2*(Real.pi*x/2)/2 = Real.pi*x/2 by ring]
  let t := Real.pi*x/2
  change |Real.cos t|^4 * 1 + |Real.sin t|^4 * 1 = _
  simp only [show ∀ r : ℝ, |r|^4 = (r^2)^2 by intro r; calc
    _ = (|r|^2)^2 := by ring
    _ = _ := by rw [sq_abs]]
  rw [Real.sin_sq]
  ring

private theorem four_two (x : ℝ) : transfer true 4 (transfer true 4 (fun _ => 1)) x =
    (3 + 5 * Real.cos (Real.pi*x)^2)/8 := by
  rw [transfer_free, four_one, four_one,
    show Real.pi*((x+1)/2) = Real.pi*(x/2)+Real.pi/2 by ring, Real.cos_add_pi_div_two,
    show Real.pi*(x/2) = Real.pi*x/2 by ring,
    show Real.pi*x = 2*(Real.pi*x/2) by ring, Real.cos_two_mul]
  rw [show 2*(Real.pi*x/2)/2 = Real.pi*x/2 by ring]
  let t := Real.pi*x/2
  change |Real.cos t|^4 * ((1+Real.cos t^2)/2) + |Real.sin t|^4*((1+(-Real.sin t)^2)/2) = _
  simp only [show ∀ r : ℝ, |r|^4 = (r^2)^2 by intro r; calc
    _ = (|r|^2)^2 := by ring
    _ = _ := by rw [sq_abs], neg_sq, Real.sin_sq]
  ring

private theorem blank_four (x : ℝ) :
    transfer false 4 (transfer true 4 (fun _ => 1)) x = 3/2 ∧
    transfer false 4 (transfer true 4 (transfer true 4 (fun _ => 1))) x = 11/8 := by
  constructor <;> simp only [transfer_blank, four_two, four_one,
    show Real.pi*((x+1)/2) = Real.pi*(x/2) + Real.pi/2 by ring,
    Real.cos_add_pi_div_two, neg_sq, Real.sin_sq] <;> ring

private theorem blank_one (x : ℝ) : transfer false 1 (transfer true 1 (fun _ => 1)) x ≤ 21/8 := by
  have row (y : ℝ) : dirichletAvg 1 y = transfer true 1 (fun _ => 1) y := by
    rw [avg_step 0 y, transfer_free]
    simp [avg_zero]
  have h := (dirichlet_avg_paired_max 1 (x/2)).1
  rw [show x/2+1/2 = (x+1)/2 by ring, row, row, row, transfer_free 1 _ (1/4)] at h
  rw [transfer_blank]
  norm_num only [pow_one, mul_one] at h
  have hθ : Real.pi * (1/4) / 2 = Real.pi/8 := by ring
  rw [hθ, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩), abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (by linarith [Real.pi_pos]))] at h
  have hs := Real.sin_two_mul (Real.pi/8)
  rw [show 2*(Real.pi/8) = Real.pi/4 by ring, Real.sin_pi_div_four] at hs
  have hs₂ : Real.sqrt 2 ≤ 10/7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have sum := Real.sin_sq_add_cos_sq (Real.pi/8)
  have bnd : Real.cos (Real.pi/8) + Real.sin (Real.pi/8) ≤ 21/16 := by
    apply (sq_le_sq₀ (add_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]))) (by norm_num : (0:ℝ) ≤ 21/16)).mp
    nlinarith only [sum, hs, hs₂]
  linarith

private theorem free_four (l : List Bool) (x : ℝ) :
    wordMoment false 4 (blocks l) x = (3/2)^l.count false * (11/8)^l.count true := by
  induction l generalizing x with
  | nil => simp [blocks, wordMoment]
  | cons b l ih =>
    let c : ℝ := (3/2)^l.count false * (11/8)^l.count true
    have ih' : wordMoment false 4 (blocks l) = fun y => c * (fun _ : ℝ => (1:ℝ)) y :=
      funext fun y => (ih y).trans (mul_one c).symm
    cases b
    · change transfer false 4 (transfer true 4 (wordMoment false 4 (blocks l))) x = _
      rw [ih', funext (transfer_const true 4 c _), transfer_const, (blank_four x).1]
      simp [c, pow_succ]
      ring
    · change transfer false 4 (transfer true 4 (transfer true 4 (wordMoment false 4 (blocks l)))) x = _
      rw [ih', funext (transfer_const true 4 c _), funext (transfer_const true 4 c _),
        transfer_const, (blank_four x).2]
      simp [c, pow_succ]
      ring

private theorem queried_bound {p : ℕ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c)
    (row : ∀ x, transfer false p (transfer true p (fun _ => 1)) x ≤ c)
    (l : List Bool) :
    wordMoment true p (blocks l) 0 ≤ (2:ℝ)^(l.count true + 1) * c^(l.length-1) := by
  have aux (s : List Bool) (x : ℝ) : wordMoment true p (false::blocks s) x ≤
      (2:ℝ)^(s.count true + 1) * c^s.length := by
    induction s generalizing x with
    | nil => norm_num [blocks, wordMoment, transfer_blank]
    | cons b s ih =>
      let k : ℝ := 2^(s.count true + 1) * c^s.length
      have h0 : 0 ≤ k := mul_nonneg (by positivity) (pow_nonneg hc _)
      have dbl (y) : transfer false p (wordMoment true p (false::blocks s)) y ≤ 2*k := by
        rw [transfer_blank]
        linarith [ih (y/2), ih ((y+1)/2)]
      have bound {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, f y ≤ C) :
          transfer false p (transfer true p f) x ≤ C*c := by
        calc
          _ ≤ transfer false p (transfer true p (fun y => C * (fun _ : ℝ => (1:ℝ)) y)) x :=
            transfer_mono _ _ (transfer_mono _ _ (fun y => by simpa using h y)) x
          _ = C * transfer false p (transfer true p (fun _ => 1)) x := by
            rw [funext (transfer_const true p C _), transfer_const]
          _ ≤ _ := mul_le_mul_of_nonneg_left (row x) hC
      cases b
      · simpa [blocks, wordMoment, k, pow_succ, mul_assoc] using bound h0 ih
      · have h := bound (C := 2*k) (by positivity) dbl
        change transfer false p (transfer true p _) x ≤ _
        refine h.trans_eq ?_
        simp [k, pow_succ]
        ring
  have start (f : ℝ → ℝ) : transfer true p f 0 = f 0 := by
    simp [transfer_free, hp.ne']
  cases l with
  | nil => norm_num [blocks, wordMoment]
  | cons b l =>
    cases b
    · simpa [blocks, wordMoment, start] using aux l 0
    · change transfer true p (transfer false p (wordMoment true p (false::blocks l))) 0 ≤ _
      rw [start, transfer_blank]
      simp only [zero_div, zero_add, List.length_cons, Nat.add_one_sub_one,
        List.count_cons_self, pow_succ]
      have h := add_le_add (aux l 0) (aux l (1/2))
      simp only [pow_succ] at h
      linarith

private theorem block_counts (l : List Bool) :
    (blocks l).count true = l.length ∧ l.length = l.count false + l.count true ∧
      (blocks l).length = 2*l.count false + 3*l.count true := by
  induction l with
  | nil => simp [blocks]
  | cons b l ih =>
    cases b <;> simp [blocks, ih.1, ih.2.2] <;> omega

/-- The free and queried spectra of a mechanical word have the exact free fourth
moment and the isolated-digit bounds on the two queried moments. -/
private theorem mechanical_spectral_moment_bounds (a b t : ℕ) (hd : 99*b ≤ 200*a) (hu : 2*a ≤ b) :
    let m := b*t
    let k := a*t
    let F := mechanicalMask a b t
    let A := freqCosProd m F
    let B := freqCosProd m (range m \ F)
    (∑ d ∈ range (2^m), A d^4) / (∑ d ∈ range (2^m), A d^2) =
        (3/4)^(3*k-m) * (11/16)^(m-2*k) ∧
    (∑ d ∈ range (2^m), B d^4) / (∑ d ∈ range (2^m), B d^2) ≤ (3/4)^(k-1) ∧
    (∑ d ∈ range (2^m), B d) / (∑ d ∈ range (2^m), B d^2) ≤ 2*(21/16)^k := by
  by_cases hz : b=0 ∨ t=0
  · rcases hz with rfl | rfl
    · have : a=0 := by omega
      subst a
      norm_num [mechanicalMask, freqCosProd]
    · norm_num [mechanicalMask, freqCosProd]
  have hb : 0 < b := by omega
  have ha : 0 < a := by omega
  let F := mechanicalMask a b t
  have hF : F ⊆ range (b*t) := filter_subset _ _
  have card := mechanicalMask_card hb (by omega : a ≤ b) t
  obtain ⟨l, hl⟩ := word_runs hb ha hu (by omega) t
  obtain ⟨hcnt, hsplit, hlen⟩ := block_counts l
  rw [← hl, mask_count, filter_mem_eq_inter, inter_eq_right.mpr hF, card] at hcnt
  rw [← hl, mask_length] at hlen
  change maskWord F (b*t) = _ at hl
  let i := l.count false
  let j := l.count true
  change l.length = i+j at hsplit
  change b*t = 2*i+3*j at hlen
  have hi : 3*(a*t)-b*t = i := by omega
  have hj : b*t-2*(a*t) = j := by omega
  have h₄ := free_four l 0
  rw [← hl, mask_moment false F _ _ hF] at h₄
  simp only [Bool.false_eq_true, ite_false] at h₄
  have q₄ := queried_bound (p := 4) (by decide) (by norm_num : (0:ℝ) ≤ 3/2)
    (fun x => (blank_four x).1.le) l
  have q₁ := queried_bound (p := 1) (by decide) (by norm_num : (0:ℝ) ≤ 21/8) blank_one l
  rw [← hl, mask_moment true F _ _ hF] at q₄ q₁
  dsimp only
  rw [freqCosProd_sq_sum _ _ hF, freqCosProd_sq_sum _ _ sdiff_subset,
    card_sdiff_of_subset hF, card_range, card, hi, hj]
  have hki : a*t = i+j := hcnt.trans hsplit
  have hkj : b*t-a*t = j + (a*t) := by omega
  constructor
  · change (∑ d ∈ _, freqCosProd _ F d^4) / _ = _
    rw [h₄, hki, pow_add, ← div_mul_div_comm, ← div_pow, ← div_pow]
    norm_num [i, j]
  have hk : 0 < a*t := Nat.mul_pos ha (by omega)
  let r := a*t-1
  have hr : a*t = r+1 := by dsimp [r]; omega
  have den : (2:ℝ)^(b*t-a*t) = 2^(j+1) * 2^r := by rw [← pow_add]; congr 1; omega
  rw [den]
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    refine q₄.trans_eq ?_
    rw [← hcnt, show a*t-1 = r from rfl]
    change _ = (3/4 : ℝ)^r * _
    rw [mul_left_comm, ← mul_pow]
    norm_num [j]
  · apply (div_le_iff₀ (by positivity)).mpr
    simp only [pow_one, ite_true] at q₁
    refine q₁.trans ?_
    rw [← hcnt, show a*t-1 = r from rfl, hr, pow_succ (21/16 : ℝ)]
    calc
      _ = (2:ℝ)^(j+1) * ((21/16)^r * 2^r) := by rw [← mul_pow]; norm_num [j]
      _ ≤ _ := by
        have h : (0:ℝ) ≤ 2^(j+1) * ((21/16)^r * 2^r) := by positivity
        nlinarith only [h]

/-! ## Signed differences of the free runs -/

private def radixSize (b : Bool) : ℕ := if b then 4 else 2

private def DiffIndex : List Bool → Type
  | [] => Unit
  | b::l => Fin (2*radixSize b-1) × DiffIndex l

private instance diffFinite (l : List Bool) : Fintype (DiffIndex l) := by
  induction l with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons b l ih => exact inferInstanceAs (Fintype (Fin (2*radixSize b-1) × DiffIndex l))

private def digitOffset (b : Bool) (i : Fin (2*radixSize b-1)) : ℤ :=
  (i.val:ℤ) + 1 - radixSize b

private def signedOffset : (l : List Bool) → DiffIndex l → ℤ
  | [], _ => 0
  | b::l, (i,j) => digitOffset b i * 2^(blocks l).length + signedOffset l j

private def triWeight (b : Bool) (i : Fin (2*radixSize b-1)) : ℚ :=
  1 - ((digitOffset b i).natAbs : ℚ) / radixSize b

private def digitWeightProduct : (l : List Bool) → DiffIndex l → ℚ
  | [], _ => 1
  | b::l, (i,j) => triWeight b i * digitWeightProduct l j

private theorem offset_bound (l : List Bool) (i : DiffIndex l) :
    2 * |signedOffset l i| < 2^(blocks l).length := by
  induction l with
  | nil => norm_num [signedOffset, blocks]
  | cons b l ih =>
    rcases i with ⟨i,j⟩
    have h := ih j
    have d : |digitOffset b i| ≤ (radixSize b:ℤ)-1 := by
      obtain hi := i.isLt
      cases b <;> simp [radixSize, digitOffset, abs_le] at * <;> omega
    have h₁ := abs_add_le (digitOffset b i * 2^(blocks l).length) (signedOffset l j)
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^(blocks l).length)] at h₁
    have hpos : (0:ℤ) < 2^(blocks l).length := by positivity
    have h₂ := mul_le_mul_of_nonneg_right d (by positivity : (0:ℤ) ≤ 2^(blocks l).length)
    cases b <;> simp only [signedOffset, blocks, List.length_cons, pow_succ] <;>
      simp only [radixSize, ite_false, ite_true, Bool.false_eq_true, Nat.cast_ofNat] at h₂ <;> omega

private theorem offset_inj (l : List Bool) : Function.Injective (signedOffset l) := by
  induction l with
  | nil => exact fun (i j : Unit) _ => Subsingleton.elim i j
  | cons b l ih =>
    rintro ⟨i,j⟩ ⟨k,h⟩ eq
    change digitOffset b i * 2^(blocks l).length + signedOffset l j =
      digitOffset b k * 2^(blocks l).length + signedOffset l h at eq
    have dvd : (2:ℤ)^(blocks l).length ∣ signedOffset l h - signedOffset l j :=
      ⟨digitOffset b i-digitOffset b k, by linear_combination -eq⟩
    have e := Int.eq_zero_of_abs_lt_dvd dvd (by
      have h₁ := offset_bound l j
      have h₂ := offset_bound l h
      have := abs_sub (signedOffset l h) (signedOffset l j)
      omega)
    have ej : j = h := ih (by omega)
    subst h
    have ed := mul_right_cancel₀ (by positivity : (2:ℤ)^(blocks l).length ≠ 0) (add_right_cancel eq)
    have ei : i = k := Fin.ext (by simp only [digitOffset] at ed; omega)
    subst k
    rfl

private theorem grid_offset_inj (l : List Bool) {m : ℕ} (hm : (blocks l).length = m) :
    Function.Injective (fun i => (signedOffset l i : ZMod (2^m))) := by
  intro i j h
  have hd := ((ZMod.intCast_eq_intCast_iff _ _ _).mp h).dvd
  push_cast at hd
  apply offset_inj l
  have hi := offset_bound l i
  have hj := offset_bound l j
  rw [hm] at hi hj
  have hs := abs_sub (signedOffset l j) (signedOffset l i)
  have := Int.eq_zero_of_abs_lt_dvd hd (by omega)
  omega

private theorem index_product_moment (l : List Bool) :
    (∑ i : DiffIndex l, (digitWeightProduct l i : ℝ)^8) =
      (1+2/(2:ℝ)^8)^l.count false *
      (1+2*(1/4:ℝ)^8+2*(2/4:ℝ)^8+2*(3/4:ℝ)^8)^l.count true := by
  induction l with
  | nil => change (∑ _ : Unit, ((1 : ℚ) : ℝ)^8) = _; simp
  | cons b l ih =>
    change (∑ i : Fin (2*radixSize b-1) × DiffIndex l, _) = _
    rw [Fintype.sum_prod_type]
    simp only [digitWeightProduct, Rat.cast_mul, mul_pow, ← mul_sum, ih, ← sum_mul]
    have small (z : Bool) : (∑ i : Fin (2*radixSize z-1), (triWeight z i:ℝ)^8) =
        if z then 1+2*(1/4:ℝ)^8+2*(2/4:ℝ)^8+2*(3/4:ℝ)^8 else 1+2/(2:ℝ)^8 := by
      cases z
      · change (∑ i : Fin 3, (triWeight false i:ℝ)^8) = _
        norm_num [Fin.sum_univ_succ, triWeight, digitOffset, radixSize, Fin.val_succ]
      · change (∑ i : Fin 7, (triWeight true i:ℝ)^8) = _
        norm_num [Fin.sum_univ_succ, triWeight, digitOffset, radixSize, Fin.val_succ]
    rw [small]
    cases b <;> simp [pow_succ] <;> ring

private noncomputable def bitKernel (z : ℂ) := (1+z)*(1+z⁻¹)/2

private noncomputable def kernelProduct : List Bool → ℂ → ℂ
  | [], _ => 1
  | b::l, z => (if b then 1 else bitKernel (z^(2^l.length))) * kernelProduct l z

private theorem local_kernel (b : Bool) {z : ℂ} (hz : z ≠ 0) :
    (∑ i : Fin (2*radixSize b-1), (triWeight b i : ℂ) * z^digitOffset b i) =
      if b then bitKernel (z^2) * bitKernel z else bitKernel z := by
  cases b
  · change (∑ i : Fin 3, (triWeight false i : ℂ) * z^digitOffset false i) = bitKernel z
    norm_num [Fin.sum_univ_succ, triWeight, digitOffset, radixSize, Fin.val_succ, bitKernel]
    field_simp
    ring
  · change (∑ i : Fin 7, (triWeight true i : ℂ) * z^digitOffset true i) = _
    norm_num [Fin.sum_univ_succ, triWeight, digitOffset, radixSize, Fin.val_succ, bitKernel]
    field_simp
    ring

private theorem kernel_expansion (l : List Bool) {z : ℂ} (hz : z ≠ 0) :
    (∑ i : DiffIndex l, (digitWeightProduct l i : ℂ) * z ^ signedOffset l i) =
      kernelProduct (blocks l) z := by
  induction l with
  | nil => change (∑ _ : Unit, ((1:ℚ):ℂ)*z^(0:ℤ)) = 1; simp
  | cons b l ih =>
    change (∑ i : Fin (2*radixSize b-1) × DiffIndex l, _) = _
    rw [Fintype.sum_prod_type]
    let N := 2^(blocks l).length
    have split (i : Fin (2*radixSize b-1)) (j : DiffIndex l) :
        (digitWeightProduct (b::l) (i,j) : ℂ) * z^signedOffset (b::l) (i,j) =
          ((triWeight b i : ℂ) * (z^N)^digitOffset b i) *
          ((digitWeightProduct l j : ℂ) * z^signedOffset l j) := by
      simp only [digitWeightProduct, Rat.cast_mul, signedOffset, zpow_add₀ hz]
      rw [mul_comm (digitOffset b i), zpow_mul]
      change _ * (((z ^ (N:ℤ)) ^ digitOffset b i) * _) = _
      rw [zpow_natCast]
      ring
    simp_rw [split, ← mul_sum, ih, ← sum_mul, local_kernel b (pow_ne_zero N hz)]
    cases b <;> simp [kernelProduct, blocks, N, pow_succ, pow_mul, mul_assoc]

private theorem mask_kernel (F : Finset ℕ) (m : ℕ) (z : ℂ) :
    kernelProduct (maskWord F m) z = ∏ j ∈ range m \ F, bitKernel (z^(2^j)) := by
  have prod_form (n : ℕ) : kernelProduct (maskWord F n) z =
      ∏ j ∈ range n, if j ∈ F then 1 else bitKernel (z^(2^j)) := by
    induction n with
    | zero => simp [maskWord, kernelProduct]
    | succ n ih => simp [maskWord, kernelProduct, ih, prod_range_succ, mask_length, mul_comm]
  rw [prod_form]
  have bits : range m \ F = (range m).filter fun j => j ∉ F := by ext; simp
  rw [bits, prod_filter]
  simp

private theorem weight_kernel (m : ℕ) (F : Finset ℕ) (d : ZMod (2^m)) :
    ((2^m : ℕ) : ℂ) * (spectralWeight (digitSet m (range m \ F)) d : ℂ) =
      kernelProduct (maskWord F m) (residueChar (2^m) d) := by
  let S := range m \ F
  let z := residueChar (2^m) d
  have hz : ‖z‖ = 1 := char_norm _
  have total : (∑ x ∈ digitSet m S, residueChar (2^m) (d*x)) = ∏ j ∈ S, (1+z^(2^j)) := by
    rw [digitSet, sum_image (assign_inj sdiff_subset)]
    have term (U : Finset ℕ) : residueChar (2^m) (d*assignment m U) = z ^ (∑ j ∈ U, 2^j : ℕ) := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
      rfl
    simp_rw [term]
    simpa only [zero_add, pow_zero, one_mul] using ShorResearch.cylinder_character_product z 0 S
  rw [mask_kernel]
  change _ * (‖∑ x ∈ digitSet m S, residueChar _ (d*x)‖^2 / ((2^m : ℕ) * ((digitSet m S).card : ℝ)) : ℝ) =
    ∏ j ∈ S, bitKernel (z^(2^j))
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, ← mul_div_assoc, mul_div_mul_left _ _ (by exact_mod_cast (pow_ne_zero m (by decide : (2:ℕ) ≠ 0)))]
  rw [total, digitSet_card (show S ⊆ range m from sdiff_subset), Complex.sq_norm, ← Complex.mul_conj]
  simp only [map_prod, map_add, map_pow, map_one, ← Complex.inv_eq_conj hz, bitKernel,
    inv_pow, prod_div_distrib, prod_mul_distrib, prod_const, Nat.cast_pow,
    Nat.cast_ofNat, Complex.ofReal_pow, Complex.ofReal_ofNat]

private theorem overlap_moment_of_blocks {m : ℕ} {F : Finset ℕ} {l : List Bool}
    (hl : maskWord F m = blocks l) :
    (∑ z, overlap (digitSet m (range m \ F)) z ^ 8) =
      (1+2/(2:ℝ)^8)^l.count false *
      (1+2*(1/4:ℝ)^8+2*(2/4:ℝ)^8+2*(3/4:ℝ)^8)^l.count true := by
  let Q := 2^m
  let X := digitSet m (range m \ F)
  let s (i : DiffIndex l) : ZMod Q := -(signedOffset l i : ZMod Q)
  let w (i : DiffIndex l) : ℝ := digitWeightProduct l i
  have inject : Function.Injective s := neg_injective.comp
    (grid_offset_inj l (hl ▸ mask_length F m))
  have spec (d : ZMod Q) : (Q : ℂ) * (spectralWeight X d : ℂ) =
      ∑ i, (w i : ℂ) * residueChar Q (-(d*s i)) := by
    rw [weight_kernel, hl, ← kernel_expansion l (norm_ne_zero_iff.mp (by rw [char_norm]; exact one_ne_zero))]
    apply sum_congr rfl
    intro i _
    simp only [w, s, mul_neg, neg_neg, Complex.ofReal_ratCast]
    rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_comm _ d]
  have overlap_eq (z : ZMod Q) : overlap X z = ∑ i, if s i=z then w i else 0 := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (by exact_mod_cast (NeZero.ne Q) : (Q:ℂ) ≠ 0)
    rw [← weight_transform, mul_sum]
    have term (d : ZMod Q) : (Q : ℂ) * ((spectralWeight X d : ℂ) * residueChar Q (d*z)) =
        ∑ i, (w i : ℂ) * residueChar Q (d*(z-s i)) := by
      rw [← mul_assoc, spec, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    change (∑ d : ZMod Q, (Q:ℂ) * ((spectralWeight X d:ℂ) * residueChar Q (d*z))) = _
    simp_rw [term]
    rw [sum_comm]
    simp_rw [← mul_sum, orthogonal]
    simp only [Complex.ofReal_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases he : s i=z <;> simp [he, sub_eq_zero, Ne.symm, mul_comm]
  have term (z : ZMod Q) : overlap X z^8 = ∑ i, if s i=z then (w i)^8 else 0 := by
    rw [overlap_eq]
    by_cases he : ∃ i, s i=z
    · obtain ⟨a,rfl⟩ := he
      classical
      simp_rw [inject.eq_iff]
      simp
    · simp [not_exists.mp he]
  change (∑ z : ZMod Q, overlap X z^8) = _
  simp_rw [term]
  rw [sum_comm]
  simpa only [sum_ite_eq, mem_univ, ite_true, w] using index_product_moment l

/-- The eighth overlap moment factors over the one-free and two-free runs. The
free fourth moment and both queried moment bounds use the same run counts. -/
theorem mechanical_overlap_and_moment_bounds (a b t : ℕ) (hd : 99*b ≤ 200*a) (hu : 2*a ≤ b) :
    let m := b*t
    let k := a*t
    let F := mechanicalMask a b t
    let C := digitSet m (range m \ F)
    let A := freqCosProd m F
    let B := freqCosProd m (range m \ F)
    (∑ z, overlap C z ^ 8) = (1+2/(2:ℝ)^8)^(3*k-m) *
        (1+2*(1/4:ℝ)^8+2*(2/4:ℝ)^8+2*(3/4:ℝ)^8)^(m-2*k) ∧
    (∑ d ∈ range (2^m), A d^4) / (∑ d ∈ range (2^m), A d^2) =
        (3/4)^(3*k-m) * (11/16)^(m-2*k) ∧
    (∑ d ∈ range (2^m), B d^4) / (∑ d ∈ range (2^m), B d^2) ≤ (3/4)^(k-1) ∧
    (∑ d ∈ range (2^m), B d) / (∑ d ∈ range (2^m), B d^2) ≤ 2*(21/16)^k := by
  refine ⟨?_, mechanical_spectral_moment_bounds a b t hd hu⟩
  by_cases hb : b = 0
  · have ha : a=0 := by omega
    subst b a
    rw [overlap_moment_of_blocks (l := []) (show maskWord (mechanicalMask 0 0 t) (0*t) = blocks [] by simp [maskWord, blocks])]
    simp
  obtain ⟨l, hl⟩ := word_runs (Nat.pos_of_ne_zero hb) (by omega) hu (by omega) t
  have ⟨hc,hs,hn⟩ := block_counts l
  have hF : mechanicalMask a b t ⊆ range (b*t) := filter_subset _ _
  rw [← hl, mask_count, filter_mem_eq_inter, inter_eq_right.mpr hF,
    mechanicalMask_card (Nat.pos_of_ne_zero hb) (by omega)] at hc
  rw [← hl, mask_length] at hn
  rw [overlap_moment_of_blocks hl, show 3*(a*t)-b*t = l.count false by omega,
    show b*t-2*(a*t) = l.count true by omega]

/-! ## Interpolation and the full-grid ceiling -/

/-- Counting-measure norm with reciprocal exponent `v`; zero selects the maximum norm. -/
noncomputable def gridNorm (v : ℝ) (E : ZMod Q → ℝ) : ℝ :=
  if v = 0 then univ.sup' univ_nonempty (fun d => |E d|) else (∑ d, |E d|^(1/v))^v

private theorem gibbs_test (p w f : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 < p i → 0 < w i ∧ Real.log (w i) - Real.log (p i) = f i) :
    0 < ∑ i, w i ∧ ∑ i, p i * f i ≤ Real.log (∑ i, w i) := by
  obtain ⟨h₁, h₂⟩ := log_sum p w (fun i => Real.log (p i) + f i) hp hn hw (by
    intro i hi
    obtain ⟨h,he⟩ := hs i hi
    exact ⟨h, by linarith⟩)
  simpa only [entropy, mul_add, sum_add_distrib, neg_add_cancel_left] using And.intro h₁ h₂

private theorem norm_test (p E f : ZMod Q → ℝ) {v : ℝ} (hv : 0 ≤ v) (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i, p i = 1) (hE : ∀ i, 0 ≤ E i)
    (hs : ∀ i, 0 < p i → 0 < E i ∧ Real.log (E i) - v * Real.log (p i) = f i) :
    0 < gridNorm v E ∧ ∑ i, p i * f i ≤ Real.log (gridNorm v E) := by
  rcases hv.eq_or_lt with hz | hv
  · subst v
    let M := univ.sup' univ_nonempty (fun i => |E i|)
    have hm (i) : E i ≤ M := (le_abs_self _).trans (le_sup' (fun j => |E j|) (mem_univ i))
    obtain ⟨a, _, ha⟩ := (sum_pos_iff_of_nonneg (s := univ) (fun i _ => hp i)).mp
      (show 0 < ∑ i, p i by rw [hn]; norm_num)
    rw [gridNorm, ite_eq_left rfl]
    refine ⟨(hs a ha).1.trans_le (hm a), ?_⟩
    calc
      _ ≤ ∑ i, p i * Real.log M := sum_le_sum fun i _ => by
        rcases (hp i).eq_or_lt with hi | hi
        · simp [← hi]
        · have hf := (hs i hi).2
          simp only [zero_mul, sub_zero] at hf
          rw [← hf]
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (hs i hi).1 (hm i)) hi.le
      _ = _ := by rw [← sum_mul, hn, one_mul]
  · obtain ⟨h₁,h₂⟩ := gibbs_test p (fun i => E i^(1/v)) (fun i => f i / v) hp hn
      (fun i => Real.rpow_nonneg (hE i) _) (by
        intro i hi
        obtain ⟨he,h⟩ := hs i hi
        refine ⟨Real.rpow_pos_of_pos he _, ?_⟩
        rw [Real.log_rpow he, ← h]
        field_simp)
    simp only [gridNorm, ite_eq_right hv.ne', abs_of_nonneg (hE _), Real.log_rpow h₁]
    refine ⟨Real.rpow_pos_of_pos h₁ _, ?_⟩
    simp_rw [← mul_div_assoc, ← sum_div] at h₂
    linarith only [(div_le_iff₀ hv).mp h₂]

private theorem amplitude_test (A D : ZMod Q → ℝ) {N : ℝ} (hN : 0 < N)
    (hA : ∀ i, 0 ≤ A i) (hD : ∀ i, A i ≤ D i) (h₂ : ∑ i, A i^2 = N)
    {u : ℝ} (hu : 1 ≤ u) :
    0 < ∑ i, D i^(2/u) ∧
      u * Real.log N - (u-1)*Real.log ((∑ i, A i^4)/N) ≤ u * Real.log (∑ i, D i^(2/u)) := by
  let p (i) := A i^2/N
  have hp (i) : 0 ≤ p i := div_nonneg (sq_nonneg _) hN.le
  have hn : ∑ i, p i = 1 := by simp only [p, ← sum_div, h₂, div_self hN.ne']
  have pos (i) (hi : 0 < p i) : 0 < A i := by
    rcases (hA i).eq_or_lt with h | h
    · simp [p, ← h] at hi
    · exact h
  have lp (i) (hi : 0 < p i) : Real.log (p i) = 2*Real.log (A i) - Real.log N := by
    simp [p, Real.log_div (pow_ne_zero _ (pos i hi).ne') hN.ne', Real.log_pow]
  let L := ∑ i, p i * Real.log (A i)
  obtain ⟨h₄,hlog⟩ := gibbs_test p (fun i => A i^4) (fun i => 2*Real.log (A i) + Real.log N) hp hn
    (fun _ => by positivity) (fun i hi => ⟨pow_pos (pos i hi) _, by rw [lp i hi, Real.log_pow]; push_cast; ring⟩)
  have upos : 0 < u := by linarith
  obtain ⟨h₂',hlog'⟩ := gibbs_test p (fun i => A i^(2/u))
    (fun i => (2/u-2)*Real.log (A i) + Real.log N) hp hn (fun i => Real.rpow_nonneg (hA i) _)
    (fun i hi => ⟨Real.rpow_pos_of_pos (pos i hi) _, by rw [lp i hi, Real.log_rpow (pos i hi)]; ring⟩)
  have bound := sum_le_sum (s := univ) (fun i _ => Real.rpow_le_rpow (hA i) (hD i) (by positivity : 0 ≤ 2/u))
  refine ⟨h₂'.trans_le bound, ?_⟩
  have avg (v) : ∑ i, p i * (v * Real.log (A i) + Real.log N) = v*L + Real.log N := by
    simp only [mul_add, sum_add_distrib, mul_left_comm (p _), ← mul_sum, ← sum_mul, hn, one_mul, L]
  rw [avg] at hlog hlog'
  rw [Real.log_div h₄.ne' hN.ne']
  have h₃ := mul_le_mul_of_nonneg_left (hlog'.trans (Real.log_le_log h₂' bound)) upos.le
  rw [mul_add, ← mul_assoc, mul_sub, mul_div_cancel₀ _ upos.ne'] at h₃
  nlinarith only [h₃, mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hu)]

private theorem measure_test (B g : ZMod Q → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) {M v : ℝ} (hv : 0 ≤ v)
    (hM : 0 < M) (he : ∑ i, B i^2 * g i = M) :
    let E := fun i => B i * g i
    ∃ b c : ℝ, 0 < gridNorm v E ∧
      v * Real.log M + (1-2*v)*b + (1-v)*c ≤ Real.log (gridNorm v E) ∧
      Real.log M - c ≤ Real.log (∑ i, B i^2) ∧
      Real.log M + 2*b ≤ Real.log (∑ i, B i^4) ∧
      Real.log M - b - c ≤ Real.log (∑ i, B i) := by
  -- Tilting the queried spectrum by the Fourier magnitude gives one test law for every exponent.
  let p (i) := B i^2 * g i / M
  have hp (i) : 0 ≤ p i := div_nonneg (mul_nonneg (sq_nonneg _) (hg i).1) hM.le
  have hn : ∑ i, p i = 1 := by simp only [p, ← sum_div, he, div_self hM.ne']
  have pos (i) (hi : 0 < p i) : 0 < B i ∧ 0 < g i := by
    have h := (div_pos_iff_of_pos_right hM).mp hi
    exact ⟨(hB i).lt_of_ne (by rintro h₀; simp [← h₀] at h),
      (hg i).1.lt_of_ne (by rintro h₀; simp [← h₀] at h)⟩
  have lp (i) (hi : 0 < p i) : Real.log (p i) =
      2 * Real.log (B i) + Real.log (g i) - Real.log M := by
    obtain ⟨hb,hg'⟩ := pos i hi
    simp [p, Real.log_div (mul_pos (sq_pos_of_pos hb) hg').ne' hM.ne',
      Real.log_mul (pow_ne_zero _ hb.ne') hg'.ne', Real.log_pow]
  let b := ∑ i, p i * Real.log (B i)
  let c := ∑ i, p i * Real.log (g i)
  have avg (r s t : ℝ) :
      ∑ i, p i * (r + s * Real.log (B i) + t * Real.log (g i)) = r + s*b + t*c := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hn, one_mul, mul_left_comm (p _), ← mul_sum, b, c]
  obtain ⟨h₀,h₁⟩ := norm_test p (fun i => B i * g i)
    (fun i => v*Real.log M + (1-2*v)*Real.log (B i) + (1-v)*Real.log (g i)) hv hp hn
    (fun i => mul_nonneg (hB i) (hg i).1) (fun i hi => by
      obtain ⟨hb,hg'⟩ := pos i hi
      exact ⟨mul_pos hb hg', by rw [lp i hi, Real.log_mul hb.ne' hg'.ne']; ring⟩)
  refine ⟨b,c,h₀, avg _ _ _ ▸ h₁, ?_, ?_, ?_⟩
  · have h := (gibbs_test p (fun i => B i^2)
        (fun i => Real.log M + 0 * Real.log (B i) + (-1)*Real.log (g i)) hp hn
        (fun _ => sq_nonneg _) (fun i hi => ⟨sq_pos_of_pos (pos i hi).1, by
          rw [lp i hi, Real.log_pow]; push_cast; ring⟩)).2
    rw [avg] at h
    linarith
  · obtain ⟨h₄,h⟩ := gibbs_test p (fun i => B i^4 * g i)
      (fun i => Real.log M + 2*Real.log (B i) + 0 * Real.log (g i)) hp hn
      (fun i => mul_nonneg (by positivity) (hg i).1) (fun i hi => by
        obtain ⟨hb,hg'⟩ := pos i hi
        exact ⟨mul_pos (pow_pos hb _) hg', by rw [lp i hi, Real.log_mul
          (pow_ne_zero _ hb.ne') hg'.ne', Real.log_pow]; push_cast; ring⟩)
    rw [avg, zero_mul, add_zero] at h
    exact h.trans (Real.log_le_log h₄ (sum_le_sum fun i _ =>
      mul_le_of_le_one_right (by positivity) (hg i).2))
  · have h := (gibbs_test p B
        (fun i => Real.log M + (-1)*Real.log (B i) + (-1)*Real.log (g i)) hp hn hB
        (fun i hi => ⟨(pos i hi).1, by rw [lp i hi]; ring⟩)).2
    rw [avg] at h
    linarith

private theorem norm_at_zero {E : ZMod Q → ℝ} (h : E 0 = 1) {v : ℝ} (hv : 0 ≤ v) :
    1 ≤ gridNorm v E := by
  unfold gridNorm
  split_ifs with hz
  · simpa only [h, abs_one] using (le_sup' (fun i => |E i|) (mem_univ (0 : ZMod Q)))
  · have cs := single_le_sum (s := univ) (f := fun i => |E i|^(1/v))
      (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (mem_univ 0)
    simp only [h, abs_one, Real.one_rpow] at cs
    exact Real.one_le_rpow cs hv

private theorem log_power_check {x : ℝ} (hx : 0 < x) (n : ℕ) (e : ℤ)
    (h : x^n ≤ (2:ℝ)^e) : n * Real.log x ≤ e * Real.log 2 := by
  simpa only [Real.log_pow, Real.log_zpow] using Real.log_le_log (pow_pos hx _) h

private theorem mechanical_rates (k m : ℕ) (hd : 99*m ≤ 200*k) (hu : 2*k ≤ m) :
    let L := (m:ℝ) * Real.log 2
    let K := (k:ℝ) * Real.log 2
    let i := 3*k-m
    let j := m-2*k
    Real.log ((1+2/(2:ℝ)^8)^i * (1+2*(1/4:ℝ)^8+2*(2/4:ℝ)^8+2*(3/4:ℝ)^8)^j)
        ≤ (49/1000)*L - 8*(L/2-K) ∧
    Real.log ((3/4:ℝ)^i * (11/16:ℝ)^j) ≤ -(206/1000)*L ∧
    Real.log ((3/4:ℝ)^k) ≤ -(199/1000)*L ∧
    Real.log ((21/16:ℝ)^k) ≤ L/5 := by
  dsimp only
  have lpos := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have low := mul_le_mul_of_nonneg_right (show (99:ℝ)*m ≤ 200*k by exact_mod_cast hd) lpos
  have high := mul_le_mul_of_nonneg_right (show (2:ℝ)*k ≤ m by exact_mod_cast hu) lpos
  have i (a b : ℝ) (h : a ≤ b) : ((3*(k:ℝ)-m)*a) ≤ (3*k-m)*b :=
    mul_le_mul_of_nonneg_left h (by exact_mod_cast (show (0:ℤ) ≤ 3*(k:ℤ)-m by omega))
  have j (a b : ℝ) (h : a ≤ b) : (((m:ℝ)-2*k)*a) ≤ (m-2*k)*b :=
    mul_le_mul_of_nonneg_left h (by exact_mod_cast (show (0:ℤ) ≤ (m:ℤ)-2*k by omega))
  have count (a b : ℝ) (h : a ≤ b) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)
  have q₁ := log_power_check (x := 1+2/(2:ℝ)^8) (by norm_num) 250 3 (by norm_num)
  have q₂ := log_power_check (x := 1+2*(1/4:ℝ)^8+2*(2/4:ℝ)^8+2*(3/4:ℝ)^8) (by norm_num)
    25 7 (by norm_num)
  have q₃ := log_power_check (x := 3/4) (by norm_num) 70 (-29) (by norm_num)
  have q₄ := log_power_check (x := 11/16) (by norm_num) 15 (-8) (by norm_num)
  have q₅ := log_power_check (x := 21/16) (by norm_num) 5 2 (by norm_num)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat] at q₁ q₂ q₃ q₄ q₅
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_sub (by omega : m ≤ 3*k), Nat.cast_sub hu,
    Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨by nlinarith only [i _ _ q₁, j _ _ q₂, low, high],
    by nlinarith only [i _ _ q₃, j _ _ q₄, low, high],
    by nlinarith only [count _ _ q₃, low, high], by nlinarith only [count _ _ q₅, high]⟩

private theorem envelope_rate {B g : ZMod Q → ℝ} (hB : ∀ d, 0 ≤ B d)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) {L ρ M u : ℝ} (hu : u ∈ Set.Icc 1 2)
    (hM : 0 < M) (hMass : ∑ i, B i^2 * g i = M)
    (hl : (1-ρ)*L - (49/1000)*L ≤ Real.log M)
    (hs₂ : Real.log (∑ i, B i^2) = (1-ρ)*L)
    (hs₄ : Real.log (∑ i, B i^4) ≤ (1-ρ)*L - 199/1000*L + Real.log 2)
    (hs₁ : Real.log (∑ i, B i) ≤ (1-ρ)*L + L/5 + Real.log 2) :
    let env := (2-u)*(1-ρ) - 49/1000 + (3-2*u)*(if u ≤ 3/2 then 3/40 else 1/5)
    env*L - Real.log 2 ≤ Real.log (gridNorm (2-u) (fun i => B i * g i)) := by
  let v := 2-u
  have hv : 0 ≤ v := sub_nonneg.mpr hu.2
  have hv' : v ≤ 1 := by dsimp [v]; linarith [hu.1]
  obtain ⟨b,c,_,hn,hc,hb,hs⟩ := measure_test B g hB hg hv hM hMass
  rw [hs₂] at hc
  have hc' : -(49/1000)*L ≤ c := by linarith
  have hlog := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  refine le_trans ?_ hn
  by_cases he : u ≤ 3/2
  · simp only [ite_eq_left he]
    have sign : 0 ≤ 2*v-1 := by dsimp [v]; linarith
    have h₁ := mul_le_mul_of_nonneg_left hl hv
    have h₂ := mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr hv')
    have h₃ := mul_le_mul_of_nonneg_left (show b ≤ -(3/40)*L+Real.log 2/2 by linarith) sign
    dsimp [v] at *
    nlinarith only [h₁,h₂,h₃,mul_nonneg (sub_nonneg.mpr hv') hlog,hlog]
  · simp only [ite_eq_right he]
    have sign : 0 ≤ 1-2*v := by dsimp [v]; linarith
    have h₁ := mul_le_mul_of_nonneg_left hl hv
    have h₂ := mul_le_mul_of_nonneg_left hc' hv
    have h₃ := mul_le_mul_of_nonneg_left (show -(49/1000)*L-L/5-Real.log 2 ≤ b+c by linarith) sign
    dsimp [v] at *
    nlinarith only [h₁,h₂,h₃,mul_nonneg hv hlog]

private theorem grid_rate {A B D g : ZMod Q → ℝ} {u L ρ M N : ℝ}
    (hu : u ∈ Set.Icc 1 2) (hρ : 99/200 ≤ ρ) (hL : 2000 * Real.log 2 ≤ L)
    (hB : ∀ i, 0 ≤ B i) (hg : ∀ i, g i ∈ Set.Icc 0 1) (h₀ : B 0*g 0 = 1)
    (hA : ∀ i, 0 ≤ A i) (hD : ∀ i, A i ≤ D i) (hN : 0 < N)
    (hA₂ : ∑ i, A i^2 = N) (hlogN : Real.log N = ρ*L)
    (hA₄ : Real.log ((∑ i, A i^4)/N) ≤ -(206/1000)*L)
    (hM : 0 < M) (hMass : ∑ i, B i^2 * g i = M) (hl : (1-ρ)*L - (49/1000)*L ≤ Real.log M)
    (hs₂ : Real.log (∑ i, B i^2) = (1-ρ)*L)
    (hs₄ : Real.log (∑ i, B i^4) ≤ (1-ρ)*L - 199/1000*L + Real.log 2)
    (hs₁ : Real.log (∑ i, B i) ≤ (1-ρ)*L + L/5 + Real.log 2) :
    ((1:ℝ)+1/2000)*L ≤ Real.log ((∑ i, D i^(2/u))^u *
      gridNorm (2-u) (fun i => B i*g i)) := by
  let T := (2-u)*(1-ρ)-49/1000+(3-2*u)*(if u ≤ 3/2 then 3/40 else 1/5)
  have hE := envelope_rate hB hg hu hM hMass hl hs₂ hs₄ hs₁
  change T*L-Real.log 2 ≤ _ at hE
  obtain ⟨hpos,ha⟩ := amplitude_test A D hN hA hD hA₂ hu.1
  rw [hlogN] at ha
  have e := norm_at_zero (E := fun i => B i*g i) h₀ (sub_nonneg.mpr hu.2)
  rw [Real.log_mul (Real.rpow_pos_of_pos hpos _).ne' (lt_of_lt_of_le zero_lt_one e).ne',
    Real.log_rpow hpos]
  have eq := Real.log_nonneg e
  have hlog := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have normmax : max 0 T * L - Real.log 2 ≤ Real.log (gridNorm (2-u) (fun i => B i*g i)) := by
    rcases le_total 0 T with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h, zero_mul]
      linarith
  have hm := ceiling_affine_margin hρ hu
  change 1001/1000 ≤ u*ρ+(u-1)*(206/1000)+max 0 T at hm
  have scaled := mul_le_mul_of_nonneg_right hm (show 0 ≤ L by linarith)
  nlinarith only [scaled, normmax, ha, mul_le_mul_of_nonneg_left hA₄ (sub_nonneg.mpr hu.1), hL]

private theorem sum_grid (n : ℕ) [NeZero n] (f : ℕ → ℝ) :
    ∑ d : ZMod n, f d.val = ∑ d ∈ range n, f d := by
  apply sum_bij' (s := (univ : Finset (ZMod n))) (t := range n) (fun d _ => d.val) (fun d _ => (d : ZMod n))
  · exact fun d _ => mem_range.mpr d.val_lt
  · exact fun _ _ => mem_univ _
  · exact fun d _ => ZMod.natCast_zmod_val d
  · exact fun _ hd => ZMod.val_natCast_of_lt (mem_range.mp hd)
  · intros; rfl

private theorem weight_eq_square {X : Finset (ZMod Q)} (hX : X.Nonempty) (d : ZMod Q) :
    spectralWeight X d = setAmplitude X d ^ 2 / (Q / (X.card : ℝ)) := by
  have hcard : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.card_ne_zero
  unfold spectralWeight setAmplitude
  field_simp

private theorem char_bounds (shift : ι → ZMod Q) {Λ : ι → ℝ} {H : ι → ℂ}
    (hb : RecoveryBudget Λ H) (hn : ∑ i, Λ i = 1) (d : ZMod Q) :
    ‖labelledSymbol shift H d‖ ≤ 1 ∧ ‖labelledSymbol shift (fun i => Λ i) d‖ ≤ 1 := by
  constructor
  · have h := weighted_test hb (fun i => residueChar Q (d*shift i))
    simp only [char_norm, one_pow, mul_one, hn] at h
    change ‖labelledSymbol shift H d‖^2 ≤ 1 at h
    nlinarith [norm_nonneg (labelledSymbol shift H d)]
  · refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, char_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hb.nonneg _), hn, le_refl]

private theorem real_symbol_zero (shift : ι → ZMod Q) (Λ : ι → ℝ) (hn : ∑ i, Λ i = 1) :
    ‖labelledSymbol shift (fun i => Λ i) 0‖ = 1 := by
  simp [labelledSymbol, ← Complex.ofReal_sum, hn]

/-- On every mechanical density from `99/200` through `1/2`, every normalized complex
labelled recovery violates the diagonal target or the full-grid Young target.
The norm at `u = 2` is the finite maximum. -/
theorem preconditioned_young_ceiling_lt_half (a b : ℕ) (hb : 0 < b)
    (hd : 99*b ≤ 200*a) (hu : 2*a ≤ b) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      let m := b*t
      let F := mechanicalMask a b t
      let A := fun d : ZMod (2^m) => freqCosProd m F d.val
      let B := fun d : ZMod (2^m) => freqCosProd m (range m \ F) d.val
      ∀ {κ : Type*} [Fintype κ] (shift : κ → ZMod (2^m)) (Λ : κ → ℝ) (H : κ → ℂ),
        RecoveryBudget Λ H → ∑ i, Λ i = 1 →
        (∀ d, 0 < A d → 0 < ‖labelledSymbol shift H d‖) → ∀ u ∈ Set.Icc (1:ℝ) 2,
        let D := fun d => A d / ‖labelledSymbol shift H d‖
        let E := fun d => B d * ‖labelledSymbol shift (fun i => Λ i) d‖
        (2:ℝ)^((m:ℝ)/2) < ∑ d, D d^2 ∨
          (2:ℝ)^((1+1/2000:ℝ)*m) ≤ (∑ d, D d^(2/u))^u * gridNorm (2-u) E := by
  refine ⟨2000, ?_⟩
  intro t ht
  let m := b*t
  let k := a*t
  let F := mechanicalMask a b t
  let A (d : ZMod (2^m)) := freqCosProd m F d.val
  let B (d : ZMod (2^m)) := freqCosProd m (range m \ F) d.val
  dsimp only
  intro κ _ shift Λ H budget mass hs u hexp
  let h (d) := ‖labelledSymbol shift H d‖
  let g (d) := ‖labelledSymbol shift (fun i => Λ i) d‖
  let D (d) := A d / h d
  let E (d) := B d * g d
  change (2:ℝ)^((m:ℝ)/2) < ∑ d, D d^2 ∨
    (2:ℝ)^((1+1/2000:ℝ)*m) ≤ (∑ d, D d^(2/u))^u * gridNorm (2-u) E
  apply or_iff_not_imp_left.mpr
  intro diag
  have hm : 2000 ≤ m := le_trans ht (Nat.le_mul_of_pos_left t hb)
  have hk : 0 < k := Nat.mul_pos (by omega : 0 < a) (by omega)
  have hk₁ : 99*m ≤ 200*k := by simpa only [m,k,← Nat.mul_assoc] using Nat.mul_le_mul_right t hd
  have hk₂ : 2*k ≤ m := by simpa only [m,k,← Nat.mul_assoc] using Nat.mul_le_mul_right t hu
  have hkm : k ≤ m := by omega
  let C := digitSet m (range m \ F)
  let V := digitSet m F
  let N : ℝ := 2^k
  let N' : ℝ := 2^(m-k)
  let L := (m:ℝ)*Real.log 2
  let ρ := (k:ℝ)/m
  have mpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hρ : 99/200 ≤ ρ := (le_div_iff₀ mpos).mpr (by
    have : (99:ℝ)*m ≤ 200*k := by exact_mod_cast hk₁
    linarith)
  have log₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Llarge : 2000*Real.log 2 ≤ L := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) log₂.le
  have kL : ρ*L = k*Real.log 2 := by dsimp [ρ,L]; field_simp
  have npos : 0 < N := by dsimp [N]; positivity
  have npos' : 0 < N' := by dsimp [N']; positivity
  have logN : Real.log N = ρ*L := (Real.log_pow ..).trans kL.symm
  have logN' : Real.log N' = (1-ρ)*L := by
    rw [show (1-ρ)*L = L-ρ*L by ring,kL]
    simp only [N', Real.log_pow, Nat.cast_sub hkm, L, sub_mul]
  have dec : (2:ℝ)^m = N*N' := by rw [← pow_add, Nat.add_sub_of_le hkm]
  have hF : F ⊆ range m := filter_subset _ _
  have cardF : F.card = k := mechanicalMask_card hb (by omega) t
  have comp : (range m \ F).card = m-k := by rw [card_sdiff_of_subset hF, card_range, cardF]
  have cardC : (C.card:ℝ) = N' := by simp [C, digitSet_card sdiff_subset, comp, N']
  have cardV : (V.card:ℝ) = N := by simp [V, digitSet_card hF, cardF, N]
  have cne : C.Nonempty := card_pos.mp (by exact_mod_cast (cardC.trans_gt npos'))
  have vne : V.Nonempty := card_pos.mp (by exact_mod_cast (cardV.trans_gt npos))
  have massC : ((2^m:ℕ):ℝ)/C.card = N := by push_cast; rw [cardC, dec, mul_div_cancel_right₀ _ npos'.ne']
  have massV : ((2^m:ℕ):ℝ)/V.card = N' := by push_cast; rw [cardV, dec, mul_div_cancel_left₀ _ npos.ne']
  have ampC (d) : setAmplitude C d = A d := by
    rw [setAmplitude_eq_freqCosProd (show range m \ F ⊆ range m from sdiff_subset), Finset.sdiff_sdiff_eq_self hF]
  have ampV (d) : setAmplitude V d = B d := setAmplitude_eq_freqCosProd hF d
  have B₀ : B 0 = 1 := by simp [B, freqCosProd]
  have hA (d) : 0 ≤ A d := prod_nonneg fun _ _ => abs_nonneg _
  have hB (d) : 0 ≤ B d := prod_nonneg fun _ _ => abs_nonneg _
  have hg (d) : g d ∈ Set.Icc 0 1 := ⟨norm_nonneg _, (char_bounds shift budget mass d).2⟩
  have hD (d) : A d ≤ D d := by
    rcases (hA d).eq_or_lt with ha | ha
    · simp [D, ← ha]
    · exact (le_div_iff₀ (hs d ha)).mpr
        (mul_le_of_le_one_right ha.le (char_bounds shift budget mass d).1)
  have S₂A : ∑ d, A d^2 = N := by
    rw [sum_grid _ (fun d => freqCosProd m F d^2), freqCosProd_sq_sum _ _ hF, cardF]
  have S₂B : ∑ d, B d^2 = N' := by
    rw [sum_grid _ (fun d => freqCosProd m (range m \ F) d^2), freqCosProd_sq_sum _ _ sdiff_subset, comp]
  obtain ⟨r₈,rA,r₄,r₁⟩ := mechanical_overlap_and_moment_bounds a b t hd hu
  obtain ⟨s₈,sA,s₄,s₁⟩ := mechanical_rates k m hk₁ hk₂
  change (∑ z, overlap C z^8) = _ at r₈
  rw [← r₈] at s₈
  have free4 : Real.log ((∑ d, A d^4)/N) ≤ -(206/1000)*L := by
    rw [← S₂A, sum_grid _ (fun d => freqCosProd m F d^4), sum_grid _ (fun d => freqCosProd m F d^2), rA]
    exact sA
  have pos₁ : 0 < ∑ d, B d := sum_pos' (fun d _ => hB d) ⟨0,mem_univ _,B₀.trans_gt zero_lt_one⟩
  have pos₄ : 0 < ∑ d, B d^4 := sum_pos' (fun _ _ => by positivity) ⟨0,mem_univ _,by simp [B₀]⟩
  have qbnd₄ : (∑ d, B d^4)/N' ≤ (3/4:ℝ)^(k-1) := by
    rw [← S₂B, sum_grid _ (fun d => freqCosProd m (range m \ F) d^4),
      sum_grid _ (fun d => freqCosProd m (range m \ F) d^2)]
    exact r₄
  have qbnd₁ : (∑ d, B d)/N' ≤ 2*(21/16:ℝ)^k := by
    rw [← S₂B, sum_grid _ (freqCosProd m (range m \ F)), sum_grid _ (fun d => freqCosProd m (range m \ F) d^2)]
    exact r₁
  have loss : (3/4:ℝ)^(k-1) ≤ 2*(3/4:ℝ)^k := by
    conv_rhs => rw [show k = (k-1)+1 by omega, pow_succ]
    linarith [show (0:ℝ) ≤ (3/4:ℝ)^(k-1) by positivity]
  have q₄ := Real.log_le_log (div_pos pos₄ npos') (qbnd₄.trans loss)
  have q₁ := Real.log_le_log (div_pos pos₁ npos') qbnd₁
  rw [Real.log_div pos₄.ne' npos'.ne', logN', Real.log_mul (by norm_num) (by positivity)] at q₄
  rw [Real.log_div pos₁.ne' npos'.ne', logN', Real.log_mul (by norm_num) (by positivity)] at q₁
  let U := (2:ℝ)^((m:ℝ)/2)
  have uPos : 0 < U := Real.rpow_pos_of_pos (by norm_num) _
  have htst (d) (hp : 0 < setAmplitude C d) : 0 < ‖labelledSymbol shift H d‖ :=
    hs d (by change 0 < A d; rwa [← ampC d])
  have dd : ∑ d, (setAmplitude C d / ‖labelledSymbol shift H d‖)^2 ≤ U := by
    simpa only [ampC] using le_of_not_gt diag
  obtain ⟨z,hz⟩ := (precond_diag_forces_atom shift budget mass cne htst uPos dd).2.2
  rw [massC] at hz
  have vis := atom_visible_to_queried_spectrum shift budget.nonneg vne z
  simp_rw [weight_eq_square vne, massV, ampV, div_mul_eq_mul_div, ← sum_div] at vis
  let M := ∑ i, B i^2*g i
  have lo : (N/U)^8 / (∑ z, overlap C z^8) ≤ M/N' := hz.trans vis
  have rpos : 0 < ∑ z, overlap C z^8 := sum_pos' (fun _ _ => by positivity)
    ⟨0,mem_univ _,by simp [overlap_zero cne]⟩
  have atomPos := div_pos (pow_pos (div_pos npos uPos) 8) rpos
  have mPos : 0 < M := (div_pos_iff_of_pos_right npos').mp (atomPos.trans_le lo)
  have loglo := Real.log_le_log atomPos lo
  rw [Real.log_div (pow_ne_zero _ (div_pos npos uPos).ne') rpos.ne', Real.log_pow,
    Real.log_div npos.ne' uPos.ne', Real.log_rpow (by norm_num : (0:ℝ)<2),
    Real.log_div mPos.ne' npos'.ne', logN, logN'] at loglo
  change Real.log (∑ z, overlap C z ^ 8) ≤ 49/1000*L-8*(L/2-(k:ℝ)*Real.log 2) at s₈
  rw [← kL] at s₈
  have base : (1-ρ)*L-49/1000*L ≤ Real.log M := by
    dsimp [L] at loglo s₈ ⊢
    linarith only [loglo, s₈]
  have Z := grid_rate hexp hρ Llarge hB hg (by rw [B₀, show g 0 = 1 from real_symbol_zero shift Λ mass, one_mul])
    hA hD npos S₂A logN free4 mPos rfl base (by rw [S₂B,logN'])
    (by linarith only [q₄,s₄]) (by linarith only [q₁,s₁])
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos
    (Real.rpow_pos_of_pos ((amplitude_test A D npos hA hD S₂A hexp.1).1) _)
    (zero_lt_one.trans_le (norm_at_zero (E := E) (by simp [E, B₀, g, real_symbol_zero shift Λ mass])
      (sub_nonneg.mpr hexp.2))))).mp
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2)]
  simpa only [L, mul_assoc] using Z

#print axioms twoRecovery_shared_budget_bound
#print axioms atom_visible_to_queried_spectrum
#print axioms precond_diag_forces_atom
#print axioms fourFactor_logSum_entropy_lower
#print axioms digitSet_card
#print axioms setAmplitude_eq_freqCosProd
#print axioms precond_fourFactor_gram_lower
#print axioms mechanicalMask_card
#print axioms complemented_mask_two_bit_moment
#print axioms ceiling_affine_margin
#print axioms mechanical_overlap_and_moment_bounds
#print axioms preconditioned_young_ceiling_lt_half

end ShorResearch.PreconditionedCeiling
