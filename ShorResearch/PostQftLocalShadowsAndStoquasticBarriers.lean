import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Post-QFT local Pauli shadows and stoquastic barriers

The Gram matrix of the six-outcome local Pauli record gives a weighted Parseval
identity. In Pauli coordinates the same sum is the trace pairing with the product
depolarizing channel. Two numerical inequalities locate the decay bases below one.

The two-basin bounds use the spectral weights of two orthonormal trial vectors
and the positive root of the Schur quadratic. The Fourier calculations give the
maximum column sum, the separation of the uniform vector from a basis vector,
and the normalized output law after phase erasure.
-/

namespace ShorResearch

open Finset

/-! ## Local Pauli records -/

/-- The one-site feature for a Pauli label in the order I, X, Y, Z.
The records are consecutive pairs of positive and negative outcomes for X, Y, Z. -/
def oneSitePauliFeature (p : Fin 4) (z : Fin 6) : ℝ :=
  if p = 0 then 1 else if p.val = z.val / 2 + 1 then
    (if z.val % 2 = 0 then 1 else -1) else 0

/-- The feature of a Pauli string on a complete record of axes and outcomes. -/
def prodRecordFeature {m : ℕ} (p : Fin m → Fin 4) (z : Fin m → Fin 6) : ℝ :=
  ∏ j, oneSitePauliFeature (p j) (z j)

/-- The product depolarizing multiplier, with one factor of one third per nonidentity site. -/
noncomputable def thirdRetentionWt {m : ℕ} (p : Fin m → Fin 4) : ℝ :=
  ∏ j, if p j = 0 then 1 else (1 / 3 : ℝ)

/-- Distinct Pauli strings have orthogonal record features. The normalized
squared norm of each feature equals its retention weight. -/
theorem local_record_feature_gram {m : ℕ} (p q : Fin m → Fin 4) :
    (∑ z, prodRecordFeature p z * prodRecordFeature q z) =
      6 ^ m * (if p = q then thirdRetentionWt p else 0) := by
  classical
  have digit (a b : Fin 4) : (∑ z, oneSitePauliFeature a z * oneSitePauliFeature b z) =
      6 * (if a = b then (if a = 0 then 1 else 1 / 3) else 0) := by
    fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_succ, oneSitePauliFeature]
  simp only [prodRecordFeature, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin m) (b : Fin 6) =>
    oneSitePauliFeature (p j) b * oneSitePauliFeature (q j) b)]
  simp_rw [digit, prod_mul_distrib]
  simp only [prod_const, card_univ, Fintype.card_fin]
  by_cases h : p = q
  · subst q
    simp [thirdRetentionWt]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, mul_zero]
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- Expanding the squared record likelihood and applying the Gram identity
gives the Pauli-coordinate formula for the centered second moment. -/
theorem local_record_chi_sq_parseval {m : ℕ} (c : (Fin m → Fin 4) → ℝ) :
    (∑ z, (∑ p, c p * prodRecordFeature p z) ^ 2) / 6 ^ m - 1 =
      ∑ p, thirdRetentionWt p * c p ^ 2 - 1 := by
  classical
  have expand (z : Fin m → Fin 6) :
      (∑ p, c p * prodRecordFeature p z) ^ 2 =
        ∑ p, ∑ q, (c p * c q) * (prodRecordFeature p z * prodRecordFeature q z) := by
    simp [pow_two, sum_mul, mul_sum, mul_mul_mul_comm]
    rw [sum_comm]
  simp_rw [expand]
  rw [sum_comm]
  conv_lhs => enter [1, 1, 2, p]; rw [sum_comm]
  simp_rw [← mul_sum, local_record_feature_gram]
  simp [mul_ite, mul_assoc, pow_two, mul_comm]
  rw [sum_div]
  apply sum_congr rfl
  intro p _
  field_simp

/-- The product depolarizing channel in Pauli coordinates, with reconstruction
factor `1 / 2 ^ m` and local nonidentity multiplier `1 / 3`. -/
noncomputable def pauliDepolChannel {m : ℕ} {ι : Type*}
    (P : (Fin m → Fin 4) → Matrix ι ι ℂ) (c : (Fin m → Fin 4) → ℝ) : Matrix ι ι ℂ :=
  ∑ p, ((thirdRetentionWt p * c p / 2 ^ m : ℝ) : ℂ) • P p

/-- The centered record second moment is a trace pairing when the coefficients
are the real parts of the corresponding expectation values. -/
theorem local_record_chi_sq_eq_depol_trace {m : ℕ} {ι : Type*} [Fintype ι]
    (P : (Fin m → Fin 4) → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (c : (Fin m → Fin 4) → ℝ) (hc : ∀ p, (ρ * P p).trace.re = c p) :
    (∑ z, (∑ p, c p * prodRecordFeature p z) ^ 2) / 6 ^ m - 1 =
      2 ^ m * (ρ * pauliDepolChannel P c).trace.re - 1 := by
  rw [local_record_chi_sq_parseval]
  simp only [pauliDepolChannel, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, hc]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  field_simp

/-- For unit identity coefficient, the nonidentity terms give the entire
centered record second moment. -/
theorem local_record_nonidentity_sum {m : ℕ} (c : (Fin m → Fin 4) → ℝ) (h : c 0 = 1) :
    (∑ p ∈ univ.erase 0, thirdRetentionWt p * c p ^ 2) =
      (∑ z, (∑ p, c p * prodRecordFeature p z) ^ 2) / 6 ^ m - 1 := by
  rw [local_record_chi_sq_parseval, ← sum_erase_add _ _ (mem_univ 0)]
  simp [thirdRetentionWt, h]

/-- The single-qubit Pauli matrices in the computational basis, indexed by I, X, Y, Z. -/
def pauliSiteMatrix (p : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := fun a b =>
  match p with
  | 0 => if a = b then 1 else 0
  | 1 => if a = b then 0 else 1
  | 2 => if a = b then 0 else if a = 0 then -Complex.I else Complex.I
  | 3 => if a ≠ b then 0 else if a = 0 then 1 else -1

/-- The tensor Pauli matrix indexed by a string of single-qubit Pauli labels. -/
def tensorPauliMatrix {m : ℕ} (p : Fin m → Fin 4) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  fun a b => ∏ j, pauliSiteMatrix (p j) (a j) (b j)

/-- The all-identity Pauli string represents the identity matrix. -/
theorem tensor_pauli_zero_eq_one {m : ℕ} : tensorPauliMatrix (m := m) 0 = 1 := by
  classical
  ext a b
  by_cases h : a = b
  · subst b
    simp [tensorPauliMatrix, pauliSiteMatrix]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply, ite_eq_right h]
    exact prod_eq_zero (mem_univ j) (by simp [pauliSiteMatrix, hj])

/-- For a trace-one matrix the weighted nonidentity Pauli energy equals the
centered trace pairing with its locally depolarized Pauli expansion. -/
theorem physical_local_pauli_shadow_depolarizing_identity {m : ℕ}
    (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (h : ρ.trace = 1) :
    let c := fun p => (ρ * tensorPauliMatrix p).trace.re
    (∑ p ∈ univ.erase 0, thirdRetentionWt p * c p ^ 2) =
      2 ^ m * (ρ * pauliDepolChannel tensorPauliMatrix c).trace.re - 1 := by
  dsimp only
  rw [local_record_nonidentity_sum _ (by simp [tensor_pauli_zero_eq_one, h])]
  exact local_record_chi_sq_eq_depol_trace tensorPauliMatrix ρ _ (fun _ => rfl)

/-- The dithered decay base crosses one at `√2 - 1`. Physical retention
`1 / 3` lies in the strict decay regime. -/
theorem dithered_post_qft_threshold_sqrt_two {t : ℝ} (_ht : 0 ≤ t) :
    ((1 + t) / Real.sqrt 2 < 1 ↔ t < Real.sqrt 2 - 1) ∧
      (1 + (1 / 3 : ℝ)) / Real.sqrt 2 < 1 := by
  have h : 0 < Real.sqrt 2 := by positivity
  simp only [div_lt_iff₀ h, one_mul]
  exact ⟨by constructor <;> intro H <;> linarith, Real.lt_sqrt_of_sq_lt (by norm_num)⟩

/-- The rational transfer bound for the undithered record gives a decay base below one. -/
theorem undithered_post_qft_decay_base_lt_one : (701 / 500 : ℝ) / Real.sqrt 2 < 1 := by
  rw [div_lt_iff₀ (by positivity), one_mul]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-! ## Two-basin spectral and shell bounds -/

/-- In an eigenbasis, two orthonormal trial vectors of equal energy bound the
sum of the two lowest energies and the gap above the ground energy. -/
theorem two_basin_variational_gap_bound {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : OrthonormalBasis ι ℂ V) (v : Fin 2 → V) (hv : Orthonormal ℂ v)
    (g : ι) (e : ι → ℝ) (l E : ℝ) (hg : e g ≤ l) (hl : ∀ i ≠ g, l ≤ e i)
    (H : V →ₗ[ℂ] V) (he : ∀ i, H (b i) = (e i : ℂ) • b i)
    (hR : ∀ j, (inner ℂ (v j) (H (v j))).re = E) :
    e g + l ≤ 2 * E ∧ l - e g ≤ 2 * (E - e g) := by
  classical
  have hE (j : Fin 2) : ∑ i, e i * ‖inner ℂ (v j) (b i)‖ ^ 2 = E := by
    rw [← hR j]
    conv_rhs => enter [1, 3, 2]; rw [← b.sum_repr' (v j)]
    simp only [map_sum, map_smul, he, inner_sum, inner_smul_right, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [show inner ℂ (b i) (v j) * ((e i : ℂ) * inner ℂ (v j) (b i)) =
      (e i : ℂ) * (inner ℂ (v j) (b i) * inner ℂ (b i) (v j)) by ring,
      Complex.re_ofReal_mul, ← inner_conj_symm (b i) (v j)]
    simp only [Complex.mul_conj, Complex.sq_norm, Complex.ofReal_re]
  let w (i : ι) := ∑ j, ‖inner ℂ (v j) (b i)‖ ^ 2
  have ground : w g ≤ 1 := by
    simpa [w, b.orthonormal.norm_eq_one] using hv.sum_inner_products_le (s := univ) (b g)
  have total : ∑ i, w i = 2 := by
    unfold w
    rw [sum_comm]
    simp [b.sum_sq_norm_inner_left, hv.norm_eq_one]
  have energy : ∑ i, e i * w i = 2 * E := by
    simp only [w, mul_sum]
    rw [sum_comm]
    simp [hE, two_mul]
  let s := (univ : Finset ι).erase g
  have cut : ∑ i ∈ s, l * w i ≤ ∑ i ∈ s, e i * w i := by
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hl i (mem_erase.mp hi).1) (by dsimp [w]; positivity)
  have mass_split : (∑ i ∈ s, w i) + w g = 2 :=
    (sum_erase_add _ _ (mem_univ g)).trans total
  have energy_split : (∑ i ∈ s, e i * w i) + e g * w g = 2 * E :=
    (sum_erase_add _ _ (mem_univ g)).trans energy
  rw [← mul_sum, show (∑ i ∈ s, w i) = 2 - w g by linarith] at cut
  have lower : e g + l ≤ 2 * E := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr ground)]
  exact ⟨lower, by linarith⟩

/-- The nonnegative Schur root is bounded by the leakage and, for positive
complementary separation, by squared leakage divided by that separation. -/
theorem two_basin_schur_tunneling_root {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε) :
    let δ := (Real.sqrt (κ ^ 2 + 4 * ε ^ 2) - κ) / 2
    δ ^ 2 + κ * δ = ε ^ 2 ∧ 0 ≤ δ ∧ δ ≤ ε ∧ (0 < κ → δ ≤ ε ^ 2 / κ) := by
  intro δ
  have root : δ ^ 2 + κ * δ = ε ^ 2 := by
    dsimp [δ]
    nlinarith [Real.sq_sqrt (show 0 ≤ κ ^ 2 + 4 * ε ^ 2 by positivity)]
  have nonneg : 0 ≤ δ := by
    apply div_nonneg _ (by norm_num)
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε]))
  refine ⟨root, nonneg, ?_, ?_⟩
  · apply le_of_sq_le_sq _ hε
    linarith [mul_nonneg hκ nonneg]
  · intro h
    apply (le_div_iff₀ h).2
    linarith [sq_nonneg δ, mul_comm δ κ]

/-- Iterating a one-step shell bound through `R` shells gives geometric decay. -/
theorem hypercube_shell_exponential_decay (a : ℕ → ℝ) {q : ℝ} {R : ℕ}
    (hq : 0 ≤ q) (hstep : ∀ j < R, a (j + 1) ≤ q * a j) :
    a R ≤ q ^ R * a 0 := by
  induction R with
  | zero => simp
  | succ R ih =>
    calc
      a (R + 1) ≤ q * a R := hstep R (Nat.lt_succ_self R)
      _ ≤ q * (q ^ R * a 0) :=
        mul_le_mul_of_nonneg_left (ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)) hq
      _ = q ^ (R + 1) * a 0 := by rw [pow_succ', mul_assoc]

/-- The geometric upper bound on the swap-doublet gap decreases strictly with distance. -/
theorem swap_doublet_geometric_gap_mono {μ θ : ℝ} {d₁ d₂ : ℕ}
    (hμ : 0 < μ) (hθ : 0 < θ) (hθ₁ : θ < 1) (hd : d₁ < d₂) :
    2 * μ * θ ^ d₂ / (1 - θ) < 2 * μ * θ ^ d₁ / (1 - θ) := by
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hθ hθ₁ hd) (by positivity))
    (sub_pos.mpr hθ₁)

/-! ## Fourier columns and phase erasure -/

/-- Every Fourier column has absolute column sum `√Q`, which is also their maximum. -/
theorem qft_max_column_l1_norm_eq_sqrt {Q : ℕ} [NeZero Q] :
    univ.sup' univ_nonempty (fun j : Fin Q => ∑ i : Fin Q, ‖Complex.exp
      (((2 * Real.pi * i.val * j.val / Q : ℝ) : ℂ) * Complex.I) / (Real.sqrt Q : ℂ)‖) =
      Real.sqrt Q := by
  have entry (z : ℝ) : ‖Complex.exp ((z : ℂ) * Complex.I) / (Real.sqrt Q : ℂ)‖ =
      1 / Real.sqrt Q := by
    simp [Complex.norm_exp, Complex.norm_real, Real.sqrt_nonneg]
  simp_rw [entry]
  rw [sup'_const]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, Real.div_sqrt]

private theorem flat_amplitude_sq_sum {Q : ℕ} (hQ : 0 < Q) (s : ℝ) :
    (∑ _ : Fin Q, (s / Real.sqrt Q) ^ 2) = s ^ 2 := by
  have h : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp [div_pow, Real.sq_sqrt]
  field_simp

/-- The uniform unit vector and the zeroth basis vector have squared distance
`2 - 2 / √Q`, the separation visible to a stochastic Fourier approximation. -/
theorem stochastic_qft_unit_vector_separation {Q : ℕ} (hQ : 0 < Q) :
    let u : Fin Q → ℝ := fun _ => 1 / Real.sqrt Q
    let e0 : Fin Q → ℝ := fun i => if i.val = 0 then 1 else 0
    (∑ i, u i ^ 2) = 1 ∧ (∑ i, (u i - e0 i) ^ 2) = 2 - 2 / Real.sqrt Q := by
  dsimp only
  have unit := flat_amplitude_sq_sum hQ 1
  rw [one_pow] at unit
  refine ⟨unit, ?_⟩
  let : NeZero Q := ⟨hQ.ne'⟩
  have entry (i : Fin Q) :
      (1 / Real.sqrt Q - (if i.val = 0 then 1 else 0)) ^ 2 =
        (1 / Real.sqrt Q) ^ 2 + (if i = 0 then 1 - 2 / Real.sqrt Q else 0) := by
    by_cases h : i = 0
    · subst i
      simp only [Fin.val_zero, ↓reduceIte]
      ring
    · simp [h, show i.val ≠ 0 from fun hi => h (Fin.ext hi)]
  simp_rw [entry]
  rw [sum_add_distrib, unit]
  simp
  ring

/-- Removing every Fourier phase maps the total input amplitude to a constant
output. Its squared norm and normalized bin probabilities follow exactly. -/
theorem phase_erased_qft_uniform_collapse {Q : ℕ} (hQ : 0 < Q) (p : Fin Q → ℝ)
    (hp : 0 < ∑ i, p i) (y : Fin Q) :
    let a := fun _ : Fin Q => (∑ i, p i) / Real.sqrt Q
    (∑ z, (a z) ^ 2) = (∑ i, p i) ^ 2 ∧ (a y) ^ 2 / (∑ z, (a z) ^ 2) = 1 / Q := by
  dsimp only
  rw [flat_amplitude_sq_sum hQ, div_pow, Real.sq_sqrt (Nat.cast_nonneg Q)]
  exact ⟨rfl, by field_simp⟩

end ShorResearch
