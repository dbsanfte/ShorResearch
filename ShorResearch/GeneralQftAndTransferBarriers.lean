import ShorResearch.ApproximateDequantBarriers
import ShorResearch.WhiteBoxAlgebraBarriers

/-! # Fourier realignment, half-order peaks, and transfer certificates

The Fourier cut pairs the high input bit with the low output bit. In these
coordinates the only factor coupling the two subsystems is a diagonal phase.

At half order, completing the orbit in CRT coordinates expresses its signed
Fourier sum as the sum of two prime-field Gauss sums. The finite-grid
probability follows independently by counting collisions in work fibers.

Positive-vector certificates bound transfer products for arbitrary binary words.
Convexity in reciprocal exponent extends finite enclosures to the full Young
interval, including the maximum-norm endpoint.
-/

namespace ShorResearch.GeneralQftAndTransferBarriers

open Finset Matrix
open scoped Kronecker ComplexConjugate

/-! ## Dyadic Fourier matrices under local changes of basis -/

/-- The cosine of each dyadic angle starting at π/4 is irrational. -/
theorem irrational_cos_pi_div_two_pow (k : ℕ) (hk : 2 ≤ k) :
    Irrational (Real.cos (Real.pi / (2 : ℝ) ^ k)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num only [show (2 : ℝ)^2 = 4 by norm_num, Real.cos_pi_div_four]
    exact irrational_sqrt_two.div_natCast (m := 2) (by decide)
  | succ k _ ih =>
    rintro ⟨q, hq⟩
    apply ih
    refine ⟨2*q^2-1, ?_⟩
    rw [show Real.pi / (2 : ℝ)^k = 2 * (Real.pi / 2^(k+1)) by rw [pow_succ]; ring,
      Real.cos_two_mul, ← hq]
    push_cast
    rfl

/-- At three or more qubits the fourth moment cannot be a natural number. -/
theorem not_exists_nat_two_sq_add_two_inv_sin_sq (m : ℕ) (hm : 3 ≤ m) :
    let M : ℕ := 2^(m-1)
    ¬ ∃ k : ℕ, 2 * (M : ℝ)^2 + 2 / Real.sin (Real.pi / (2*M))^2 = k := by
  dsimp only
  push_cast
  let M := (2 : ℝ)^(m-1)
  let x := Real.pi / (2*M)
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by dsimp [x,M]; positivity)
    ((div_lt_iff₀ (by positivity : 0 < 2*M)).mpr (by nlinarith [Real.pi_pos]))
  rintro ⟨k, hk⟩
  change 2*M^2 + 2/Real.sin x^2 = k at hk
  let q : ℚ := k - 2*(2^(m-1) : ℚ)^2
  have hq : (q : ℝ) = 2/Real.sin x^2 := by dsimp [q]; push_cast; linarith
  apply irrational_cos_pi_div_two_pow (m-1) (by omega)
  refine ⟨1 - 4/q, ?_⟩
  change _ = Real.cos (Real.pi / M)
  rw [show Real.pi / M = 2*x by dsimp [x]; ring, Real.cos_two_mul']
  push_cast
  rw [hq]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- Realignment groups both indices of each subsystem together. -/
def realign {α β R : Type*} (U : Matrix (α × β) (α × β) R) :
    Matrix (α × α) (β × β) R := fun i j => U (i.1,j.1) (i.2,j.2)

/-- Fourth moment of the operator-Schmidt singular values. -/
noncomputable def realignFourthMoment {α β : Type*} [Fintype α] [Fintype β]
    (U : Matrix (α × β) (α × β) ℂ) : ℝ :=
  let R := realign U
  let G := R * Rᴴ
  (G * G).trace.re

private theorem realign_left {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (U : Matrix (α × β) (α × β) ℂ) :
    realign ((A ⊗ₖ B) * U) =
      (A ⊗ₖ 1) * realign U * (Bᵀ ⊗ₖ 1) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [realign, mul_apply, Fintype.sum_prod_type, one_apply, mul_ite, ite_mul,
    mul_comm]
  rw [sum_comm]
  simp only [mul_sum, mul_left_comm, mul_assoc]

private theorem realign_right {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (U : Matrix (α × β) (α × β) ℂ) :
    realign (U * (A ⊗ₖ B)) =
      (1 ⊗ₖ Aᵀ) * realign U * (1 ⊗ₖ B) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [realign, mul_apply, Fintype.sum_prod_type, one_apply, mul_ite, ite_mul,
    mul_comm]
  rw [sum_comm]
  simp only [mul_sum, mul_left_comm, mul_assoc]

private theorem tensor_unitary {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (ha : A ∈ unitaryGroup _ _)
    (hb : B ∈ unitaryGroup _ _) : A ⊗ₖ B ∈ unitaryGroup _ _ := by
  apply mem_unitaryGroup_iff.mpr
  change (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, show A * Aᴴ = 1 from mem_unitaryGroup_iff.mp ha,
    show B * Bᴴ = 1 from mem_unitaryGroup_iff.mp hb, one_kronecker_one]

/-- Arbitrary input and output unitaries local to a bipartite cut preserve its fourth moment. -/
theorem realign_fourth_moment_local {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : unitaryGroup α ℂ) (B D : unitaryGroup β ℂ)
    (U : Matrix (α × β) (α × β) ℂ) :
    realignFourthMoment ((A.val ⊗ₖ B.val) * U * (C.val ⊗ₖ D.val)) = realignFourthMoment U := by
  let L := (1 ⊗ₖ C.valᵀ) * (A.val ⊗ₖ 1)
  let R := (B.valᵀ ⊗ₖ 1) * (1 ⊗ₖ D.val)
  have hL : Lᴴ * L = 1 := mem_unitaryGroup_iff'.mp ((unitaryGroup _ _).mul_mem
    (tensor_unitary (one_mem _) (transpose_mem_unitaryGroup_iff.mpr C.property))
    (tensor_unitary A.property (one_mem _)))
  have hR : R * Rᴴ = 1 := mem_unitaryGroup_iff.mp ((unitaryGroup _ _).mul_mem
    (tensor_unitary (transpose_mem_unitaryGroup_iff.mpr B.property) (one_mem _))
    (tensor_unitary (one_mem _) D.property))
  have h : realign ((A.val ⊗ₖ B.val) * U * (C.val ⊗ₖ D.val)) = L * realign U * R := by
    rw [realign_right, realign_left]
    simp only [L, R, Matrix.mul_assoc]
  let G := realign U * (realign U)ᴴ
  have gram : (L * realign U * R) * (L * realign U * R)ᴴ = L * G * Lᴴ := by
    simp only [conjTranspose_mul, G, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R, hR, Matrix.one_mul]
  dsimp only [realignFourthMoment]
  rw [h, gram]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Lᴴ, hL, Matrix.one_mul, trace_mul_comm]
  simp only [Matrix.mul_assoc, hL, Matrix.mul_one]
  simp only [G, Matrix.mul_assoc]

/-- The permutation matrix with a one in column `σ i` of row `i`. -/
def permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℂ :=
  fun i j => if σ i = j then 1 else 0

private def permCost {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α × β → α × β) : ℕ :=
  let R := realign (fun i j => if f i = j then 1 else 0 : Matrix (α × β) (α × β) ℕ)
  let G := R * Rᵀ
  (G * G).trace

private theorem perm_moment_cast {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (σ : Equiv.Perm (α × β)) :
    realignFourthMoment (permMatrix σ) = permCost σ := by
  simp [realignFourthMoment, permCost, trace, Matrix.diag, mul_apply, conjTranspose_apply,
    realign, permMatrix, apply_ite, Complex.re_sum, Complex.mul_re, Complex.im_sum]

/-- A permutation has integral realignment fourth moment in every bipartite dimension. -/
theorem permMatrix_realign_fourth_moment_nat {d₁ d₂ : ℕ}
    (σ : Equiv.Perm (Fin d₁ × Fin d₂)) :
    ∃ k : ℕ, realignFourthMoment (permMatrix σ) = k := ⟨_, perm_moment_cast σ⟩

open private sum_exp_int_div_eq from ShorResearch.ScatteredReadout
open private grid_norm from ShorResearch.ReadoutPhaseTransition

private noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((2*Real.pi*x : ℝ) * Complex.I)

private theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  simp [phase, ← Complex.exp_conj, mul_neg, neg_mul, map_ofNat]

private theorem phase_nat (k : ℕ) : phase k = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I (k : ℤ) using 2
  push_cast
  ring

private noncomputable def fourier (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => phase (i.val*j.val/n) / (Real.sqrt n : ℂ)

private theorem fourier_unitary (n : ℕ) (hn : 0 < n) : fourier n ∈ unitaryGroup _ _ := by
  apply mem_unitaryGroup_iff.mpr
  change fourier n * (fourier n)ᴴ = 1
  ext i j
  have hsq : (Real.sqrt n : ℂ) * Real.sqrt n = (n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  have ortho := sum_exp_int_div_eq hn ((i.val : ℤ)-j.val)
  have hterm (y : ℕ) : phase (i.val*y/n + -(j.val*y/n)) =
      Complex.exp (2 * Real.pi * Complex.I * ((((i.val : ℤ)-j.val)*y : ℤ) : ℂ) / n) := by
    unfold phase
    congr 1
    push_cast
    ring
  have hd : (n : ℤ) ∣ (i.val : ℤ) - j.val ↔ i = j := by
    rw [← Nat.modEq_iff_dvd, Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    exact ⟨fun h => Fin.ext h.symm, fun h => h ▸ rfl⟩
  simp only [mul_apply, conjTranspose_apply, fourier, Complex.star_def, map_div₀, Complex.conj_ofReal,
    phase_conj, div_mul_div_comm, hsq, ← phase_add, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun y : ℕ => phase (i.val*y/n + -(j.val*y/n)))]
  simp only [hterm, ortho, hd, one_apply]
  split <;> simp [hn.ne']

private noncomputable def twist (n : ℕ) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  diagonal fun i => phase (i.1.val*i.2.val/(2*n))

private theorem twist_unitary (n : ℕ) : twist n ∈ unitaryGroup _ _ := by
  apply mem_unitaryGroup_iff.mpr
  change twist n * (twist n)ᴴ = 1
  rw [twist, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  change phase _ * conj (phase _) = 1
  rw [phase_conj, ← phase_add, add_neg_cancel]
  simp [phase]

/-- The normalized Fourier matrix on the high-input-bit/low-output-bit cut.
The factors are the two local Fourier transforms and their intervening controlled phase. -/
noncomputable def qftMatrix (m : ℕ) :
    Matrix (Fin 2 × Fin (2^(m-1))) (Fin 2 × Fin (2^(m-1))) ℂ :=
  (fourier 2 ⊗ₖ 1) * twist (2^(m-1)) * (1 ⊗ₖ fourier (2^(m-1)))

/-- In numerical order the row is `M*s+x` and the column is `2*y+t`. -/
theorem qftMatrix_apply (m : ℕ) (i j : Fin 2 × Fin (2^(m-1))) :
    let M : ℕ := 2^(m-1)
    qftMatrix m i j =
      Complex.exp ((2 * Real.pi * ((M*i.1.val+i.2.val : ℝ)*(2*j.2.val+j.1.val)/(2*M)) : ℝ) *
        Complex.I) / (Real.sqrt (2*M) : ℂ) := by
  let M : ℕ := 2^(m-1)
  have hM : (M : ℝ) ≠ 0 := by dsimp [M]; positivity
  change _ = phase _ / _
  unfold qftMatrix twist
  rw [mul_apply]
  simp [Matrix.mul_diagonal, Fintype.sum_prod_type, one_apply, mul_ite, ite_mul, fourier,
    Finset.sum_ite_irrel]
  rw [div_mul_eq_mul_div, div_mul_div_comm, ← phase_add, ← phase_add]
  congr 1
  have e : (M*i.1.val+i.2.val : ℝ)*(2*j.2.val+j.1.val)/(2*M) =
      i.1.val*j.1.val/2 + i.2.val*j.1.val/(2*M) +
      i.2.val*j.2.val/M + ↑(i.1.val*j.2.val : ℕ) := by
    push_cast
    field_simp
    ring
  dsimp only [M] at e
  push_cast at e
  rw [e, phase_add _ ((i.1.val : ℝ)*j.2.val), ← Nat.cast_mul i.1.val j.2.val, phase_nat, mul_one]
  congr 1
  ring

private theorem diagonal_moment {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (d : α × β → ℂ) :
    realignFourthMoment (diagonal d) =
      ∑ i, ∑ j, ‖∑ k : β, d (i,k) * conj (d (j,k))‖^2 := by
  let g (i j : α) := ∑ k : β, d (i,k) * conj (d (j,k))
  have gram (i j : α × α) :
      (realign (diagonal d) * (realign (diagonal d))ᴴ) i j =
        if i.1 = i.2 ∧ j.1 = j.2 then g i.1 j.1 else 0 := by
    by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;>
      simp [mul_apply, conjTranspose_apply, realign, diagonal_apply, Prod.ext_iff,
        Fintype.sum_prod_type, hi, hj, g, apply_ite, ite_mul]
  have hg (i j : α) : g j i = conj (g i j) := by simp [g, mul_comm]
  have hprod (i j : α) : (g i j * g j i).re = ‖g i j‖^2 := by
    rw [hg i j, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  let R := realign (diagonal d)
  change (∑ i, ∑ j, (R * Rᴴ) i j * (R * Rᴴ) j i).re = _
  dsimp only [R]
  simp only [gram, Fintype.sum_prod_type]
  simp [ite_and, ite_mul, Finset.sum_ite_irrel, Complex.re_sum, hprod, apply_ite]
  rfl

/-- The single-qubit-side Gram trace has two diagonal contributions and two geometric sums. -/
theorem qft_realign_fourth_moment (m : ℕ) (hm : 2 ≤ m) :
    let M : ℕ := 2^(m-1)
    realignFourthMoment (qftMatrix m) = 2*(M : ℝ)^2 + 2/Real.sin (Real.pi/(2*M))^2 := by
  let M : ℕ := 2^(m-1)
  have hM : 0 < M := (Nat.one_lt_pow (by omega : m-1 ≠ 0) (by decide : 1 < 2)).trans' (by decide : 0 < 1)
  let F : unitaryGroup (Fin M) ℂ := ⟨_, fourier_unitary M hM⟩
  let H : unitaryGroup (Fin 2) ℂ := ⟨_, fourier_unitary 2 (by decide)⟩
  refine (realign_fourth_moment_local H 1 1 F (twist M)).trans ?_
  rw [twist, diagonal_moment]
  let z (k : Fin M) := phase (k.val/(2*M))
  have hz (k : Fin M) : z k * conj (z k) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show ‖z k‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
    norm_num
  have hnorm : ‖∑ k, z k‖ = 1 / Real.sin (Real.pi/(2*M)) := by
    have h := grid_norm (N := M) (h := 0) (mem_range.mpr hM)
      (θ := 1/2) (by constructor <;> norm_num)
    rw [Nat.cast_zero, zero_add, show Real.pi * (1/2) = Real.pi/2 by ring,
      Real.sin_pi_div_two] at h
    convert h using 1
    · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => phase (k/(2*M)))]
      congr 1
      apply sum_congr rfl
      intro k _
      unfold phase
      congr 1
      push_cast
      ring
    · congr 3
      ring
  have hone : phase 0 = 1 := by simp [phase]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, zero_div, hone, map_one, mul_one]
  change (‖∑ _ : Fin M, (1 : ℂ)‖^2 + ‖∑ k, conj (z k)‖^2) +
    (‖∑ k, z k‖^2 + ‖∑ k, z k * conj (z k)‖^2) = _
  simp only [hz, ← map_sum, Complex.norm_conj, hnorm, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Complex.norm_natCast]
  ring

/-- Row orthogonality forces every finite entrywise nonnegative unitary to be a permutation. -/
theorem nonnegative_unitary_eq_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (unit : U ∈ Matrix.unitaryGroup _ _)
    (hn : ∀ i j, ∃ t : ℝ, 0 ≤ t ∧ U i j = t) : ∃ σ, U = permMatrix σ := by
  classical
  choose f pos entry using hn
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp unit
  have gram (i j : ι) : ∑ k, f i k * f j k = if i=j then 1 else 0 := by
    have H := congrArg (fun M : Matrix ι ι ℂ => (M i j).re) hu
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, entry,
      Complex.re_sum, apply_ite Complex.re] using H
  have disj {i j k : ι} (h₁ : f i k ≠ 0) (h₂ : f j k ≠ 0) : i=j := by
    by_contra ne
    have H := gram i j
    rw [ite_eq_right ne] at H
    have eq := (sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (pos i k) (pos j k))).mp H
    exact mul_ne_zero h₁ h₂ (eq k (mem_univ k))
  have exists_col (i : ι) : ∃ k, f i k ≠ 0 := by
    by_contra! H
    have h := gram i i
    simp [H] at h
  choose g hg using exists_col
  have inj : Function.Injective g := by
    intro i j eq
    exact disj (hg i) (eq ▸ hg j)
  let σ := Equiv.ofBijective g ⟨inj, Finite.surjective_of_injective inj⟩
  have off (i k : ι) (h : σ i ≠ k) : f i k = 0 := by
    obtain ⟨j, rfl⟩ := σ.surjective k
    by_contra H
    exact h (congrArg σ (disj H (hg j)))
  have on (i : ι) : f i (σ i) = 1 := by
    have h := gram i i
    rw [sum_eq_single (σ i)] at h
    · simp only [ite_true] at h
      nlinarith [pos i (σ i)]
    · intro j _ he
      simp [off i j he.symm]
    · simp
  refine ⟨σ, ?_⟩
  ext i j
  by_cases h : σ i = j
  · simpa [entry, permMatrix, h] using congrArg Complex.ofReal (h ▸ on i)
  · simp [permMatrix, entry, h, off i j h]

private theorem two_bit_cost (σ : Equiv.Perm (Fin 2 × Fin 2)) :
    permCost σ ∈ ({4,8,16} : Finset ℕ) := by
  let e := ApproximateDequantBarriers.packBits
  let swap := Equiv.prodComm (Fin 2) (Fin 2)
  let τ := e.symm.trans (σ.trans (swap.trans e))
  let R := realign (permMatrix σ)
  have align : ApproximateDequantBarriers.realign (ApproximateDequantBarriers.permMatrix τ) =
      R.submatrix e.symm e.symm := by
    ext i j
    change (if τ (e ((e.symm i).1, (e.symm j).1)) = e ((e.symm j).2, (e.symm i).2)
      then (1 : ℂ) else 0) = if σ ((e.symm i).1, (e.symm j).1) = ((e.symm i).2, (e.symm j).2)
      then 1 else 0
    simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, e.apply_eq_iff_eq]
    simp only [← swap.eq_symm_apply]
    rfl
  have moment : (ApproximateDequantBarriers.realignFourthMoment
      (ApproximateDequantBarriers.permMatrix τ)).re = realignFourthMoment (permMatrix σ) := by
    dsimp only [ApproximateDequantBarriers.realignFourthMoment]
    rw [align]
    simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    rw [Matrix.mul_assoc (R * Rᴴ)]
    apply congrArg Complex.re
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have h := ApproximateDequantBarriers.permMatrix_realign_fourth_moment τ
  rw [perm_moment_cast] at moment
  simp only [mem_insert, mem_singleton] at h ⊢
  rcases h with h | h | h <;> rw [h] at moment <;> norm_num at moment
  · exact Or.inl (by exact_mod_cast moment.symm)
  · exact Or.inr (Or.inl (by exact_mod_cast moment.symm))
  · exact Or.inr (Or.inr (by exact_mod_cast moment.symm))

/-- For every register of at least two qubits, arbitrary unitary basis changes on
the two sides of the high-bit cut leave an entry outside the nonnegative reals. -/
theorem qft_no_entrywise_nonnegative_basis (m : ℕ) (hm : 2 ≤ m)
    (A C : unitaryGroup (Fin 2) ℂ) (B D : unitaryGroup (Fin (2^(m-1))) ℂ) :
    ¬ ∀ i j, ∃ t : ℝ, 0 ≤ t ∧
      ((A.val ⊗ₖ B.val) * qftMatrix m * (C.val ⊗ₖ D.val)) i j = t := by
  intro hn
  have hq : qftMatrix m ∈ unitaryGroup _ _ := (unitaryGroup _ _).mul_mem
    ((unitaryGroup _ _).mul_mem (tensor_unitary (fourier_unitary 2 (by decide)) (one_mem _))
      (twist_unitary _)) (tensor_unitary (one_mem _) (fourier_unitary _ (by positivity)))
  obtain ⟨σ, hσ⟩ := nonnegative_unitary_eq_permMatrix _ ((unitaryGroup _ _).mul_mem
    ((unitaryGroup _ _).mul_mem (tensor_unitary A.property B.property) hq)
    (tensor_unitary C.property D.property)) hn
  have he := perm_moment_cast σ
  rw [← hσ, realign_fourth_moment_local, qft_realign_fourth_moment m hm] at he
  rcases hm.eq_or_lt with rfl | h
  · have cost := two_bit_cost σ
    change 2*(2 : ℝ)^2 + 2/Real.sin (Real.pi/(2*2))^2 = _ at he
    norm_num [Real.sin_pi_div_four, div_pow, Real.sq_sqrt] at he
    simp only [mem_insert, mem_singleton] at cost
    rcases cost with h | h | h <;> rw [h] at he <;> norm_num at he
  · exact not_exists_nat_two_sq_add_two_inv_sin_sq m h ⟨_, he⟩

/-! ## The half-order coefficient and the exact Shor bin -/

open private residueChar residueChar_val from ShorResearch.WhiteBoxAlgebraBarriers

/-- Half-order Fourier coefficient in CRT coordinates. The input to the additive
character is the residue represented by the two local powers. -/
noncomputable def darkGaussSum {p q : ℕ} (hpq : p.Coprime q)
    (a : (ZMod p)ˣ × (ZMod q)ˣ) (c : ℕ) : ℂ :=
  (∑ t : Fin (orderOf a), (-1 : ℂ)^t.val *
    WhiteBoxAlgebraBarriers.addChar (p*q)
      (((c : ZMod (p*q)) * (ZMod.chineseRemainder hpq).symm
        ((a.1 : ZMod p)^t.val, (a.2 : ZMod q)^t.val)).val : ℤ)) / orderOf a

/-- The prime-field quadratic character with its values embedded in ℂ. -/
noncomputable def complexQuadraticChar (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private theorem unit_gauss {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (ψ : AddChar (ZMod p) ℂ) :
    ∑ x : (ZMod p)ˣ, χ x * ψ x = gaussSum χ ψ := by
  classical
  let f (x : ZMod p) := χ x * ψ x
  calc
    _ = ∑ x : {x : ZMod p // x ≠ 0}, f x :=
      Fintype.sum_equiv unitsEquivNeZero _ _ fun _ => rfl
    _ = ∑ x ∈ univ.erase 0, f x := (sum_subtype _ (by simp) f).symm
    _ = ∑ x, f x := by
      have h₀ : f 0 = 0 := by simp only [f, MulChar.map_zero, zero_mul]
      simpa only [h₀, add_zero] using sum_erase_add univ f (mem_univ (0 : ZMod p))

private theorem gauss_norm {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ)
    (hu : complexQuadraticChar p u = -1) {ψ : AddChar (ZMod p) ℂ} (hψ : ψ ≠ 1) :
    ‖gaussSum (complexQuadraticChar p) ψ‖ = Real.sqrt p := by
  have hχ : complexQuadraticChar p ≠ 1 := by
    intro h
    rw [h, MulChar.one_apply_coe] at hu
    norm_num at hu
  have h := gaussSum_mul_gaussSum_eq_card hχ (AddChar.IsPrimitive.of_ne_one hψ)
  rw [← star_gaussSum_eq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ZMod.card] at h
  have hsq : ‖gaussSum (complexQuadraticChar p) ψ‖^2 = (p : ℝ) := by exact_mod_cast h
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Completing a half-size nonsquare orbit in CRT coordinates gives the negative
sum of the two local Gauss sums. Either local quadratic character restricts
to the alternating sign on this orbit. -/
theorem dark_half_order_gauss_sum_completion {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (a : (ZMod p)ˣ × (ZMod q)ˣ) (hp : complexQuadraticChar p a.1 = -1) (hq : complexQuadraticChar q a.2 = -1)
    (hc : 2*orderOf a = p.totient*q.totient)
    (P : AddChar (ZMod p) ℂ) (Q : AddChar (ZMod q) ℂ) (hP : P ≠ 1) (hQ : Q ≠ 1) :
    2 * (∑ t : Fin (orderOf a), (-1 : ℂ)^t.val *
      (P ((a.1 : ZMod p)^t.val) * Q ((a.2 : ZMod q)^t.val))) =
      -(gaussSum (complexQuadraticChar p) P + gaussSum (complexQuadraticChar q) Q) := by
  classical
  let lift (b : Bool) (t : Fin (orderOf a)) :=
    (if b then (a.1, (1 : (ZMod q)ˣ)) else 1) * a^t.val
  let weight (u : (ZMod p)ˣ × (ZMod q)ˣ) := (complexQuadraticChar p u.1 + complexQuadraticChar q u.2) * (P u.1 * Q u.2)
  have signs (b : Bool) (t : Fin (orderOf a)) :
      complexQuadraticChar p (lift b t).1 = (if b then -1 else 1) * (-1 : ℂ)^t.val ∧
      complexQuadraticChar q (lift b t).2 = (-1 : ℂ)^t.val := by
    cases b <;> simp [lift, hp, hq]
  have inj : Function.Injective (fun u : Bool × Fin (orderOf a) => lift u.1 u.2) := by
    rintro ⟨b,t⟩ ⟨d,s⟩ h
    change lift b t = lift d s at h
    have h₁ := congrArg (fun u : (ZMod p)ˣ × (ZMod q)ˣ => complexQuadraticChar p u.1) h
    have h₂ := congrArg (fun u : (ZMod p)ˣ × (ZMod q)ˣ => complexQuadraticChar q u.2) h
    rw [(signs b t).1, (signs d s).1] at h₁
    rw [(signs b t).2, (signs d s).2] at h₂
    rw [h₂] at h₁
    have he := mul_right_cancel₀ (pow_ne_zero s.val (by norm_num : (-1 : ℂ) ≠ 0)) h₁
    have hb : b = d := by cases b <;> cases d <;> norm_num at *
    subst d
    have hm := pow_eq_pow_iff_modEq.mp (mul_left_cancel h : a^t.val = a^s.val)
    refine congrArg (Prod.mk b) (Fin.ext ?_)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt s.isLt] using hm
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, by
    simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card_units_eq_totient]
      using hc⟩
  have reindex := Fintype.sum_bijective _ bij _ weight (fun _ => rfl)
  have first (t : Fin (orderOf a)) : weight (lift true t) = 0 := by
    simp only [weight, (signs true t).1, (signs true t).2, ite_true]
    ring
  have second (t : Fin (orderOf a)) : weight (lift false t) =
      2 * ((-1 : ℂ)^t.val * (P ((a.1 : ZMod p)^t.val) * Q ((a.2 : ZMod q)^t.val))) := by
    simp only [weight, (signs false t).1, (signs false t).2]
    simp [lift]
    ring
  change (∑ u : Bool × Fin (orderOf a), weight (lift u.1 u.2)) = _ at reindex
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at reindex
  simp only [first, second, sum_const_zero, zero_add, ← mul_sum] at reindex
  rw [reindex]
  have expansion (u : (ZMod p)ˣ) (v : (ZMod q)ˣ) :
      weight (u,v) = (complexQuadraticChar p u * P u)*Q v + P u*(complexQuadraticChar q v * Q v) := by dsimp [weight]; ring
  have plain {l : ℕ} [Fact l.Prime] (ψ : AddChar (ZMod l) ℂ) (hψ : ψ ≠ 1) :
      ∑ u : (ZMod l)ˣ, ψ u = -1 := by
    simpa only [← unit_gauss, MulChar.one_apply_coe, one_mul] using gaussSum_one_left hψ
  simp only [Fintype.sum_prod_type, expansion, sum_add_distrib, ← mul_sum, ← sum_mul,
    unit_gauss, plain P hP, plain Q hQ]
  ring

/-- For a half-size orbit whose generator is a nonsquare at both primes, every unit
additive character has a half-order coefficient bounded by (√p+√q)/φ(pq). -/
theorem dark_half_order_gauss_sum_bound {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p.Coprime q) (a : (ZMod p)ˣ × (ZMod q)ˣ)
    (hp : quadraticChar (ZMod p) a.1 = -1) (hq : quadraticChar (ZMod q) a.2 = -1)
    (hr : 2*orderOf a = (p*q).totient) (c : ℕ) (hc : c.Coprime (p*q)) :
    ‖darkGaussSum hpq a c‖ ≤ (Real.sqrt p + Real.sqrt q) / (p*q).totient := by
  let e := ZMod.chineseRemainder hpq
  let ψ := ((residueChar (p*q)).mulShift (c : ZMod (p*q))).compAddMonoidHom e.symm.toAddMonoidHom
  let P := ψ.compAddMonoidHom (AddMonoidHom.inl (ZMod p) (ZMod q))
  let Q := ψ.compAddMonoidHom (AddMonoidHom.inr (ZMod p) (ZMod q))
  have faithful {x : ZMod p × ZMod q} (h : ψ x = 1) : x = 0 := by
    change residueChar (p*q) (c * e.symm x) = 1 at h
    rw [residueChar, AddChar.zmodChar_apply, (Complex.isPrimitiveRoot_exp _ (NeZero.ne _)).pow_eq_one_iff_dvd] at h
    have hz := (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _))
    have hu : IsUnit (c : ZMod (p*q)) := (ZMod.coe_unitOfCoprime c hc) ▸ (ZMod.unitOfCoprime c hc).isUnit
    apply e.symm.injective
    simpa only [map_zero] using hu.mul_right_injective (hz.trans (mul_zero _).symm)
  have hP : P ≠ 1 := by
    intro eq
    have hh := faithful (x := (1,0)) (show P 1 = 1 by rw [eq]; rfl)
    exact one_ne_zero (congrArg Prod.fst hh : (1 : ZMod p) = 0)
  have hQ : Q ≠ 1 := by
    intro eq
    have hh := faithful (x := (0,1)) (show Q 1 = 1 by rw [eq]; rfl)
    exact one_ne_zero (congrArg Prod.snd hh : (1 : ZMod q) = 0)
  have factor (x : ZMod p) (y : ZMod q) : ψ (x,y) = P x * Q y :=
    by
      change ψ (x,y) = ψ (x,0) * ψ (0,y)
      simpa only [Prod.mk_add_mk, add_zero, zero_add] using ψ.map_add_eq_mul (x,0) (0,y)
  have hp' : complexQuadraticChar p a.1 = -1 := by simp [complexQuadraticChar, hp]
  have hq' : complexQuadraticChar q a.2 = -1 := by simp [complexQuadraticChar, hq]
  have complete := dark_half_order_gauss_sum_completion a hp' hq' (hr.trans (Nat.totient_mul hpq)) P Q hP hQ
  have denom : (2 : ℝ)*orderOf a = (p*q).totient := by exact_mod_cast hr
  have pos : 0 < orderOf a := orderOf_pos a
  have val (t : Fin (orderOf a)) :
      WhiteBoxAlgebraBarriers.addChar (p*q) (((c : ZMod (p*q)) *
        e.symm ((a.1 : ZMod p)^t.val, (a.2 : ZMod q)^t.val)).val : ℤ) =
        P ((a.1 : ZMod p)^t.val) * Q ((a.2 : ZMod q)^t.val) :=
    (residueChar_val _).trans (factor _ _)
  have hn := congrArg (fun z : ℂ => ‖z‖) complete
  simp only [norm_mul, Complex.norm_ofNat, norm_neg] at hn
  unfold darkGaussSum
  dsimp only [e] at val
  simp only [val, norm_div, Complex.norm_natCast, ← denom]
  apply (div_le_div_iff₀ (by exact_mod_cast pos) (by positivity)).mpr
  have ht := norm_add_le (gaussSum (complexQuadraticChar p) P) (gaussSum (complexQuadraticChar q) Q)
  rw [← hn, gauss_norm a.1 hp' hP, gauss_norm a.2 hq' hQ] at ht
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg (α := ℝ) (orderOf a))]

/-- The CRT representative of the integer −4 in a single Blum prime field. -/
def minusFourUnit {p : ℕ} (hp : p % 4 = 3) : (ZMod p)ˣ :=
  -ZMod.unitOfCoprime 4 (by
    have h : Odd p := ⟨p/2, by omega⟩
    exact h.coprime_two_left.pow_left 2)

private theorem minus_four_local {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (hg : orderOf (4 : ZMod p) = (p-1)/2) :
    quadraticChar (ZMod p) (minusFourUnit hp) = -1 ∧
    orderOf (minusFourUnit hp) = 2*((p-1)/2) := by
  have hp₂ : p ≠ 2 := by omega
  have hn : (2 : ZMod p) ≠ 0 := by
    exact (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have val : (minusFourUnit hp : ZMod p) = -4 := by
    simp [minusFourUnit, ZMod.coe_unitOfCoprime]
  have neg : quadraticChar (ZMod p) (-1) = -1 := by
    simpa only [legendreSym, Int.cast_neg, Int.cast_one] using
      (legendreSym.at_neg_one hp₂).trans (ZMod.χ₄_nat_three_mod_four hp)
  have four : quadraticChar (ZMod p) 4 = 1 := by
    rw [show (4 : ZMod p) = 2^2 by norm_num]
    exact quadraticChar_sq_one' hn
  have ho : orderOf (-1 : ZMod p) = 2 := by simp [orderOf_neg_one, ZMod.ringChar_zmod_n, hp₂]
  have co : Nat.Coprime 2 ((p-1)/2) := (show Odd ((p-1)/2) from ⟨p/4, by omega⟩).coprime_two_left
  constructor
  · rw [val, neg_eq_neg_one_mul, map_mul, neg, four, mul_one]
  · rw [← orderOf_units, val, neg_eq_neg_one_mul,
      (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [ho,hg]), ho, hg]

/-- For Blum primes, coprime local quadratic-residue orders generated by four
give the half-order bound at base −4 for every unit additive frequency. -/
theorem minus_four_dark_half_order_bound {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q)
    (hp : p % 4 = 3) (hq : q % 4 = 3) (hco : ((p-1)/2).Coprime ((q-1)/2))
    (hgp : orderOf (4 : ZMod p) = (p-1)/2) (hgq : orderOf (4 : ZMod q) = (q-1)/2)
    (c : ℕ) (hc : c.Coprime (p*q)) :
    let cop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hne
    ‖darkGaussSum cop (minusFourUnit hp, minusFourUnit hq) c‖ ≤
      (Real.sqrt p + Real.sqrt q) / (p*q).totient := by
  dsimp only
  obtain ⟨sp,op⟩ := minus_four_local hp hgp
  obtain ⟨sq',oq⟩ := minus_four_local hq hgq
  apply dark_half_order_gauss_sum_bound _ _ sp sq' _ c hc
  rw [Prod.orderOf_mk, op, oq, Nat.lcm_mul_left, hco.lcm_eq_mul, Nat.totient_mul
    ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hne),
    Nat.totient_prime (Fact.out : p.Prime), Nat.totient_prime (Fact.out : q.Prime)]
  have ep : p-1 = 2*((p-1)/2) := by omega
  have eq : q-1 = 2*((q-1)/2) := by omega
  conv_rhs => rw [ep, eq]
  ring

/-- At the exact half-grid bin each work-register fiber adds coherently.
Cauchy–Schwarz on the residue counts gives the inverse-order lower bound. -/
theorem shor_half_bin_prob_ge_inv_order {G : Type*} [Group G] [DecidableEq G]
    (a : G) {Q : ℕ} (hr : 0 < orderOf a) (hQ : 0 < Q) (er : 2 ∣ orderOf a) (eQ : 2 ∣ Q) :
    ScatteredReadout.shorProb a Q (Q/2) = ScatteredReadout.shorProb a Q 0 ∧
      1 / (orderOf a : ℝ) ≤ ScatteredReadout.shorProb a Q 0 := by
  have phase_one (i j : ℕ) (h : a^i = a^j) :
      Complex.exp (2 * Real.pi * Complex.I *
        (((Q/2 : ℕ) * ((i : ℤ)-j) : ℤ) : ℂ) / Q) = 1 := by
    obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp ((pow_eq_pow_iff_modEq.mp h.symm).of_dvd er)
    have he := Nat.div_mul_cancel eQ
    have hhalf : ((Q/2 : ℕ) : ℂ)*2 = Q := by exact_mod_cast he
    rw [hk, Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (↑(Q/2 : ℕ) * (2*k)) / Q =
        k * (2*Real.pi*Complex.I) by
      field_simp [Nat.cast_ne_zero.mpr hQ.ne']
      linear_combination k * hhalf]
    exact Complex.exp_int_mul_two_pi_mul_I k
  constructor
  · simp only [ScatteredReadout.shorProb]
    congr 2
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs with h
    · rw [phase_one i j h]
      simp
    · rfl
  · let b (i : ℕ) : Fin (orderOf a) := ⟨i % orderOf a, Nat.mod_lt _ hr⟩
    let c (s : Fin (orderOf a)) : ℝ := ((range Q).filter (fun i => b i = s)).card
    have sumc : ∑ s, c s = Q := by
      dsimp only [c]
      exact_mod_cast (card_eq_sum_card_fiberwise (s := range Q) (t := univ)
        (f := b) (fun _ _ => mem_univ _)).symm.trans (card_range Q)
    have coll (i j : ℕ) : a^i = a^j ↔ b j = b i := by
      rw [pow_eq_pow_iff_modEq, Fin.ext_iff]
      exact eq_comm
    have row (i : ℕ) : (∑ j ∈ range Q, if b j = b i then (1 : ℝ) else 0) = c (b i) := by
      simp [c, sum_boole]
    have mass : (∑ i ∈ range Q, c (b i)) = ∑ s, c s^2 := by
      rw [← sum_fiberwise_of_maps_to (s := range Q) (t := univ) (g := b) (fun _ _ => mem_univ _)]
      apply sum_congr rfl
      intro s _
      rw [sum_congr rfl (fun i hi => congrArg c (mem_filter.mp hi).2)]
      simp [c, sq]
    have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := c)
    rw [sumc, card_univ, Fintype.card_fin] at cs
    simp only [ScatteredReadout.shorProb, Nat.cast_zero, zero_mul, Int.cast_zero, mul_zero,
      zero_div, Complex.exp_zero, coll, Complex.re_sum, apply_ite Complex.re, Complex.one_re,
      Complex.zero_re, row, mass]
    exact (div_le_div_iff₀ (by exact_mod_cast hr) (by positivity)).mpr (by linarith)

/-! ## Transfer words and reciprocal-exponent certificates -/

/-- Matrix product for a binary transfer word, with the head acting last on the vector. -/
noncomputable def wordOp {B : ℕ} (T : Bool → Matrix (Fin B) (Fin B) ℝ) :
    List Bool → Matrix (Fin B) (Fin B) ℝ
  | [] => 1
  | b :: w => T b * wordOp T w

/-- A common positive vector certifies every binary word using just its letter counts. -/
theorem finiteState_transfer_word_bound {B : ℕ} (T : Bool → Matrix (Fin B) (Fin B) ℝ)
    (v : Fin B → ℝ) (lam : Bool → ℝ) (hv : ∀ i, 0 < v i)
    (hT : ∀ b i j, 0 ≤ T b i j) (h : ∀ b i, (T b *ᵥ v) i ≤ lam b * v i)
    (w : List Bool) (i : Fin B) :
    (wordOp T w *ᵥ v) i ≤ lam false ^ w.count false * lam true ^ w.count true * v i := by
  have hl (b : Bool) : 0 ≤ lam b :=
    nonneg_of_mul_nonneg_left ((sum_nonneg (s := univ) fun j _ => mul_nonneg (hT b i j) (hv j).le).trans
      (h b i)) (hv i)
  induction w generalizing i with
  | nil => simp [wordOp]
  | cons b w ih =>
    let K := lam false ^ w.count false * lam true ^ w.count true
    have hk : 0 ≤ K := mul_nonneg (pow_nonneg (hl _) _) (pow_nonneg (hl _) _)
    calc
      _ = ∑ j, T b i j * (wordOp T w *ᵥ v) j := by rw [wordOp, ← mulVec_mulVec]; rfl
      _ ≤ ∑ j, T b i j * (K*v j) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih j) (hT b i j)
      _ = K * (T b *ᵥ v) i := by simp only [mulVec, dotProduct, mul_sum, mul_left_comm]
      _ ≤ K * (lam b * v i) := mul_le_mul_of_nonneg_left (h b i) hk
      _ = _ := by cases b <;> simp [K, pow_succ] <;> ring

/-- Finite nonnegative sequences interpolate log-convexly in the reciprocal exponent. -/
theorem lp_norm_log_convex_reciprocal {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    {p₁ p₂ p θ : ℝ} (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hp : 0 < p)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (he : 1/p = (1-θ)/p₁ + θ/p₂) :
    (∑ i, f i ^ p) ^ (1/p) ≤
      (∑ i, f i ^ p₁) ^ ((1-θ)/p₁) * (∑ i, f i ^ p₂) ^ (θ/p₂) := by
  rcases hθ.1.eq_or_lt with e | ht
  · subst θ
    simp at he ⊢
    rw [he]
  rcases hθ.2.eq_or_lt with e | hu
  · subst θ
    simp at he ⊢
    rw [he]
  let a := 1-θ
  have ha : 0 < a := sub_pos.mpr hu
  have ht' : (p₁/a).HolderTriple (p₂/θ) p :=
    ⟨by simpa [a, one_div] using he.symm, div_pos h₁ ha, div_pos h₂ ht⟩
  have bound := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg univ (f := fun i => f i ^ a)
    (g := fun i => f i ^ θ) ht' (fun i _ => Real.rpow_nonneg (hf i) _)
    (fun i _ => Real.rpow_nonneg (hf i) _)
  have e (i : α) : f i ^ a * f i ^ θ = f i := by
    rw [← Real.rpow_add_of_nonneg (hf i) ha.le ht.le, show a+θ = 1 by dsimp [a]; ring,
      Real.rpow_one]
  simp only [e, ← Real.rpow_mul (hf _), show a*(p₁/a) = p₁ by field_simp, show θ*(p₂/θ) = p₂ by field_simp] at bound
  have hn (u : ℝ) : 0 ≤ ∑ i, f i^u := sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _
  have hpow := Real.rpow_le_rpow (hn p) bound (by positivity : 0 ≤ 1/p)
  rw [Real.mul_rpow (Real.rpow_nonneg (hn _) _) (Real.rpow_nonneg (hn _) _),
    ← Real.rpow_mul (hn _), ← Real.rpow_mul (hn _)] at hpow
  rwa [show p / (p₁/a) * (1/p) = (1-θ)/p₁ by dsimp [a]; field_simp,
    show p / (p₂/θ) * (1/p) = θ/p₂ by field_simp] at hpow

/-- Logarithm of the finite ℓᵖ norm at reciprocal exponent u, including the
maximum norm at u = 0. -/
noncomputable def logReciprocalNorm {α : Type*} [Fintype α] (f : α → ℝ) (u : ℝ) : ℝ :=
  if u = 0 then Real.log (⨆ i, f i) else u * Real.log (∑ i, f i ^ u⁻¹)

private theorem convex_log_norm {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hn : ∃ i, 0 < f i) :
    ConvexOn ℝ (Set.Ici 0) (logReciprocalNorm f) := by
  obtain ⟨i,hi⟩ := hn
  let S (u : ℝ) := ∑ j, f j^u⁻¹
  have hS (u : ℝ) : 0 < S u := sum_pos' (fun j _ => Real.rpow_nonneg (hf j) _)
    ⟨i, mem_univ _, Real.rpow_pos_of_pos hi _⟩
  have interior : ConvexOn ℝ (Set.Ioi 0) (logReciprocalNorm f) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy a b ha hb hab
    change 0 < x at hx
    change 0 < y at hy
    let z := a*x+b*y
    have hz : 0 < z := by
      rcases ha.eq_or_lt with rfl | h
      · simpa [z, show b = 1 by linarith] using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
    have ht := lp_norm_log_convex_reciprocal f hf (p₁ := x⁻¹) (p₂ := y⁻¹) (p := z⁻¹)
      (θ := b) (inv_pos.mpr hx) (inv_pos.mpr hy) (inv_pos.mpr hz) ⟨hb, by linarith⟩ (by
        simp only [div_inv_eq_mul, one_mul, show 1-b = a by linarith]; rfl)
    simp only [div_inv_eq_mul, one_mul, show 1-b = a by linarith] at ht
    change S z ^ z ≤ S x ^ (a*x) * S y ^ (b*y) at ht
    have hh := Real.log_le_log (Real.rpow_pos_of_pos (hS _) _) ht
    rw [Real.log_mul (Real.rpow_pos_of_pos (hS x) _).ne' (Real.rpow_pos_of_pos (hS y) _).ne',
      Real.log_rpow (hS z), Real.log_rpow (hS x), Real.log_rpow (hS y)] at hh
    change logReciprocalNorm f z ≤ a*logReciprocalNorm f x + b*logReciprocalNorm f y
    simp only [logReciprocalNorm, ite_eq_right hx.ne', ite_eq_right hy.ne', ite_eq_right hz.ne']
    change z * Real.log (S z) ≤ _
    simpa only [S, mul_assoc] using hh
  apply convexOn_of_slope_mono_adjacent (convex_Ici _)
  intro x y z hx hz hxy hyz
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl | h
  · let M := ⨆ j, f j
    have hM : 0 < M := hi.trans_le (Finite.le_ciSup f i)
    have hdiff : 0 ≤ y⁻¹-z⁻¹ := sub_nonneg.mpr ((inv_le_inv₀ (hxy.trans hyz) hxy).mpr hyz.le)
    have hbound : S y ≤ M^(y⁻¹-z⁻¹) * S z := by
      rw [show M^(y⁻¹-z⁻¹) * S z = ∑ j, M^(y⁻¹-z⁻¹) * f j^z⁻¹ by rw [← mul_sum]]
      apply sum_le_sum
      intro j _
      calc
        _ = f j^(y⁻¹-z⁻¹) * f j^z⁻¹ := by
          rw [← Real.rpow_add_of_nonneg (hf _) hdiff (inv_nonneg.mpr (hxy.trans hyz).le),
            sub_add_cancel]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hf _) (Finite.le_ciSup f _) hdiff)
          (Real.rpow_nonneg (hf _) _)
    have hh := Real.log_le_log (hS y) hbound
    rw [Real.log_mul (Real.rpow_pos_of_pos hM _).ne' (hS z).ne', Real.log_rpow hM] at hh
    have key := mul_le_mul_of_nonneg_left hh (mul_pos hxy (hxy.trans hyz)).le
    have e : y*z*(y⁻¹-z⁻¹) = z-y := by field_simp [(hxy.trans hyz).ne']
    simp only [logReciprocalNorm, ite_eq_right hxy.ne', ite_eq_right (hxy.trans hyz).ne', ite_true, sub_zero]
    apply (div_le_div_iff₀ hxy (sub_pos.mpr hyz)).mpr
    dsimp only [S, M] at key
    rw [mul_add, ← mul_assoc, e] at key
    linarith only [key]
  · exact interior.slope_mono_adjacent h (h.trans (hxy.trans hyz)) hxy hyz

/-- The logarithm of the Young product with reciprocal exponents x and 2−2x
is convex on the full interval from p = 2 to p = 1, including q = ∞. -/
theorem young_reciprocal_convexity {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (hF : ∃ i, 0 < f i) (hG : ∃ j, 0 < g j) :
    ConvexOn ℝ (Set.Icc (1/2) 1) (fun x => 2*logReciprocalNorm f x + logReciprocalNorm g (2-2*x)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := (convex_log_norm f hf hF).2 (x := x) (y := y) (Set.mem_Ici.mpr (by linarith [hx.1]))
    (Set.mem_Ici.mpr (by linarith [hy.1]))
    ha hb hab
  have k := (convex_log_norm g hg hG).2 (x := 2-2*x) (y := 2-2*y)
    (Set.mem_Ici.mpr (by linarith [hx.2])) (Set.mem_Ici.mpr (by linarith [hy.2])) ha hb hab
  simp only [smul_eq_mul] at h k ⊢
  rw [show a*(2-2*x)+b*(2-2*y) = 2-2*(a*x+b*y) by linarith] at k
  linarith

/-- The affine extension of a convex function's secant bounds it below on the right. -/
theorem convex_secant_lower {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    {x y z : ℝ} (hx : x ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y ≤ z) :
    f y + (z-y)*((f y-f x)/(y-x)) ≤ f z := by
  rcases hyz.eq_or_lt with rfl | h
  · simp
  · have hs := (le_div_iff₀ (sub_pos.mpr h)).mp (hf.slope_mono_adjacent hx hz hxy h)
    linarith

private theorem lower_on_right {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    {x y z l u : ℝ} (hx : x ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y ≤ z)
    (hu : f x ≤ u) (hl : l ≤ f y) :
    l + (z-y)*((l-u)/(y-x)) ≤ f z := by
  refine le_trans (add_le_add hl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_sub hl hu) (sub_nonneg.mpr hxy.le))
    (sub_nonneg.mpr hyz))) (convex_secant_lower hf hx hz hxy hyz)

private theorem lower_on_left {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    {x y z l u : ℝ} (hx : x ∈ S) (hz : z ∈ S) (hxy : x ≤ y) (hyz : y < z)
    (hl : l ≤ f y) (hu : f z ≤ u) :
    l - (y-x)*((u-l)/(z-y)) ≤ f x := by
  rcases hxy.eq_or_lt with rfl | h
  · simpa using hl
  · have hs := (div_le_iff₀ (sub_pos.mpr h)).mp (hf.slope_mono_adjacent hx hz h hyz)
    have line := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub hu hl) (sub_nonneg.mpr hyz.le))
      (sub_nonneg.mpr h.le)
    linarith

/-- Six outward enclosures from the 14/41 mask certificate imply its rational
positive margin over the entire reciprocal-exponent interval. -/
theorem continuum_lower_of_six_enclosures {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (1/2) 1) f)
    (h₀ : f (5/6) ∈ Set.Icc 0.00022910 0.00024054)
    (h₁ : f (16/19) ∈ Set.Icc 0.00005548 0.00006702)
    (h₂ : f (27/32) ∈ Set.Icc 0.00004728 0.00005883)
    (h₃ : f (38/45) ∈ Set.Icc 0.00004618 0.00005774)
    (h₄ : f (11/13) ∈ Set.Icc 0.00004951 0.00006109)
    (h₅ : f (6/7) ∈ Set.Icc 0.00028238 0.00029407)
    {x : ℝ} (hx : x ∈ Set.Icc (1/2) 1) : 4833/700000000 ≤ f x := by
  have left {y z l u : ℝ} (hy : x ≤ y) (hl : l ≤ f y) (hu : f z ≤ u)
      (hz : z ∈ Set.Icc (1/2) 1) (hyz : y < z) :=
    lower_on_left hf hx hz hy hyz hl hu
  have right {y z l u : ℝ} (hz : z ≤ x) (hu : f y ≤ u) (hl : l ≤ f z)
      (hy : y ∈ Set.Icc (1/2) 1) (hyz : y < z) :=
    lower_on_right hf hy hx hyz hz hu hl
  rcases le_or_gt x (5/6) with h | h
  · have k := left h h₀.1 h₁.2 (by constructor <;> norm_num) (by norm_num)
    linarith
  rcases le_or_gt x (16/19) with h' | h'
  · have k := left h' h₁.1 h₂.2 (by constructor <;> norm_num) (by norm_num)
    linarith
  rcases le_or_gt x (38/45) with h'' | h''
  · have k := left h'' h₃.1 h₄.2 (by constructor <;> norm_num) (by norm_num)
    linarith
  rcases le_or_gt x (11/13) with h₄' | h₄'
  · have k := right h''.le h₁.2 h₃.1 (by constructor <;> norm_num) (by norm_num)
    linarith
  rcases le_or_gt x (6/7) with h₅' | h₅'
  · have k := right h₄'.le h₂.2 h₄.1 (by constructor <;> norm_num) (by norm_num)
    linarith
  · have k := right h₅'.le h₀.2 h₅.1 (by constructor <;> norm_num) (by norm_num)
    linarith

/-! ## Fourth Pauli moments of pure product states -/

/-- A pure qubit has normalized fourth Pauli moment at least two thirds. -/
theorem pure_qubit_fourth_moment_ge (x y z : ℝ) (h : x^2+y^2+z^2 = 1) :
    2/3 ≤ (1+x^4+y^4+z^4)/2 := by
  nlinarith [sq_nonneg (x^2-y^2), sq_nonneg (x^2-z^2), sq_nonneg (y^2-z^2),
    congrArg (fun t : ℝ => t^2) h]

/-- The normalized fourth Pauli moment of a pure product state is at least (2/3)ⁿ. -/
theorem product_fourth_moment_ge {n : ℕ} (x y z : Fin n → ℝ)
    (h : ∀ i, x i^2+y i^2+z i^2 = 1) :
    (2/3 : ℝ)^n ≤ ∏ i, ((1+(x i)^4+(y i)^4+(z i)^4)/2) := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using prod_le_prod₀ (s := univ) (f := fun _ : Fin n => (2/3 : ℝ))
    (fun _ _ => by norm_num) (fun i _ => pure_qubit_fourth_moment_ge _ _ _ (h i))

/-- The base-two negative logarithm of the product moment is at most n log₂(3/2). -/
theorem product_magic_entropy_le {n : ℕ} (x y z : Fin n → ℝ)
    (h : ∀ i, x i^2+y i^2+z i^2 = 1) :
    -Real.log (∏ i, ((1+(x i)^4+(y i)^4+(z i)^4)/2)) / Real.log 2 ≤
      n * (Real.log (3/2) / Real.log 2) := by
  have hh := Real.log_le_log (by positivity : 0 < (2/3 : ℝ)^n) (product_fourth_moment_ge x y z h)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hh
  rw [Real.log_div (by norm_num) (by norm_num), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le

/-- The normalized Pauli fourth moment after a global Clifford's signed
permutation of the product-state Pauli expectations is at least (2/3)ⁿ. -/
theorem clifford_product_fourth_moment_ge {n : ℕ} (x y z : Fin n → ℝ)
    (h : ∀ i, x i^2+y i^2+z i^2 = 1) (σ : Equiv.Perm (Fin n → Fin 4))
    (negative : (Fin n → Fin 4) → Bool) :
    (2/3 : ℝ)^n ≤ (∑ s : Fin n → Fin 4, ((if negative s then -1 else 1) *
      ∏ i, ![1, x i, y i, z i] (σ s i))^4) / 2^n := by
  let d (i : Fin n) : Fin 4 → ℝ := ![1, x i, y i, z i]
  have sign (s : Fin n → Fin 4) : ((if negative s then -1 else 1) : ℝ)^4 = 1 := by
    cases negative s <;> norm_num
  have localSum (i : Fin n) : ∑ j, d i j^4 = 1 + x i^4 + y i^4 + z i^4 := by
    rw [Fin.sum_univ_four]
    dsimp [d]
    norm_num
  simp only [mul_pow, sign, one_mul, ← prod_pow]
  change _ ≤ (∑ s, ∏ i, (d i (σ s i))^4) / 2^n
  rw [Equiv.sum_comp σ (fun s => ∏ i, (d i (s i))^4), ← Fintype.prod_sum (fun i j => d i j^4)]
  simp only [localSum]
  simpa only [prod_div_distrib, prod_const, card_univ, Fintype.card_fin] using
    product_fourth_moment_ge x y z h

#print axioms irrational_cos_pi_div_two_pow
#print axioms not_exists_nat_two_sq_add_two_inv_sin_sq
#print axioms realign_fourth_moment_local
#print axioms permMatrix_realign_fourth_moment_nat
#print axioms qftMatrix_apply
#print axioms qft_realign_fourth_moment
#print axioms nonnegative_unitary_eq_permMatrix
#print axioms qft_no_entrywise_nonnegative_basis
#print axioms dark_half_order_gauss_sum_completion
#print axioms dark_half_order_gauss_sum_bound
#print axioms minus_four_dark_half_order_bound
#print axioms shor_half_bin_prob_ge_inv_order
#print axioms finiteState_transfer_word_bound
#print axioms lp_norm_log_convex_reciprocal
#print axioms young_reciprocal_convexity
#print axioms convex_secant_lower
#print axioms continuum_lower_of_six_enclosures
#print axioms pure_qubit_fourth_moment_ge
#print axioms product_fourth_moment_ge
#print axioms product_magic_entropy_le
#print axioms clifford_product_fourth_moment_ge

end ShorResearch.GeneralQftAndTransferBarriers
