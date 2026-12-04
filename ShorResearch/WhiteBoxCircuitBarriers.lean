import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# White-box circuit dequantization barriers

Finite-dimensional certificates for the phase/work cut, exact stabilizer
decompositions, Pauli backpropagation and the unary-clock moment relaxation.
All matrix entries use the computational basis.
-/

namespace ShorResearch.WhiteBoxCircuitBarriers

open scoped BigOperators Matrix
open Finset

variable {α β γ ι : Type*}

/-! ## Schmidt rank and captured Schmidt mass -/

/-- Coefficient matrix of the unnormalized coherent graph of a function. -/
noncomputable def fiberMatrix [DecidableEq β] (f : α → β) : Matrix α β ℂ :=
  Matrix.of fun x y => if f x = y then 1 else 0

/-- The Schmidt rank across the label/work cut counts the occupied fibers. -/
theorem fiberState_schmidtRank_eq_image_card [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) : (fiberMatrix f).rank = (univ.image f).card := by
  let S := univ.image f
  let e (y : S) : β → ℂ := Pi.single (y : β) (1 : ℂ)
  have hr : Set.range (fiberMatrix f).row = Set.range e := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨f x, mem_image_of_mem _ (mem_univ _)⟩, ?_⟩
      ext y
      simp [e, Pi.single_apply, fiberMatrix, Matrix.row, eq_comm]
    · rintro ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      refine ⟨x, ?_⟩
      ext y
      simp [e, Pi.single_apply, fiberMatrix, Matrix.row, eq_comm]
  have hi : LinearIndependent ℂ e :=
    (Pi.linearIndependent_single_one β ℂ).comp _ Subtype.val_injective
  rw [Matrix.rank_eq_finrank_span_row, hr, finrank_span_eq_card hi, Fintype.card_coe]

/-- The powers in a phase register cover the first minimum of its size and the order. -/
theorem shorPreQFT_schmidtRank_eq_min_order {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Q : ℕ) (a : G) :
    (fiberMatrix (fun x : Fin Q => a ^ (x : ℕ))).rank = min Q (orderOf a) := by
  rw [fiberState_schmidtRank_eq_image_card]
  let m := min Q (orderOf a)
  have hm : m ≤ Q := min_le_left ..
  have hr : m ≤ orderOf a := min_le_right ..
  have he : univ.image (fun x : Fin Q => a ^ (x : ℕ)) =
      univ.image (fun x : Fin m => a ^ (x : ℕ)) := by
    ext y
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨x % orderOf a, lt_min ((Nat.mod_le ..).trans_lt x.isLt)
        (Nat.mod_lt _ (orderOf_pos a))⟩, pow_mod_orderOf ..⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x, x.isLt.trans_le hm⟩, rfl⟩
  rw [he, card_image_of_injective]
  · simp [m]
  · intro x y h
    exact Fin.ext (pow_injOn_Iio_orderOf (x.isLt.trans_le hr) (y.isLt.trans_le hr) h)

/-- The complementary register retains the phase label and a copy of the full work label. -/
noncomputable def projectedWorkMatrix [DecidableEq β] [DecidableEq γ] (f : α → β) (π : β → γ) :
    Matrix (α × β) γ ℂ :=
  Matrix.of fun p u => if f p.1 = p.2 ∧ π p.2 = u then 1 else 0

/-- A projected work register has one Schmidt coefficient per occupied projected label. -/
theorem projected_work_rank_eq_image_card [Fintype α] [Finite β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (f : α → β) (π : β → γ) :
    (projectedWorkMatrix f π).rank = (univ.image (π ∘ f)).card := by
  let A := projectedWorkMatrix f π
  let C := fiberMatrix (π ∘ f)
  have hrow (x : α) : A.row (x, f x) = C.row x := by
    ext u
    simp [A, C, Matrix.row, projectedWorkMatrix, fiberMatrix]
  rw [← fiberState_schmidtRank_eq_image_card, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range A.row)) =
    Module.finrank ℂ (Submodule.span ℂ (Set.range C.row))
  apply congrArg (fun P : Submodule ℂ (γ → ℂ) => Module.finrank ℂ P)
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨⟨x, z⟩, rfl⟩
    by_cases h : f x = z
    · subst z
      exact hrow x ▸ Submodule.subset_span (Set.mem_range_self x)
    · have hz : A.row (x, z) = 0 := by
        ext u
        simp [A, Matrix.row, projectedWorkMatrix, h]
      rw [hz]
      exact Submodule.zero_mem _
  · rintro _ ⟨x, rfl⟩
    rw [← hrow]
    exact Submodule.subset_span (Set.mem_range_self _)

/-- Cauchy–Schwarz bounds the captured Schmidt mass by the purity on the selected indices. -/
theorem schmidt_fidelity_le_sqrt_rank_purity (p : ι → ℝ) (S : Finset ι) :
    ∑ i ∈ S, p i ≤ Real.sqrt ((S.card : ℝ) * ∑ i ∈ S, p i ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) p

/-- The full purity gives a bound independent of which coefficients are retained. -/
theorem schmidt_fidelity_le_sqrt_rank_total_purity [Fintype ι] (p : ι → ℝ) (S : Finset ι) :
    ∑ i ∈ S, p i ≤ Real.sqrt ((S.card : ℝ) * ∑ i, p i ^ 2) := by
  apply (schmidt_fidelity_le_sqrt_rank_purity p S).trans
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (sum_le_univ_sum_of_nonneg fun i => sq_nonneg (p i)) (Nat.cast_nonneg _))

/-! ## Cyclotomic lower bound on exact stabilizer rank -/

/-- A complex coordinate with rational real and imaginary parts. -/
def IsGaussianRat (z : ℂ) : Prop := ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I

/-- The Gaussian-rational relaxation of exact stabilizer rank. Each summand
has one arbitrary global scalar, covering the usual stabilizer normal form. -/
def HasStabilizerRankAtMost (ψ : ι → ℂ) (s : ℕ) : Prop :=
  ∃ (c : Fin s → ℂ) (φ : Fin s → ι → ℂ), (∀ l i, IsGaussianRat (φ l i)) ∧
    ∀ i, ψ i = ∑ l, c l * φ l i

/-- Each global scalar supplies at most two rational dimensions of coordinates. -/
theorem stabilizerRank_ge_coordSpan_dim {ψ : ι → ℂ} {s r : ℕ}
    (hs : HasStabilizerRankAtMost ψ s) (v : Fin r → ι)
    (hi : LinearIndependent ℚ fun k => ψ (v k)) : r ≤ 2 * s := by
  obtain ⟨c, φ, hφ, hψ⟩ := hs
  let g : Fin s ⊕ Fin s → ℂ := Sum.elim c (fun l => Complex.I * c l)
  let W := Submodule.span ℚ (Set.range g)
  have hm (i : ι) : ψ i ∈ W := by
    rw [hψ]
    apply Submodule.sum_mem
    intro l _
    obtain ⟨a, b, hab⟩ := hφ l i
    have h (u : Fin s ⊕ Fin s) : g u ∈ W := Submodule.subset_span (Set.mem_range_self u)
    convert W.add_mem (W.smul_mem a (h (.inl l))) (W.smul_mem b (h (.inr l))) using 1
    rw [hab]
    simp [g, Algebra.smul_def]
    ring
  have hle : Submodule.span ℚ (Set.range fun k => ψ (v k)) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hm _)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite _ (Set.finite_range g)
  have hd := (Submodule.finrank_mono hle).trans (finrank_range_le_card (R := ℚ) g)
  rw [finrank_span_eq_card hi] at hd
  simpa [two_mul] using hd

private theorem gaussian_sum {I : Type*} (S : Finset I) {f : I → ℂ}
    (h : ∀ i, IsGaussianRat (f i)) : IsGaussianRat (∑ i ∈ S, f i) := by
  choose a b hab using h
  refine ⟨∑ i ∈ S, a i, ∑ i ∈ S, b i, ?_⟩
  simp [hab, sum_add_distrib, sum_mul]

private theorem gaussian_mul {z w : ℂ} (hz : IsGaussianRat z) (hw : IsGaussianRat w) :
    IsGaussianRat (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  refine ⟨a * c - b * d, a * d + b * c, ?_⟩
  push_cast
  linear_combination (b : ℂ) * d * Complex.I_sq

private theorem rank_projective_map [Fintype α] {ψ : α → ℂ} {s : ℕ}
    (A : Matrix β α ℂ) (z : ℂ) (hA : ∀ x y, IsGaussianRat (A x y))
    (hs : HasStabilizerRankAtMost ψ s) : HasStabilizerRankAtMost ((z • A) *ᵥ ψ) s := by
  obtain ⟨c, φ, hφ, hψ⟩ := hs
  refine ⟨fun l => z * c l, fun l => A *ᵥ φ l, ?_, ?_⟩
  · intro l i
    exact gaussian_sum univ fun j => gaussian_mul (hA i j) (hφ l j)
  · intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, hψ, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro j _
    ring

/-- Invariance under reversible projectively Gaussian changes of basis. This is the
matrix property of Clifford generators: H has one common normalization, S has entries
in the Gaussian rationals, and CNOT is a permutation. -/
theorem stabilizerRank_projective_basis_change [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι ℂ) (z w : ℂ) (hA : ∀ i j, IsGaussianRat (A i j))
    (hC : ∀ i j, IsGaussianRat (C i j)) (hinv : (w • C) * (z • A) = 1)
    (ψ : ι → ℂ) (s : ℕ) :
    HasStabilizerRankAtMost ((z • A) *ᵥ ψ) s ↔ HasStabilizerRankAtMost ψ s := by
  refine ⟨fun h => ?_, rank_projective_map A z hA⟩
  simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using rank_projective_map C w hC h

/-- The Griffiths–Niu branch numerator, omitting the common scalar `2 ^ (-j)`. -/
noncomputable def gnBranchState {G : Type*} [Monoid G] [DecidableEq G]
    (b : G) (j h : ℕ) (z : G) : ℂ :=
  ∑ e ∈ (range (2 ^ j)).filter (fun e => b ^ e = z),
    Complex.exp (-2 * Real.pi * Complex.I * ((h * e : ℕ) : ℂ) / (2 ^ j : ℂ))

/-- A collision-free odd transcript contains a primitive dyadic root's full power basis. -/
theorem gn_odd_leaf_stabilizerRank_ge_cyclotomicDegree {G : Type*} [Group G] [DecidableEq G]
    (b : G) {j h s : ℕ} (hj : 2 ≤ j) (hb : 2 ^ j ≤ orderOf b) (hh : Odd h)
    (hs : HasStabilizerRankAtMost (gnBranchState b j h) s) : 2 ^ (j - 2) ≤ s := by
  let L := 2 ^ j
  have hL : 0 < L := pow_pos (by decide) _
  let θ : ℂ := 2 * Real.pi * Complex.I * ((h : ℂ) / (L : ℂ))
  let ζ := Complex.exp (-θ)
  have hp : IsPrimitiveRoot ζ L := by
    dsimp only [ζ]
    rw [Complex.exp_neg]
    exact (Complex.isPrimitiveRoot_exp_of_coprime h L hL.ne' (hh.coprime_two_right.pow_right j)).inv
  have hd : (minpoly ℚ ζ).natDegree = 2 ^ (j - 1) := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hp hL, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime_pow Nat.prime_two (by omega : 0 < j)]
    simp
  have hv (e : ℕ) (he : e < L) : gnBranchState b j h (b ^ e) = ζ ^ e := by
    have hf : (range L).filter (fun i => b ^ i = b ^ e) = {e} := by
      ext i
      simp only [mem_filter, mem_range, mem_singleton]
      exact ⟨fun ⟨hi, hpow⟩ => pow_injOn_Iio_orderOf (hi.trans_le hb) (he.trans_le hb) hpow,
        by rintro rfl; exact ⟨he, rfl⟩⟩
    unfold gnBranchState
    rw [hf, sum_singleton, ← Complex.exp_nat_mul]
    congr 1
    simp [θ, L, Nat.cast_mul]
    ring
  have hi := linearIndependent_pow (K := ℚ) ζ
  have hi' : LinearIndependent ℚ (fun e : Fin (minpoly ℚ ζ).natDegree =>
      gnBranchState b j h (b ^ (e : ℕ))) := by
    convert hi using 1
    ext e
    apply hv
    exact e.isLt.trans_le (hd ▸ Nat.pow_le_pow_right (by decide) (Nat.sub_le j 1))
  have hdim := stabilizerRank_ge_coordSpan_dim hs _ hi'
  rw [hd, show j - 1 = j - 2 + 1 by omega, pow_succ] at hdim
  omega

/-! ## Pauli coefficients of identity-padded modular doubling -/

/-- The permutation of basis indices induced by an XOR mask. -/
def xorShift {n : ℕ} (u : Fin (2 ^ n)) : Equiv.Perm (Fin (2 ^ n)) where
  toFun x := ⟨x.val ^^^ u.val, Nat.xor_lt_two_pow x.isLt u.isLt⟩
  invFun x := ⟨x.val ^^^ u.val, Nat.xor_lt_two_pow x.isLt u.isLt⟩
  left_inv _ := Fin.ext (Nat.xor_xor_cancel_right ..)
  right_inv _ := Fin.ext (Nat.xor_xor_cancel_right ..)

/-- Little-endian computational-basis bits. -/
private noncomputable def bits (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  Equiv.ofBijective (fun x i => x.val.testBit i.val) <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨by
      intro x y h
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · exact congrFun h ⟨i, hi⟩
      · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
        rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hpow),
          Nat.testBit_lt_two_pow (y.isLt.trans_le hpow)], by simp⟩

/-- One diagonal character of the one-qubit Pauli Z operator. -/
private def signBit (a b : Bool) : ℂ := if a && b then -1 else 1

/-- The binary Walsh character, the product of the single-qubit Z signs. -/
noncomputable def walshSign {n : ℕ} (v x : Fin (2 ^ n)) : ℂ :=
  ∏ i : Fin n, signBit (bits n v i) (bits n x i)

private theorem walsh_symm {n : ℕ} (x y : Fin (2 ^ n)) : walshSign x y = walshSign y x := by
  simp [walshSign, signBit, Bool.and_comm]

private theorem walsh_star {n : ℕ} (x y : Fin (2 ^ n)) :
    star (walshSign x y) = walshSign x y := by simp [walshSign, signBit, apply_ite star]

private theorem walsh_norm {n : ℕ} (x y : Fin (2 ^ n)) :
    ‖walshSign x y‖ = 1 := by simp [walshSign, signBit, norm_prod, apply_ite norm]

private theorem walsh_orthog {n : ℕ} (x y : Fin (2 ^ n)) :
    ∑ v, walshSign x v * walshSign y v = if x = y then (2 ^ n : ℂ) else 0 := by
  simp only [walshSign, ← prod_mul_distrib]
  rw [(bits n).sum_comp (fun v => ∏ i, signBit (bits n x i) (v i) * signBit (bits n y i) (v i)),
    ← Fintype.prod_sum (fun i z => signBit (bits n x i) z * signBit (bits n y i) z)]
  have hs (a b : Bool) : (∑ z : Bool, signBit a z * signBit b z) = if a = b then 2 else 0 := by
    cases a <;> cases b <;> norm_num [signBit, Fintype.sum_bool]
  simp_rw [hs]
  split_ifs with h
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, bits n x i ≠ bits n y i := by
      by_contra! he
      exact h ((bits n).injective (funext he))
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- The unnormalized Walsh transform. -/
private noncomputable def walsh {n : ℕ} (f : Fin (2 ^ n) → ℂ) (v : Fin (2 ^ n)) : ℂ :=
  ∑ x, walshSign v x * f x

private theorem walsh_twice {n : ℕ} (f : Fin (2 ^ n) → ℂ) (x : Fin (2 ^ n)) :
    walsh (walsh f) x = 2 ^ n * f x := by
  simp only [walsh, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  have H (y : Fin (2 ^ n)) : ∑ v, walshSign x v * walshSign v y =
      if x = y then (2 ^ n : ℂ) else 0 := by
    simp_rw [walsh_symm _ y]
    exact walsh_orthog x y
  simp [H, ite_mul]

private theorem walsh_energy {n : ℕ} (f : Fin (2 ^ n) → ℂ) :
    ∑ v, ‖walsh f v‖ ^ 2 = 2 ^ n * ∑ x, ‖f x‖ ^ 2 := by
  have pair (g : Fin (2 ^ n) → ℂ) :
      ∑ v, walsh f v * g v = ∑ x, f x * walsh g x := by
    simp only [walsh, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro v _
    rw [walsh_symm v x]
    ring
  have hs (v : Fin (2 ^ n)) : star (walsh f v) = walsh (fun x => star (f x)) v := by
    simp [walsh, star_sum, star_mul', walsh_star]
  have h := pair (fun v => star (walsh f v))
  have ht (x : Fin (2 ^ n)) : walsh (fun v => star (walsh f v)) x =
      2 ^ n * star (f x) := by
    simp_rw [hs, walsh_twice]
  rw [show (∑ x, f x * walsh (fun v => star (walsh f v)) x) =
      2 ^ n * ∑ x, f x * star (f x) by
        simp_rw [ht, mul_left_comm (f _) (2 ^ n), mul_sum]] at h
  have hn (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by
    rw [Complex.sq_norm]; exact Complex.mul_conj z
  simp_rw [hn, ← Complex.ofReal_sum] at h
  exact_mod_cast h

/-- The phase converting the signed XOR permutation into a Hermitian tensor Pauli.
The sign is evaluated on the row index, so each overlapping X/Z bit contributes `-i`. -/
noncomputable def pauliPhase {n : ℕ} (u v : Fin (2 ^ n)) : ℂ :=
  (-Complex.I) ^ (univ.filter fun i : Fin n => bits n u i && bits n v i).card

/-- The Hermitian Pauli word indexed by its flip and phase masks. -/
noncomputable def pauliMatrix (n : ℕ) (u v : Fin (2 ^ n)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun x y => if xorShift u x = y then pauliPhase u v * walshSign v x else 0

/-- Normalized Hilbert–Schmidt coefficient in the Hermitian Pauli basis. -/
noncomputable def pauliCoeff (n : ℕ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (u v : Fin (2 ^ n)) : ℂ :=
  star (pauliPhase u v) * (walsh (fun x => A x (xorShift u x)) v / 2 ^ n)

/-- The Walsh coefficient equals the normalized trace inner product with the Pauli word. -/
theorem pauliCoeff_eq_trace (n : ℕ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (u v : Fin (2 ^ n)) : pauliCoeff n A u v = ((pauliMatrix n u v)ᴴ * A).trace / 2 ^ n := by
  change _ = (∑ i, ∑ j, star (pauliMatrix n u v j i) * A j i) / _
  rw [sum_comm]
  simp only [pauliMatrix, Matrix.of_apply, apply_ite star, star_mul', walsh_star, star_zero,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, pauliCoeff, walsh]
  rw [← mul_div_assoc, mul_sum]
  simp only [mul_assoc]

/-- Sum of the absolute Pauli coefficients. -/
noncomputable def pauliL1 (n : ℕ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  ∑ u, ∑ v, ‖pauliCoeff n A u v‖

/-- Number of nonzero Pauli coefficients. -/
noncomputable def pauliSupp (n : ℕ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℕ := by
  classical
  exact (univ.filter fun p : Fin (2 ^ n) × Fin (2 ^ n) => pauliCoeff n A p.1 p.2 ≠ 0).card

private theorem coeff_norm {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (u v : Fin (2 ^ n)) :
    ‖pauliCoeff n A u v‖ = ‖walsh (fun x => A x (xorShift u x)) v‖ / 2 ^ n := by
  simp [pauliCoeff, pauliPhase]

/-- Parseval in the Hermitian Pauli basis, with normalized Hilbert–Schmidt norm. -/
theorem pauli_parseval (n : ℕ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ∑ u, ∑ v, ‖pauliCoeff n A u v‖ ^ 2 =
      ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x, ∑ y, ‖A x y‖ ^ 2 := by
  simp only [coeff_norm, div_pow, ← sum_div, walsh_energy, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_sum, sum_comm (f := fun u x => ‖A x (xorShift u x)‖ ^ 2)]
  have h (x : Fin (2 ^ n)) : ∑ u, ‖A x (xorShift u x)‖ ^ 2 = ∑ y, ‖A x y‖ ^ 2 := by
    have he (u : Fin (2 ^ n)) : xorShift u x = xorShift x u := Fin.ext (Nat.xor_comm ..)
    simp_rw [he]
    exact Equiv.sum_comp (xorShift x) (fun y => ‖A x y‖ ^ 2)
  simp_rw [h]
  field_simp

private theorem entry_le_band {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (x u : Fin (2 ^ n)) : ‖A x (xorShift u x)‖ ≤ ∑ v, ‖pauliCoeff n A u v‖ := by
  let f := fun y => A y (xorShift u y)
  simp_rw [coeff_norm, ← sum_div]
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ = ‖walsh (walsh f) x‖ := by simp [walsh_twice, f, mul_comm]
    _ ≤ ∑ v, ‖walshSign x v * walsh f v‖ := norm_sum_le _ _
    _ = _ := by simp [walsh_norm, f]

/-- One entry of magnitude at least one per distinct XOR displacement forces Pauli mass. -/
theorem pauliL1_ge_distinct_xor_displacements {n : ℕ}
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (S : Finset (Fin (2 ^ n)))
    (x : Fin (2 ^ n) → Fin (2 ^ n)) (h : ∀ d ∈ S, 1 ≤ ‖A (x d) (xorShift d (x d))‖) :
    (S.card : ℝ) ≤ pauliL1 n A := by
  calc
    _ = ∑ _ ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ S, ∑ v, ‖pauliCoeff n A d v‖ :=
      sum_le_sum fun d hd => (h d hd).trans (entry_le_band A _ _)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => norm_nonneg _

/-- Squared Frobenius norm, before dividing by the register dimension. -/
noncomputable def entryEnergy [Fintype α] [Fintype β] (A : Matrix α β ℂ) : ℝ :=
  ∑ x, ∑ y, ‖A x y‖ ^ 2

private theorem entryEnergy_unitary {n : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : A * Aᴴ = 1) : entryEnergy A = 2 ^ n := by
  have row (x : Fin (2 ^ n)) : ∑ y, ‖A x y‖ ^ 2 = 1 := by
    have h := congrArg (fun M : Matrix _ _ ℂ => M x x) hA
    have hn (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by
      rw [Complex.sq_norm]; exact Complex.mul_conj z
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hn, ← Complex.ofReal_sum,
      Matrix.one_apply_eq] at h
    exact_mod_cast h
  simp [entryEnergy, row]

private theorem mass_le_support {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    pauliL1 n A ≤ Real.sqrt (pauliSupp n A) * Real.sqrt ((2 ^ n : ℝ)⁻¹ * entryEnergy A) := by
  classical
  let f (p : Fin (2 ^ n) × Fin (2 ^ n)) := ‖pauliCoeff n A p.1 p.2‖
  let S := univ.filter fun p => f p ≠ 0
  have hc : S.card = pauliSupp n A := by simp [S, f, pauliSupp]
  have hl : ∑ p ∈ S, f p = pauliL1 n A := by
    rw [sum_filter_ne_zero, Fintype.sum_prod_type]; rfl
  have hq : ∑ p ∈ S, f p ^ 2 = (2 ^ n : ℝ)⁻¹ * entryEnergy A := by
    change ∑ p ∈ univ.filter (fun p => f p ≠ 0), f p ^ 2 = _
    rw [sum_filter_of_ne (fun p _ hp => by exact fun h => hp (by simp [h])),
      Fintype.sum_prod_type]
    simpa [entryEnergy, f] using pauli_parseval n A
  simpa only [hl, hc, hq, Real.sqrt_mul (Nat.cast_nonneg _)] using
    schmidt_fidelity_le_sqrt_rank_purity f S

/-- For a unitary, distinct witnessed displacements force quadratically many Paulis. -/
theorem pauliSupp_ge_distinct_xor_displacements {n : ℕ}
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hA : A * Aᴴ = 1)
    (S : Finset (Fin (2 ^ n))) (x : Fin (2 ^ n) → Fin (2 ^ n))
    (h : ∀ d ∈ S, 1 ≤ ‖A (x d) (xorShift d (x d))‖) :
    (S.card : ℝ) ^ 2 ≤ pauliSupp n A := by
  have hb := (pauliL1_ge_distinct_xor_displacements A S x h).trans (mass_le_support A)
  simp [entryEnergy_unitary hA] at hb
  exact (Real.le_sqrt (by positivity) (by positivity)).mp hb

private theorem energy_triangle [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    Real.sqrt (entryEnergy B) ≤ Real.sqrt (entryEnergy A) + Real.sqrt (entryEnergy (B - A)) := by
  let v (M : Matrix α β ℂ) : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 (fun p => M p.1 p.2)
  have hn (M : Matrix α β ℂ) : ‖v M‖ = Real.sqrt (entryEnergy M) := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]; rfl
  have h := norm_add_le (v A) (v (B - A))
  have he : v A + v (B - A) = v B := by ext p; change A _ _ + (B _ _ - A _ _) = _; ring
  simpa only [he, hn] using h

/-- Robust support bound for a Hilbert–Schmidt approximation of a unitary.
The witnesses may have arbitrary rows, including repeated rows. -/
theorem pauliSupp_approx_ge {n : ℕ} (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hA : A * Aᴴ = 1) (S : Finset (Fin (2 ^ n))) (x : Fin (2 ^ n) → Fin (2 ^ n))
    (hw : ∀ d ∈ S, 1 ≤ ‖A (x d) (xorShift d (x d))‖)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : (2 ^ n : ℝ)⁻¹ * entryEnergy (B - A) ≤ ε ^ 2) :
    S.card - ε * Real.sqrt (S.card * (2 ^ n : ℝ)) ≤ (1 + ε) * Real.sqrt (pauliSupp n B) := by
  let D := (2 ^ n : ℝ)
  have hD : 0 < D := pow_pos (by norm_num) _
  have he : entryEnergy (B - A) ≤ ε ^ 2 * D := by
    apply (div_le_iff₀ hD).mp
    simpa only [div_eq_inv_mul] using herr
  let w (d : Fin (2 ^ n)) := (x d, xorShift d (x d))
  have wi : Function.Injective w := by
    intro a b hab
    have hr := congrArg (fun p : Fin (2 ^ n) × Fin (2 ^ n) => p.1.val) hab
    have hc := congrArg (fun p : Fin (2 ^ n) × Fin (2 ^ n) => p.2.val) hab
    change (x a).val = (x b).val at hr
    change (x a).val ^^^ a.val = (x b).val ^^^ b.val at hc
    rw [hr] at hc
    exact Fin.ext (by simpa [← Nat.xor_assoc] using congrArg (fun z => (x b).val ^^^ z) hc)
  let e (d : Fin (2 ^ n)) := ‖(B - A) (x d) (xorShift d (x d))‖
  have hsub : ∑ d ∈ S, e d ^ 2 ≤ entryEnergy (B - A) := by
    rw [entryEnergy, ← Fintype.sum_prod_type (fun p => ‖(B - A) p.1 p.2‖ ^ 2)]
    exact sum_le_sum_of_injOn w wi.injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
  have hsum : ∑ d ∈ S, e d ≤ ε * Real.sqrt (S.card * D) := by
    calc
      _ ≤ _ := schmidt_fidelity_le_sqrt_rank_purity e S
      _ ≤ Real.sqrt ((S.card * D) * ε ^ 2) := by
        apply Real.sqrt_le_sqrt
        calc
          _ ≤ (S.card : ℝ) * (ε ^ 2 * D) := mul_le_mul_of_nonneg_left (hsub.trans he) (by positivity)
          _ = _ := by ring
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε, mul_comm]
  have hband : (S.card : ℝ) ≤ pauliL1 n B + ∑ d ∈ S, e d := by
    calc
      _ = ∑ _ ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ d ∈ S, ((∑ v, ‖pauliCoeff n B d v‖) + e d) := by
        apply sum_le_sum
        intro d hd
        exact (hw d hd).trans ((norm_le_insert (B _ _) _).trans
          (add_le_add (entry_le_band B _ _) (le_refl (e d))))
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add_left (sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => norm_nonneg _) _
  have hnorm : Real.sqrt (D⁻¹ * entryEnergy B) ≤ 1 + ε := by
    have htri := energy_triangle A B
    rw [entryEnergy_unitary hA] at htri
    have hs := Real.sqrt_le_sqrt he
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε] at hs
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, ← div_eq_inv_mul]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hD)).2
    change Real.sqrt (entryEnergy B) ≤ Real.sqrt D + _ at htri
    linarith
  have hm := (mass_le_support B).trans
    (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
  change (S.card : ℝ) - ε * Real.sqrt (S.card * D) ≤ _
  linarith

/-- XOR with the one-bit left shift is injective, by recovering the bits from low to high. -/
theorem nat_xor_double_inj : Function.Injective fun x : ℕ => x ^^^ (2 * x) := by
  intro x y h
  apply Nat.eq_of_testBit_eq
  intro i
  have he (j : ℕ) := congrArg (fun z : ℕ => z.testBit j) h
  change ∀ j, (x ^^^ (2 ^ 1 * x)).testBit j = (y ^^^ (2 ^ 1 * y)).testBit j at he
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_mul] at he
  induction i with
  | zero => simpa using he 0
  | succ i ih =>
    have he' := he (i + 1)
    simpa [ih] using he'

/-- Identity-padded modular doubling on an n-bit register. -/
def paddedDouble (N n : ℕ) (hN : N ≤ 2 ^ n) (x : Fin (2 ^ n)) : Fin (2 ^ n) :=
  if hx : x.val < N then ⟨(2 * x.val) % N, (Nat.mod_lt _ (by omega)).trans_le hN⟩ else x

private theorem paddedDouble_inj {N n : ℕ} (hN : N ≤ 2 ^ n) (ho : Odd N) :
    Function.Injective (paddedDouble N n hN) := by
  intro x y h
  have hv := congrArg Fin.val h
  by_cases hx : x.val < N <;> by_cases hy : y.val < N
  · simp only [paddedDouble, hx, hy, dite_true] at hv
    have hm := Nat.ModEq.cancel_left_of_coprime ho.coprime_two_right
      (show 2 * x.val ≡ 2 * y.val [MOD N] from hv)
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hm)
  · simp only [paddedDouble, hx, hy, dite_true, dite_false] at hv
    have := Nat.mod_lt (2 * x.val) (by omega : 0 < N)
    omega
  · simp only [paddedDouble, hx, hy, dite_true, dite_false] at hv
    have := Nat.mod_lt (2 * y.val) (by omega : 0 < N)
    omega
  · exact Fin.ext (by simpa [paddedDouble, hx, hy] using hv)

/-- The reversible extension of the modular doubler to the whole register. -/
noncomputable def paddedDoublePerm {N n : ℕ} (hN : N ≤ 2 ^ n) (ho : Odd N) :
    Equiv.Perm (Fin (2 ^ n)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨paddedDouble_inj hN ho, rfl⟩)

/-- The most significant bit as a single-bit XOR mask. -/
def topMask (n : ℕ) (hn : 0 < n) : Fin (2 ^ n) :=
  ⟨2 ^ (n - 1), Nat.pow_lt_pow_right (by decide) (by omega)⟩

/-- The pulled-back top-bit flip. Its row permutation first doubles, flips, and undoubles. -/
noncomputable def paddedDoubleTopX {N n : ℕ} (hN : N ≤ 2 ^ n) (ho : Odd N) (hn : 0 < n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  let p := paddedDoublePerm hN ho
  fiberMatrix ((p.trans (xorShift (topMask n hn))).trans p.symm)

private theorem fiber_comp [Fintype β] [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ) :
    fiberMatrix f * fiberMatrix g = fiberMatrix (g ∘ f) := by
  ext i j
  simp only [Matrix.mul_apply, fiberMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, Function.comp_apply]

private theorem fiber_adjoint [DecidableEq α] (p : Equiv.Perm α) :
    (fiberMatrix p)ᴴ = fiberMatrix p.symm := by
  ext x y
  simp [fiberMatrix, Matrix.conjTranspose_apply, apply_ite star, ← p.eq_symm_apply,
    eq_comm]

private theorem fiber_unitary [Fintype α] [DecidableEq α] (p : Equiv.Perm α) :
    fiberMatrix p * (fiberMatrix p)ᴴ = 1 := by
  rw [fiber_adjoint, fiber_comp]
  ext x y
  simp [fiberMatrix, Matrix.one_apply]

/-- In the column-state convention the gate matrix is the adjoint of its row graph. -/
theorem paddedDoubleTopX_eq_conjugation {N n : ℕ} (hN : N ≤ 2 ^ n) (ho : Odd N) (hn : 0 < n) :
    let U := (fiberMatrix (paddedDoublePerm hN ho))ᴴ
    paddedDoubleTopX hN ho hn = Uᴴ * fiberMatrix (xorShift (topMask n hn)) * U := by
  simp only [fiber_adjoint, fiber_comp]
  rfl

private theorem xor_high {j x : ℕ} (hx : x < 2 ^ j) : x ^^^ 2 ^ j = 2 ^ j + x := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := Nat.testBit_two_pow_mul_add 1 hx i
  simp only [Nat.mul_one] at h
  rw [Nat.testBit_xor, Nat.testBit_two_pow, h]
  rcases lt_trichotomy i j with hi | rfl | hi
  · simp [hi, hi.ne']
  · simp [Nat.testBit_lt_two_pow hx]
  · have hxi := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hi.le))
    have hbit : (1 : ℕ).testBit (i - j) = false := Nat.testBit_lt_two_pow
      (Nat.one_lt_two_pow (by omega))
    simp [hi.not_gt, hi.ne, hxi, hbit]

private theorem double_witnesses {N n : ℕ} (hn : 2 ≤ n) (ho : Odd N)
    (hlo : 2 ^ (n - 1) < N) (hhi : N < 2 ^ n) :
    ∃ (S : Finset (Fin (2 ^ n))) (row : Fin (2 ^ n) → Fin (2 ^ n)),
      S.card = (2 ^ n - N) / 2 ∧
      ∀ d ∈ S, 1 ≤ ‖paddedDoubleTopX hhi.le ho (by omega) (row d) (xorShift d (row d))‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let M := 2 ^ (2 + m - 1)
  let D := 2 ^ (2 + m)
  let K := (D - N) / 2
  have hm : M = 2 ^ m * 2 := by
    dsimp [M]; rw [show 2 + m - 1 = m + 1 by omega, pow_succ]
  have hd : D = 2 * M := by dsimp [D]; rw [pow_add, hm]; ring
  change M < N at hlo
  change N < D at hhi
  let r (i : Fin K) := (N - M + 1) / 2 + i.val
  have hr (i : Fin K) : 2 * r i < M ∧ N ≤ M + 2 * r i := by
    have hi := i.isLt
    dsimp [K] at hi
    dsimp [r]
    omega
  let x (i : Fin K) : Fin D := ⟨r i, by have := hr i; omega⟩
  let y (i : Fin K) : Fin D := ⟨M + 2 * r i, by have := hr i; omega⟩
  let d (i : Fin K) : Fin D := xorShift (x i) (y i)
  have hy (i : Fin K) : (y i).val = (2 * r i) ^^^ M := (xor_high (hr i).1).symm
  have di : Function.Injective d := by
    intro i l h
    have ht := congrArg Fin.val h
    change (y i).val ^^^ r i = (y l).val ^^^ r l at ht
    rw [hy, hy] at ht
    have he (a : ℕ) : (2 * a ^^^ M) ^^^ a = M ^^^ (a ^^^ (2 * a)) := by ac_rfl
    rw [he, he] at ht
    have heq : r i = r l := nat_xor_double_inj (by
      simpa [← Nat.xor_assoc] using congrArg (fun z => M ^^^ z) ht)
    exact Fin.ext (Nat.add_left_cancel heq)
  classical
  let row (z : Fin D) : Fin D := if hz : ∃ i, d i = z then x hz.choose else 0
  refine ⟨univ.image d, row, by rw [card_image_of_injective _ di]; simp [K, D], ?_⟩
  intro z hz
  obtain ⟨i, _, rfl⟩ := mem_image.mp hz
  have hxrow : row (d i) = x i := by
    have hex : ∃ l, d l = d i := ⟨i, rfl⟩
    simp [row, hex, di hex.choose_spec]
  have hxy : xorShift (d i) (x i) = y i := by
    apply Fin.ext
    change (x i).val ^^^ ((y i).val ^^^ (x i).val) = _
    rw [Nat.xor_comm (y i).val, ← Nat.xor_assoc]; simp
  have hx : (x i).val < N := by change r i < N; have := hr i; omega
  have htwo : 2 * r i < N := (hr i).1.trans hlo
  have hpy : ¬ (y i).val < N := (hr i).2.not_gt
  let p := paddedDoublePerm hhi.le ho
  have hp : xorShift (topMask _ (by omega)) (p (x i)) = p (y i) := by
    apply Fin.ext
    change (paddedDouble N (2 + m) hhi.le (x i)).val ^^^ M = (paddedDouble N (2 + m) hhi.le (y i)).val
    simp only [paddedDouble, hx, hpy, dite_true, dite_false]
    change ((2 * r i) % N) ^^^ M = _
    rw [Nat.mod_eq_of_lt htwo, hy]
  have hperm : ((p.trans (xorShift (topMask _ (by omega)))).trans p.symm) (x i) = y i :=
    p.symm_apply_eq.mpr hp
  rw [hxrow, hxy]
  change 1 ≤ ‖(if _ then (1 : ℂ) else 0)‖
  rw [ite_eq_left hperm]; simp

/-- A single Heisenberg top-bit flip has at least half the padding gap in Pauli mass. -/
theorem paddedDouble_topX_pauliL1_ge {N n : ℕ} (hn : 2 ≤ n) (ho : Odd N)
    (hlo : 2 ^ (n - 1) < N) (hhi : N < 2 ^ n) :
    (((2 ^ n - N) / 2 : ℕ) : ℝ) ≤ pauliL1 n (paddedDoubleTopX hhi.le ho (by omega)) := by
  obtain ⟨S, x, hc, hw⟩ := double_witnesses hn ho hlo hhi
  simpa only [hc] using pauliL1_ge_distinct_xor_displacements _ S x hw

/-- The same conjugated observable has at least the square of the witness count in its support. -/
theorem paddedDouble_topX_pauliSupp_ge {N n : ℕ} (hn : 2 ≤ n) (ho : Odd N)
    (hlo : 2 ^ (n - 1) < N) (hhi : N < 2 ^ n) :
    (((2 ^ n - N) / 2 : ℕ) : ℝ) ^ 2 ≤ pauliSupp n (paddedDoubleTopX hhi.le ho (by omega)) := by
  obtain ⟨S, x, hc, hw⟩ := double_witnesses hn ho hlo hhi
  have hu : paddedDoubleTopX hhi.le ho (by omega) * (paddedDoubleTopX hhi.le ho (by omega))ᴴ = 1 :=
    fiber_unitary _
  simpa only [hc] using pauliSupp_ge_distinct_xor_displacements _ hu S x hw

/-! ## Feynman–Kitaev splicing on the unary clock -/

/-- Legal domain-wall clock string for time `t`, with the low `t` bits set. -/
def unaryClock (T : ℕ) (t : Fin (T + 1)) : Fin T → Bool := fun i => decide (i.val < t.val)

/-- Number of differing clock bits. -/
def hammingDist {T : ℕ} (u v : Fin T → Bool) : ℕ :=
  (univ.filter fun i => u i ≠ v i).card

/-- Legal unary strings differ in exactly the interval between their times. -/
theorem unaryClock_hamming_eq_abs_sub {T : ℕ} (t u : Fin (T + 1)) :
    hammingDist (unaryClock T t) (unaryClock T u) = Int.natAbs ((t.val : ℤ) - u.val) := by
  wlog h : t.val ≤ u.val generalizing t u
  · rw [← Int.natAbs_neg, neg_sub, ← this u t (by omega)]
    simp [hammingDist, ne_comm]
  have hc : hammingDist (unaryClock T t) (unaryClock T u) = (Ico t.val u.val).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, unaryClock, ne_eq, decide_eq_decide] at hi
      simp only [mem_Ico]
      omega
    · intro _ _ _ _ he
      exact Fin.ext he
    · intro i hi
      obtain ⟨h1, h2⟩ := mem_Ico.mp hi
      refine ⟨⟨i, by omega⟩, ?_, rfl⟩
      simp [unaryClock, h1.not_gt, h2]
  rw [hc, Nat.card_Ico]
  omega

/-- All legal source times reaching a common string with at most `k` flips have diameter `2k`. -/
theorem unaryClock_source_diameter_le {T k : ℕ} (w : Fin T → Bool) (t u : Fin (T + 1))
    (ht : hammingDist w (unaryClock T t) ≤ k) (hu : hammingDist w (unaryClock T u) ≤ k) :
    Int.natAbs ((t.val : ℤ) - u.val) ≤ 2 * k := by
  rw [← unaryClock_hamming_eq_abs_sub]
  apply le_trans (card_le_card (show
    univ.filter (fun i => unaryClock T t i ≠ unaryClock T u i) ⊆
    (univ.filter fun i => w i ≠ unaryClock T t i) ∪ (univ.filter fun i => w i ≠ unaryClock T u i)
    from by intro i hi; simp_all; grind))
  exact (card_union_le ..).trans (by change hammingDist w _ + hammingDist w _ ≤ _; omega)

/-- Data block of a clock/data matrix, including rectangular maps from legal times
to all computational clock strings. -/
def clockBlock {τ σ D : Type*} (A : Matrix (τ × D) (σ × D) ℂ) (t : τ) (u : σ) : Matrix D D ℂ :=
  A.submatrix (Prod.mk t) (Prod.mk u)

private theorem block_mul {τ σ ν D : Type*} [Fintype σ] [Fintype D]
    (A : Matrix (τ × D) (σ × D) ℂ) (B : Matrix (σ × D) (ν × D) ℂ) (t : τ) (v : ν) :
    clockBlock (A * B) t v = ∑ u, clockBlock A t u * clockBlock B u v := by
  ext i j
  change (∑ p, A (t, i) p * B p (v, j)) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.mul_apply, clockBlock, Matrix.submatrix_apply]

private theorem block_star {τ σ D : Type*} (A : Matrix (τ × D) (σ × D) ℂ) (t : τ) (u : σ) :
    clockBlock Aᴴ u t = (clockBlock A t u)ᴴ := rfl

private theorem block_trace {τ D : Type*} [Fintype τ] [Fintype D]
    (A : Matrix (τ × D) (τ × D) ℂ) : A.trace = ∑ t, (clockBlock A t t).trace :=
  Fintype.sum_prod_type _

/-- Compression to legal time columns identifies a full unary-clock operator supported on
legal strings with a matrix indexed by times. The splice keeps the honest crossing blocks. -/
noncomputable def unaryClockSplice {T : ℕ} {D : Type*} (c : Fin (T + 1))
    (P M : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ) :
    Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ :=
  Matrix.of fun a b => if c < a.1 ∧ c < b.1 then M a b else P a b

private theorem splice_block {T : ℕ} {D : Type*} (c t u : Fin (T + 1))
    (P M : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ) :
    clockBlock (unaryClockSplice c P M) t u =
      if c < t ∧ c < u then clockBlock M t u else clockBlock P t u := by
  split_ifs with h <;> ext i j <;> simp [clockBlock, unaryClockSplice, h]

/-- Both histories have the same weight at each time, so the splice has trace one. -/
private theorem splice_normalized {T : ℕ} {D : Type*} [Fintype D] (c : Fin (T + 1))
    (P M : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ)
    (hP : P.IsHermitian) (hM : M.IsHermitian) (h1 : P.trace = 1)
    (hw : ∀ t, (clockBlock M t t).trace = (clockBlock P t t).trace) :
    (unaryClockSplice c P M).trace = 1 ∧ (unaryClockSplice c P M).IsHermitian := by
  constructor
  · rw [← h1, block_trace, block_trace P]
    apply sum_congr rfl
    intro t _
    rw [splice_block]
    split <;> simp [hw]
  · apply Matrix.IsHermitian.ext
    intro a b
    by_cases h : c < a.1 ∧ c < b.1
    · simpa [unaryClockSplice, h, h.1, h.2] using hM.apply a b
    · have h' := mt And.symm h
      simpa [unaryClockSplice, h, h'] using hP.apply a b

/-- A single clock matrix unit tensored with an arbitrary data observable. -/
noncomputable def clockObservable {τ D : Type*} [DecidableEq τ] (t u : τ) (O : Matrix D D ℂ) :
    Matrix (τ × D) (τ × D) ℂ :=
  Matrix.of fun a b => if a.1 = t ∧ b.1 = u then O a.2 b.2 else 0

private theorem trace_observable {τ D : Type*} [Fintype τ] [Fintype D] [DecidableEq τ]
    (A : Matrix (τ × D) (τ × D) ℂ) (t u : τ) (O : Matrix D D ℂ) :
    (A * clockObservable t u O).trace = (clockBlock A u t * O).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    clockObservable, Matrix.of_apply, mul_ite, mul_zero, clockBlock, Matrix.submatrix_apply]
  simp [ite_and]

/-- Every final-time data observable has exactly the fake history's expectation. -/
theorem unaryClock_splice_final_output_eq_fake {T : ℕ} {D : Type*} [Fintype D]
    (c : Fin (T + 1)) (hc : c < Fin.last T)
    (P M : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ) (O : Matrix D D ℂ) :
    (unaryClockSplice c P M * clockObservable (Fin.last T) (Fin.last T) O).trace =
      (M * clockObservable (Fin.last T) (Fin.last T) O).trace := by
  simp only [trace_observable, splice_block, hc, and_self, ite_true]

/-- The propagation equation on every clock column for a single common gate list.
It applies to pure histories and their mixtures. -/
def PropagatingHistory {T : ℕ} {D : Type*} [Fintype D] (U : Fin T → Matrix D D ℂ)
    (R : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ) : Prop :=
  ∀ (i : Fin T) (u : Fin (T + 1)), clockBlock R i.succ u = U i * clockBlock R i.castSucc u

private theorem block_swap {T : ℕ} {D : Type*}
    {R : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ} (h : R.IsHermitian)
    (t u : Fin (T + 1)) : (clockBlock R t u)ᴴ = clockBlock R u t := by
  rw [← block_star, h.eq]

private theorem plateau_block {T k : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    {U : Fin T → Matrix D D ℂ} {R : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ}
    (c : Fin (T + 1)) (hR : R.IsHermitian) (hprop : PropagatingHistory U R)
    (idle : ∀ i : Fin T, c.val ≤ i.val → i.val < c.val + 2 * k → U i = 1)
    (t u : Fin (T + 1)) (ht : c ≤ t) (htu : t.val ≤ c.val + 2 * k)
    (hu : c ≤ u) (huu : u.val ≤ c.val + 2 * k) : clockBlock R t u = clockBlock R c c := by
  have row (v a : Fin (T + 1)) : c ≤ v → v.val ≤ c.val + 2 * k →
      clockBlock R v a = clockBlock R c a := by
    induction v using Fin.induction with
    | zero =>
      intro h _
      rw [show c = 0 from le_antisymm h (Fin.zero_le _)]
    | succ i ih =>
      intro h hi
      by_cases he : c = i.succ
      · rw [he]
      · have hc : c.val ≤ i.val := by
          have hl : c.val ≤ i.val + 1 := h
          have hn : c.val ≠ i.val + 1 := fun hh => he (Fin.ext hh)
          omega
        change i.val + 1 ≤ _ at hi
        rw [hprop, idle i hc (by omega), Matrix.one_mul, ih hc (by change i.val ≤ _; omega)]
  rw [row t u ht htu, ← block_swap hR u c, row u c hu huu, block_swap hR]

/-- A tensor of single-qubit operators in computational-basis coordinates. -/
noncomputable def qubitTensor {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

private theorem tensor_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    qubitTensor A * qubitTensor B = qubitTensor (fun i => A i * B i) := by
  ext x y
  simp only [qubitTensor, Matrix.mul_apply, Matrix.of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun i b => A i (x i) b * B i b (y i)).symm

private theorem tensor_star {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (qubitTensor A)ᴴ = qubitTensor (fun i => (A i)ᴴ) := by
  ext x y
  simp [qubitTensor, Matrix.conjTranspose_apply, star_prod]

/-- Marginal equality on at most `q` qubits, tested on all simple tensors supported
there. These tests include the computational matrix units on every such subsystem. -/
def EqualLocalMarginals {n : ℕ} (q : ℕ) (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∀ (S : Finset (Fin n)) (O : Fin n → Matrix Bool Bool ℂ), S.card ≤ q →
    (∀ i ∉ S, O i = 1) → (A * qubitTensor O).trace = (B * qubitTensor O).trace

/-- A tensor word on clock and data with explicit supports of total size at most `k`.
Arbitrary single-qubit factors include the four single-qubit Paulis. -/
structure LocalTensorWord (T n k : ℕ) where
  /-- Clock factors. -/
  clock : Fin T → Matrix Bool Bool ℂ
  /-- Data factors. -/
  data : Fin n → Matrix Bool Bool ℂ
  /-- Clock support. -/
  clockSites : Finset (Fin T)
  /-- Data support. -/
  dataSites : Finset (Fin n)
  /-- The total support fits the moment level. -/
  weight : clockSites.card + dataSites.card ≤ k
  /-- Off-support clock factors are identities. -/
  clock_off : ∀ i ∉ clockSites, clock i = 1
  /-- Off-support data factors are identities. -/
  data_off : ∀ i ∉ dataSites, data i = 1

/-- The action of a linear combination of local tensor words on legal source columns.
Rows range over every clock string, including strings outside the legal subspace. -/
noncomputable def localWordSum {T n k : ℕ} {L : Type*} [Fintype L]
    (a : L → ℂ) (W : L → LocalTensorWord T n k) :
    Matrix ((Fin T → Bool) × (Fin n → Bool)) (Fin (T + 1) × (Fin n → Bool)) ℂ :=
  Matrix.of fun p q => ∑ l, (a l * qubitTensor (W l).clock p.1 (unaryClock T q.1)) *
    qubitTensor (W l).data p.2 q.2

private theorem word_block {T n k : ℕ} {L : Type*} [Fintype L]
    (a : L → ℂ) (W : L → LocalTensorWord T n k) (w : Fin T → Bool) (t : Fin (T + 1)) :
    clockBlock (localWordSum a W) w t =
      ∑ l, (a l * qubitTensor (W l).clock w (unaryClock T t)) • qubitTensor (W l).data := by
  ext x y
  simp [clockBlock, localWordSum, Matrix.sum_apply]

private theorem word_reach {T n k : ℕ} (W : LocalTensorWord T n k)
    (w v : Fin T → Bool) (h : qubitTensor W.clock w v ≠ 0) : hammingDist w v ≤ k := by
  have hs : univ.filter (fun i => w i ≠ v i) ⊆ W.clockSites := by
    intro i hi
    by_contra hn
    apply h
    apply prod_eq_zero (mem_univ i)
    rw [W.clock_off i hn, Matrix.one_apply_ne (mem_filter.mp hi).2]
  exact (card_le_card hs).trans (by have := W.weight; omega)

private theorem word_block_zero {T n k : ℕ} {L : Type*} [Fintype L]
    (a : L → ℂ) (W : L → LocalTensorWord T n k) (w : Fin T → Bool) (t : Fin (T + 1))
    (h : ¬hammingDist w (unaryClock T t) ≤ k) : clockBlock (localWordSum a W) w t = 0 := by
  rw [word_block]
  apply sum_eq_zero
  intro l _
  have hz : qubitTensor (W l).clock w (unaryClock T t) = 0 :=
    by_contradiction fun hn => h (word_reach _ _ _ hn)
  simp [hz]

private theorem marginal_pair {T n k : ℕ} (V W : LocalTensorWord T n k)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (h : EqualLocalMarginals (2 * k) A B) :
    (qubitTensor V.data * A * (qubitTensor W.data)ᴴ).trace =
      (qubitTensor V.data * B * (qubitTensor W.data)ᴴ).trace := by
  have hprod (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
      (qubitTensor V.data * C * (qubitTensor W.data)ᴴ).trace =
      (C * qubitTensor (fun i => (W.data i)ᴴ * V.data i)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, tensor_star, tensor_mul]
  rw [hprod, hprod]
  apply h (W.dataSites ∪ V.dataSites)
  · exact (card_union_le ..).trans (by have := W.weight; have := V.weight; omega)
  · intro i hi
    simp only [mem_union, not_or] at hi
    simp [W.data_off i hi.1, V.data_off i hi.2]

private theorem marginal_sum {T n k : ℕ} {L : Type*} [Fintype L]
    (a : L → ℂ) (W : L → LocalTensorWord T n k) (w : Fin T → Bool) (t u : Fin (T + 1))
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (h : EqualLocalMarginals (2 * k) A B) :
    let F := localWordSum a W
    (clockBlock F w t * A * (clockBlock F w u)ᴴ).trace =
      (clockBlock F w t * B * (clockBlock F w u)ᴴ).trace := by
  dsimp only
  simp only [word_block, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
  simp_rw [marginal_pair _ _ h]

private theorem reached_trace {τ σ D : Type*} [Fintype τ] [Fintype D]
    (F : Matrix (σ × D) (τ × D) ℂ) (A : Matrix (τ × D) (τ × D) ℂ) (w : σ) :
    (clockBlock (F * A * Fᴴ) w w).trace = ∑ u, ∑ t,
      (clockBlock F w t * clockBlock A t u * (clockBlock F w u)ᴴ).trace := by
  simp only [block_mul, block_star, Matrix.sum_mul, Matrix.trace_sum]

open scoped ComplexOrder in
/-- The splice is positive on every level-k local square. For each reached clock string
the entire contribution equals a diagonal block trace from one positive history.
The proof only uses the first `2 * k` idle steps after the cut. In a window straddling
the cut, only late-late blocks need comparison with the honest history. -/
theorem unaryClock_splice_positive_on_localSquares {T n k : ℕ} {L : Type*} [Fintype L]
    (c : Fin (T + 1)) (U : Fin T → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (P M : Matrix (Fin (T + 1) × (Fin n → Bool)) (Fin (T + 1) × (Fin n → Bool)) ℂ)
    (hP : P.PosSemidef) (hM : M.PosSemidef) (pP : PropagatingHistory U P)
    (pM : PropagatingHistory U M)
    (idle : ∀ i : Fin T, c.val ≤ i.val → i.val < c.val + 2 * k → U i = 1)
    (hmarg : EqualLocalMarginals (2 * k) (clockBlock M c c) (clockBlock P c c))
    (a : L → ℂ) (W : L → LocalTensorWord T n k) :
    let F := localWordSum a W
    0 ≤ ((unaryClockSplice c P M * Fᴴ * F).trace).re := by
  let F := localWordSum a W
  let B := unaryClockSplice c P M
  change 0 ≤ (B * Fᴴ * F).trace.re
  rw [Matrix.trace_mul_cycle, block_trace, Complex.re_sum]
  apply sum_nonneg
  intro w _
  let near (t : Fin (T + 1)) := hammingDist w (unaryClock T t) ≤ k
  have pos (R : Matrix (Fin (T + 1) × (Fin n → Bool)) (Fin (T + 1) × (Fin n → Bool)) ℂ)
      (hp : R.PosSemidef) : 0 ≤ (clockBlock (F * R * Fᴴ) w w).trace.re := by
    apply (Complex.nonneg_iff.mp _).1
    exact ((hp.mul_mul_conjTranspose_same F).submatrix (Prod.mk w)).trace_nonneg
  have compare (R : Matrix (Fin (T + 1) × (Fin n → Bool)) (Fin (T + 1) × (Fin n → Bool)) ℂ)
      (hp : R.PosSemidef)
      (he : ∀ t u, near t → near u →
        (clockBlock F w t * clockBlock B t u * (clockBlock F w u)ᴴ).trace =
        (clockBlock F w t * clockBlock R t u * (clockBlock F w u)ᴴ).trace) :
      0 ≤ (clockBlock (F * B * Fᴴ) w w).trace.re := by
    have eq : (clockBlock (F * B * Fᴴ) w w).trace = (clockBlock (F * R * Fᴴ) w w).trace := by
      rw [reached_trace, reached_trace]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro t _
      by_cases ht : near t
      · by_cases hu : near u
        · exact he t u ht hu
        · simp only [show clockBlock F w u = 0 from word_block_zero a W w u hu,
            Matrix.conjTranspose_zero, Matrix.mul_zero]
      · simp only [show clockBlock F w t = 0 from word_block_zero a W w t ht, Matrix.zero_mul]
    rw [eq]
    exact pos R hp
  by_cases late : ∀ t, near t → c < t
  · apply compare M hM
    intro t u ht hu
    simp [B, splice_block, late t ht, late u hu]
  · push Not at late
    obtain ⟨v, hv, hearly⟩ := late
    apply compare P hP
    intro t u ht hu
    rw [show clockBlock B t u = _ from splice_block c t u P M]
    split_ifs with h
    · have bound (z : Fin (T + 1)) (hz : near z) : z.val ≤ c.val + 2 * k := by
        have hd := unaryClock_source_diameter_le w z v hz hv
        have hv' : v.val ≤ c.val := hearly
        omega
      rw [plateau_block c hM.isHermitian pM idle t u h.1.le (bound t ht) h.2.le (bound u hu),
        plateau_block c hP.isHermitian pP idle t u h.1.le (bound t ht) h.2.le (bound u hu)]
      exact marginal_sum a W w t u hmarg
    · rfl

/-- The projector onto legal clock times strictly after the cut. -/
noncomputable def lateProjector {T : ℕ} (D : Type*) [DecidableEq D] (c : Fin (T + 1)) :
    Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ :=
  Matrix.diagonal fun p => if c < p.1 then 1 else 0

/-- The blockwise splice is precisely the two-sided late-time compression of the difference. -/
theorem unaryClockSplice_eq_projected_difference {T : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (c : Fin (T + 1)) (P M : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ) :
    unaryClockSplice c P M = P + lateProjector D c * (M - P) * lateProjector D c := by
  ext a b
  by_cases ha : c < a.1 <;> by_cases hb : c < b.1 <;>
    simp [unaryClockSplice, lateProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb]

private theorem prop_column {T : ℕ} {D : Type*} [Fintype D] {U : Fin T → Matrix D D ℂ}
    {R : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ} (h : R.IsHermitian)
    (p : PropagatingHistory U R) (i : Fin T) (t : Fin (T + 1)) :
    clockBlock R t i.succ = clockBlock R t i.castSucc * (U i)ᴴ := by
  rw [← block_swap h i.succ t, p, Matrix.conjTranspose_mul, block_swap h]

private theorem clockMass {T : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    {U : Fin T → Matrix D D ℂ} (unit : ∀ i, (U i)ᴴ * U i = 1)
    {R : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ} (h : R.IsHermitian)
    (p : PropagatingHistory U R) (t : Fin (T + 1)) :
    (clockBlock R t t).trace = (clockBlock R 0 0).trace := by
  induction t using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [prop_column h p, p, Matrix.trace_mul_cycle, unit, Matrix.one_mul, ih]

private theorem equal_clockMass {T : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    {U : Fin T → Matrix D D ℂ} (unit : ∀ i, (U i)ᴴ * U i = 1)
    {P M : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ}
    (hP : P.IsHermitian) (hM : M.IsHermitian) (pP : PropagatingHistory U P)
    (pM : PropagatingHistory U M) (hn : M.trace = P.trace) (t : Fin (T + 1)) :
    (clockBlock M t t).trace = (clockBlock P t t).trace := by
  rw [clockMass unit hP pP t, clockMass unit hM pM t]
  rw [block_trace M, block_trace P] at hn
  have hT : (T : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero T
  simpa [clockMass unit hM pM, clockMass unit hP pP, nsmul_eq_mul, hT] using hn

/-- The splice of two normalized Hermitian histories of the same unitaries is Hermitian
and trace one, including when the late history is mixed. -/
theorem unaryClock_splice_trace_one {T : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (c : Fin (T + 1)) (U : Fin T → Matrix D D ℂ) (unit : ∀ i, (U i)ᴴ * U i = 1)
    (P M : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ)
    (hP : P.IsHermitian) (hM : M.IsHermitian) (pP : PropagatingHistory U P)
    (pM : PropagatingHistory U M) (nP : P.trace = 1) (nM : M.trace = 1) :
    (unaryClockSplice c P M).trace = 1 ∧ (unaryClockSplice c P M).IsHermitian :=
  splice_normalized c P M hP hM nP (equal_clockMass unit hP hM pP pM (nM.trans nP.symm))

/-- The standard half-weight propagation projector on a legal unary-clock edge. -/
noncomputable def propagationEdge {T : ℕ} {D : Type*} [DecidableEq D] (i : Fin T)
    (U : Matrix D D ℂ) : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ :=
  (2 : ℂ)⁻¹ • (clockObservable i.castSucc i.castSucc 1 + clockObservable i.succ i.succ 1 -
    clockObservable i.succ i.castSucc U - clockObservable i.castSucc i.succ Uᴴ)

/-- The Feynman–Kitaev propagation Hamiltonian on the legal subspace for the given gate list. -/
noncomputable def propagationHamiltonian {T : ℕ} {D : Type*} [DecidableEq D]
    (U : Fin T → Matrix D D ℂ) : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ :=
  ∑ i, propagationEdge i (U i)

private theorem edge_moments {T : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    {U : Fin T → Matrix D D ℂ} (unit : ∀ i, (U i)ᴴ * U i = 1)
    {R : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ} (h : R.IsHermitian)
    (p : PropagatingHistory U R) (i : Fin T) :
    (clockBlock R i.castSucc i.succ * U i).trace = (clockBlock R i.castSucc i.castSucc).trace ∧
    (clockBlock R i.succ i.castSucc * (U i)ᴴ).trace = (clockBlock R i.succ i.succ).trace := by
  constructor
  · rw [prop_column h p, Matrix.mul_assoc, unit, Matrix.mul_one]
  · rw [prop_column h p i i.succ]

/-- Both exact energy constraints hold for the actual gate list. The input penalty is
supported at time zero. On the crossing edge only a diagonal trace changes histories,
and its value is fixed by unitary propagation and normalization. -/
theorem unaryClock_splice_zero_energy {T : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (c : Fin (T + 1)) (U : Fin T → Matrix D D ℂ) (unit : ∀ i, (U i)ᴴ * U i = 1)
    (P M : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ)
    (hP : P.IsHermitian) (hM : M.IsHermitian) (pP : PropagatingHistory U P)
    (pM : PropagatingHistory U M) (hn : M.trace = P.trace)
    (input : Matrix D D ℂ) (init : (clockBlock P 0 0 * input).trace = 0) :
    let B := unaryClockSplice c P M
    (B * clockObservable 0 0 input).trace = 0 ∧ (B * propagationHamiltonian U).trace = 0 := by
  dsimp only
  constructor
  · simpa [trace_observable, splice_block] using init
  · rw [propagationHamiltonian, Matrix.mul_sum, Matrix.trace_sum]
    apply sum_eq_zero
    intro i _
    obtain ⟨hp, hp'⟩ := edge_moments unit hP pP i
    obtain ⟨hm, hm'⟩ := edge_moments unit hM pM i
    simp only [propagationEdge, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, trace_observable,
      Matrix.mul_one, splice_block, and_self, smul_eq_mul]
    by_cases he : c < i.castSucc
    · have hl := he.trans i.castSucc_lt_succ
      simp [he, hl, hm, hm']
    · by_cases hl : c < i.succ
      · simp [he, hl, hp, hp', equal_clockMass unit hP hM pP pM hn i.succ]
      · simp [he, hl, hp, hp']

/-- The isometric embedding of legal time/data states in the full unary-clock tensor space. -/
noncomputable def legalClockInclusion (T : ℕ) (D : Type*) [DecidableEq D] :
    Matrix ((Fin T → Bool) × D) (Fin (T + 1) × D) ℂ :=
  (fiberMatrix (fun p : Fin (T + 1) × D => (unaryClock T p.1, p.2)))ᴴ

private theorem restrict_columns {X Y Z : Type*} [DecidableEq Y] [Fintype Y]
    (A : Matrix Z Y ℂ) (f : X → Y) : A * (fiberMatrix f)ᴴ = A.submatrix id f := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, fiberMatrix, apply_ite star]

/-- Distinct unary clock times give orthogonal columns of the legal-space inclusion. -/
theorem legalClockInclusion_isometry (T : ℕ) (D : Type*) [Fintype D] [DecidableEq D] :
    (legalClockInclusion T D)ᴴ * legalClockInclusion T D = 1 := by
  have inj : Function.Injective (unaryClock T) := by
    intro t u h
    have he := unaryClock_hamming_eq_abs_sub t u
    rw [h] at he
    simp [hammingDist] at he
    exact Fin.ext (by omega)
  rw [legalClockInclusion, Matrix.conjTranspose_conjTranspose, restrict_columns]
  ext ⟨t, x⟩ ⟨u, y⟩
  simp [fiberMatrix, Matrix.one_apply, inj.eq_iff]

/-- A sum of tensor words acting on the full clock/data register. -/
noncomputable def fullLocalWordSum {T n k : ℕ} {L : Type*} [Fintype L]
    (a : L → ℂ) (W : L → LocalTensorWord T n k) :
    Matrix ((Fin T → Bool) × (Fin n → Bool)) ((Fin T → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.of fun p q => ∑ l, (a l * qubitTensor (W l).clock p.1 q.1) *
    qubitTensor (W l).data p.2 q.2

/-- Lifting a legal-clock operator by zero on illegal strings preserves the local-square
test exactly. Together with splice positivity, this gives the moment inequality directly
on the full tensor space for the same coefficients and single-qubit words. -/
theorem unaryClock_full_localSquare_trace {T n k : ℕ} {L : Type*} [Fintype L]
    (B : Matrix (Fin (T + 1) × (Fin n → Bool)) (Fin (T + 1) × (Fin n → Bool)) ℂ)
    (a : L → ℂ) (W : L → LocalTensorWord T n k) :
    let J := legalClockInclusion T (Fin n → Bool)
    let F := fullLocalWordSum a W
    ((J * B * Jᴴ) * Fᴴ * F).trace = (B * (localWordSum a W)ᴴ * localWordSum a W).trace := by
  let J := legalClockInclusion T (Fin n → Bool)
  let F := fullLocalWordSum a W
  have he : F * J = localWordSum a W := by
    unfold J legalClockInclusion
    rw [restrict_columns]
    rfl
  change ((J * B * Jᴴ) * Fᴴ * F).trace = _
  rw [← he, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle B, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

#print axioms fiberState_schmidtRank_eq_image_card
#print axioms shorPreQFT_schmidtRank_eq_min_order
#print axioms projected_work_rank_eq_image_card
#print axioms schmidt_fidelity_le_sqrt_rank_purity
#print axioms schmidt_fidelity_le_sqrt_rank_total_purity
#print axioms stabilizerRank_ge_coordSpan_dim
#print axioms stabilizerRank_projective_basis_change
#print axioms gn_odd_leaf_stabilizerRank_ge_cyclotomicDegree
#print axioms pauliCoeff_eq_trace
#print axioms pauli_parseval
#print axioms pauliL1_ge_distinct_xor_displacements
#print axioms pauliSupp_ge_distinct_xor_displacements
#print axioms pauliSupp_approx_ge
#print axioms nat_xor_double_inj
#print axioms paddedDoubleTopX_eq_conjugation
#print axioms paddedDouble_topX_pauliL1_ge
#print axioms paddedDouble_topX_pauliSupp_ge
#print axioms unaryClock_hamming_eq_abs_sub
#print axioms unaryClock_source_diameter_le
#print axioms unaryClock_splice_final_output_eq_fake
#print axioms unaryClock_splice_positive_on_localSquares
#print axioms unaryClockSplice_eq_projected_difference
#print axioms unaryClock_splice_trace_one
#print axioms unaryClock_splice_zero_energy
#print axioms legalClockInclusion_isometry
#print axioms unaryClock_full_localSquare_trace

end ShorResearch.WhiteBoxCircuitBarriers
