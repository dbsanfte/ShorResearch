import Mathlib.Algebra.Order.Chebyshev
import ShorResearch.ApproximateDequantBarriers

/-!
# Pauli moments and XOR energy of subset states

Walsh orthogonality counts the ordered pairs in the second moment and the
zero-XOR quadruples in the fourth. Summing the latter counts over shifts gives
the Boolean three-cube count in H33. The alternating-offset carry calculation
uses the quotient on constant-zero, constant-one and nonconstant carry columns.
-/

namespace ShorResearch.QuantumMagicAndXorEnergyBarriers

open Finset
open scoped BigOperators Matrix
open ShorResearch.ApproximateDequantBarriers (innerPauli)

/-- A word of `n` Boolean coordinates. -/
abbrev bitWord (n : ℕ) := Fin n → Bool

/-- Coordinatewise exclusive or. -/
def bitXor {n : ℕ} (x u : bitWord n) : bitWord n := fun i => xor (x i) (u i)

/-- The integer Walsh character indexed by the frequency word `v`. -/
def walshSign {n : ℕ} (v x : bitWord n) : ℤ :=
  ∏ i : Fin n, if v i && x i then -1 else 1

/-- Computational-basis amplitude of the uniform state on a finite subset. -/
noncomputable def subsetAmp {n : ℕ} (S : Finset (bitWord n)) (x : bitWord n) : ℝ :=
  if x ∈ S then 1 / Real.sqrt S.card else 0

/-- Points of the subset whose translate by `u` also belongs to it. -/
def xorFiber {n : ℕ} (S : Finset (bitWord n)) (u : bitWord n) : Finset (bitWord n) :=
  S.filter fun x => bitXor x u ∈ S

/-- The real Pauli expectation in the phase convention XᵘZᵛ. -/
noncomputable def subsetPauli {n : ℕ} (S : Finset (bitWord n)) (u v : bitWord n) : ℝ :=
  (∑ x ∈ xorFiber S u, (walshSign v x : ℝ)) / (S.card : ℝ)

/-- The number of ordered triples whose XOR supplies a fourth point of `A`. -/
def xorEnergy {n : ℕ} (A : Finset (bitWord n)) : ℕ :=
  ((A ×ˢ A ×ˢ A).filter fun t => bitXor (bitXor t.1 t.2.1) t.2.2 ∈ A).card

/-- The two amplitudes restrict the Pauli expectation to the XOR fiber. -/
theorem subset_pauli_expectation_eq {n : ℕ} (S : Finset (bitWord n)) (u v : bitWord n) :
    (∑ x : bitWord n, subsetAmp S (bitXor x u) * (walshSign v x : ℝ) * subsetAmp S x) =
      subsetPauli S u v := by
  rw [subsetPauli, sum_div, ← sum_subset (subset_univ (xorFiber S u)) ?_]
  · apply sum_congr rfl
    intro x hx
    obtain ⟨h, hu⟩ := mem_filter.mp hx
    simp only [subsetAmp, ite_eq_left h, ite_eq_left hu]
    conv_rhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg S.card)]
    ring
  · intro x _ hx
    by_cases h : x ∈ S
    · have hu : bitXor x u ∉ S := fun h' => hx (mem_filter.mpr ⟨h, h'⟩)
      simp [subsetAmp, hu]
    · simp [subsetAmp, h]

private theorem sign_xor {n : ℕ} (v x y : bitWord n) :
    (walshSign v (bitXor x y) : ℝ) = (walshSign v x : ℝ) * (walshSign v y : ℝ) := by
  suffices h : walshSign v (bitXor x y) = walshSign v x * walshSign v y by exact_mod_cast h
  unfold walshSign
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold bitXor
  cases v i <;> cases x i <;> cases y i <;> decide

private theorem sign_orthogonality {n : ℕ} (x y : bitWord n) :
    ∑ v : bitWord n, (walshSign v x : ℝ) * (walshSign v y : ℝ) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  let s (b a : Bool) : ℤ := if b && a then -1 else 1
  have digit (a b : Bool) : ∑ z : Bool, s z a * s z b = if a = b then 2 else 0 := by
    cases a <;> cases b <;> norm_num [s, Fintype.sum_bool]
  have h : ∑ v : bitWord n, walshSign v x * walshSign v y =
      if x = y then (2 : ℤ) ^ n else 0 := by
    change (∑ v : bitWord n, (∏ i, s (v i) (x i)) * ∏ i, s (v i) (y i)) = _
    simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i z => s z (x i) * s z (y i))]
    simp_rw [digit]
    split_ifs with he
    · subst y
      simp
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra! hall
        exact he (funext hall)
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  split_ifs at h ⊢ <;> exact_mod_cast h

private noncomputable def walshSum {n : ℕ} (A : Finset (bitWord n)) (v : bitWord n) : ℝ :=
  ∑ x ∈ A, (walshSign v x : ℝ)

/-- Summing against one character tests membership of its index in the subset. -/
private theorem sign_pairing {n : ℕ} (A : Finset (bitWord n)) (x : bitWord n) :
    ∑ v : bitWord n, (walshSign v x : ℝ) * walshSum A v =
      if x ∈ A then (2 : ℝ) ^ n else 0 := by
  simp only [walshSum, mul_sum]
  rw [sum_comm]
  simp_rw [sign_orthogonality]
  simp

/-- A list of character indices can have repetitions. Each index in the subset
contributes one full copy of the Walsh normalization. -/
private theorem count_pairings {n : ℕ} {ι : Type*} (T : Finset ι) (f : ι → bitWord n)
    (A : Finset (bitWord n)) :
    (∑ v : bitWord n, (∑ t ∈ T, (walshSign v (f t) : ℝ)) * walshSum A v) =
      (2 : ℝ) ^ n * (T.filter fun t => f t ∈ A).card := by
  simp only [sum_mul]
  rw [sum_comm]
  simp_rw [sign_pairing]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]

private theorem walsh_second {n : ℕ} (A : Finset (bitWord n)) :
    ∑ v, walshSum A v ^ 2 = (2 : ℝ) ^ n * A.card := by
  simpa [sq, walshSum] using count_pairings A id A

private theorem walsh_fourth {n : ℕ} (A : Finset (bitWord n)) :
    ∑ v, walshSum A v ^ 4 = (2 : ℝ) ^ n * xorEnergy A := by
  let f (t : bitWord n × bitWord n × bitWord n) := bitXor (bitXor t.1 t.2.1) t.2.2
  have cube (v : bitWord n) :
      walshSum A v ^ 3 = ∑ t ∈ A ×ˢ A ×ˢ A, (walshSign v (f t) : ℝ) := by
    rw [pow_succ, sq]
    simp only [walshSum, sum_product, f, sign_xor, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [pow_succ (walshSum A _) 3, cube]
  exact count_pairings _ f A

private theorem sum_fiber_card {n : ℕ} (S : Finset (bitWord n)) :
    ∑ u : bitWord n, ((xorFiber S u).card : ℝ) = (S.card : ℝ) ^ 2 := by
  have row (x : bitWord n) :
      ∑ u : bitWord n, (if bitXor x u ∈ S then (1 : ℝ) else 0) = S.card := by
    have hinv : Function.Involutive (bitXor x) := by
      intro u
      funext i
      dsimp [bitXor]
      cases x i <;> cases u i <;> rfl
    have h := Equiv.sum_comp (hinv.toPerm (bitXor x)) (fun y => if y ∈ S then (1 : ℝ) else 0)
    change (∑ u, (if bitXor x u ∈ S then (1 : ℝ) else 0)) = _ at h
    simpa using h
  simp only [xorFiber, natCast_card_filter]
  rw [sum_comm]
  simp_rw [row]
  simp [sq]

/-- For a nonempty subset state the normalized second Pauli moment is one. -/
theorem subset_pauli_purity {n : ℕ} (S : Finset (bitWord n)) (hS : S.Nonempty) :
    (∑ u : bitWord n, ∑ v : bitWord n, (subsetPauli S u v) ^ 2) / (2 : ℝ) ^ n = 1 := by
  change (∑ u : bitWord n, ∑ v, (walshSum (xorFiber S u) v / (S.card : ℝ)) ^ 2) / _ = _
  simp only [div_pow, ← sum_div, walsh_second, ← mul_sum, sum_fiber_card]
  have hs : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  field_simp

/-- H33's fourth Pauli moment counts the ordered Boolean three-cubes in the subset,
with normalization by the fourth power of its cardinality. -/
theorem subset_pauli_fourth_moment_eq_xor_energy {n : ℕ} (S : Finset (bitWord n)) :
    (∑ u : bitWord n, ∑ v : bitWord n, (subsetPauli S u v) ^ 4) / (2 : ℝ) ^ n =
      (∑ u : bitWord n, (xorEnergy (xorFiber S u) : ℝ)) / (S.card : ℝ) ^ 4 := by
  change (∑ u : bitWord n, ∑ v, (walshSum (xorFiber S u) v / (S.card : ℝ)) ^ 4) / _ = _
  simp only [div_pow, ← sum_div, walsh_fourth, ← mul_sum]
  rw [div_right_comm, mul_div_cancel_left₀ _ (by positivity)]

/-- Three ordered vertices uniquely determine the fourth in an XOR quadruple. -/
theorem xor_energy_le_card_cube {n : ℕ} (A : Finset (bitWord n)) : xorEnergy A ≤ A.card ^ 3 := by
  calc
    xorEnergy A ≤ (A ×ˢ A ×ˢ A).card := card_filter_le _ _
    _ = A.card ^ 3 := by simp [pow_succ, mul_assoc]

/-- Summing the cubic bound over shifts bounds the fourth-moment numerator. -/
theorem subset_pauli_fourth_moment_le_cubic_bound {n : ℕ} (S : Finset (bitWord n)) :
    (∑ u : bitWord n, (xorEnergy (xorFiber S u) : ℝ)) ≤
      ∑ u : bitWord n, ((xorFiber S u).card : ℝ) ^ 3 := by
  exact sum_le_sum fun u _ => by exact_mod_cast xor_energy_le_card_cube (xorFiber S u)

/-- The fourth power of the signed stabilizer average is bounded by the full
Pauli fourth moment. Injectivity counts each selected Pauli label once. -/
theorem stabilizer_fidelity_fourth_le_pauli_moment {m : ℕ} (ψ : Fin (2 ^ m) → ℂ)
    (a : Fin (2 ^ m) → Fin (2 ^ m) × Fin (2 ^ m)) (ha : Function.Injective a)
    (s : Fin (2 ^ m) → ℂ) (hs : ∀ j, ‖s j‖ = 1) :
    ‖(∑ j, s j * innerPauli ψ (a j).1 (a j).2) / (2 ^ m : ℂ)‖ ^ 4 ≤
      (∑ u, ∑ v, ‖innerPauli ψ u v‖ ^ 4) / (2 : ℝ) ^ m := by
  let f (p : Fin (2 ^ m) × Fin (2 ^ m)) := ‖innerPauli ψ p.1 p.2‖
  let D := (2 : ℝ) ^ m
  have hD : 0 < D := by dsimp [D]; positivity
  have hnorm : ‖∑ j, s j * innerPauli ψ (a j).1 (a j).2‖ ≤ ∑ j, f (a j) := by
    simpa [norm_mul, hs, f] using norm_sum_le univ (fun j => s j * innerPauli ψ (a j).1 (a j).2)
  have hjensen : (∑ j, f (a j)) ^ 4 / D ^ 3 ≤ ∑ j, f (a j) ^ 4 := by
    simpa [D] using pow_sum_div_card_le_sum_pow (s := univ) (f := fun j => f (a j))
      (fun j _ => norm_nonneg _) 3
  have hsub : (∑ j, f (a j) ^ 4) ≤ ∑ p, f p ^ 4 :=
    sum_le_sum_of_injOn a ha.injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => by positivity)
  rw [norm_div, norm_pow, Complex.norm_ofNat, div_pow]
  calc
    _ ≤ (∑ j, f (a j)) ^ 4 / D ^ 4 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (by positivity)
    _ = ((∑ j, f (a j)) ^ 4 / D ^ 3) / D := by rw [div_div, ← pow_succ]
    _ ≤ (∑ p, f p ^ 4) / D := div_le_div_of_nonneg_right (hjensen.trans hsub) hD.le
    _ = _ := by rw [Fintype.sum_prod_type]

/-- Coefficients with overlaps bounded by `s` have total overlap at most their
sum of norms times `s`. -/
theorem stabilizer_extent_overlap_bound {k : ℕ} (c b : Fin k → ℂ) (s : ℝ)
    (hs : ∀ j, ‖b j‖ ≤ s) :
    ‖∑ j : Fin k, c j * b j‖ ≤ (∑ j : Fin k, ‖c j‖) * s := by
  calc
    _ ≤ ∑ j, ‖c j * b j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖c j‖ * s := sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hs j) (norm_nonneg _)
    _ = _ := (sum_mul ..).symm

/-- The width-eight, period-three coset violates the proposed half-exponent bound. -/
theorem sharp_exponent_half_counterexample_m8_r3 :
    (5471440 : ℚ) / 86 ^ 4 < ((86 : ℚ) / 256) ^ 2 := by norm_num

/-- At flat size four the rank-two tagged union has moment below one quarter. -/
theorem rank_two_tagged_flats_counterexample : (23 : ℚ) / 128 < 1 / 4 := by norm_num

open private eq_sum_two_pow_filter_testBit from ShorResearch.ScatteredReadout

/-- Splitting a bounded word into its bits outside and inside the mask gives the
two integer identities used to separate the residue conditions. -/
theorem xor_residue_decomposition (m x u : ℕ) (hu : u < 2 ^ m) (hx : x < 2 ^ m) :
    let q := x &&& u
    let p := x &&& ((2 ^ m - 1) ^^^ u)
    x = p + q ∧ (x ^^^ u) + q = p + u := by
  let q := x &&& u
  let p := x &&& ((2 ^ m - 1) ^^^ u)
  change x = p + q ∧ (x ^^^ u) + q = p + u
  let digit (y i : ℕ) := if y.testBit i then 2 ^ i else 0
  have repr (y : ℕ) (hy : y < 2 ^ m) : (∑ i ∈ range m, digit y i) = y := by
    simpa only [digit, sum_filter] using (eq_sum_two_pow_filter_testBit m y hy).symm
  have hp : p < 2 ^ m := Nat.and_le_left.trans_lt hx
  have hq : q < 2 ^ m := Nat.and_lt_two_pow x hu
  have bits (i : ℕ) (hi : i ∈ range m) :
      digit x i = digit p i + digit q i ∧
      digit (x ^^^ u) i + digit q i = digit p i + digit u i := by
    simp only [digit, p, q, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      decide_eq_true (mem_range.mp hi)]
    cases x.testBit i <;> cases u.testBit i <;> simp
  constructor
  · simpa only [sum_add_distrib, repr x hx, repr p hp, repr q hq] using
      sum_congr rfl (fun i hi => (bits i hi).1)
  · simpa only [sum_add_distrib, repr _ (Nat.xor_lt_two_pow hx hu), repr p hp, repr q hq,
      repr u hu] using sum_congr rfl (fun i hi => (bits i hi).2)

/-- One alternating pair of carry transitions in H33, in the order R₁R₀. -/
def altTransferMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![16, 0, 0; 1, 1, 14; 2, 0, 2] * !![1, 1, 14; 0, 16, 0; 0, 2, 2]

/-- The alternating two-bit transfer satisfies its cubic recurrence, with the
first two power traces equal to 93 and 4737. -/
theorem alt_transfer_matrix_charpoly :
    altTransferMatrix ^ 3 + 1956 • altTransferMatrix =
      93 • altTransferMatrix ^ 2 + 1024 • 1 ∧
    altTransferMatrix.trace = 93 ∧ (altTransferMatrix ^ 2).trace = 4737 := by
  decide

end ShorResearch.QuantumMagicAndXorEnergyBarriers

#print axioms ShorResearch.QuantumMagicAndXorEnergyBarriers.subset_pauli_expectation_eq
#print axioms ShorResearch.QuantumMagicAndXorEnergyBarriers.subset_pauli_purity
#print axioms ShorResearch.QuantumMagicAndXorEnergyBarriers.subset_pauli_fourth_moment_eq_xor_energy
#print axioms ShorResearch.QuantumMagicAndXorEnergyBarriers.xor_energy_le_card_cube
#print axioms ShorResearch.QuantumMagicAndXorEnergyBarriers.subset_pauli_fourth_moment_le_cubic_bound
#print axioms ShorResearch.QuantumMagicAndXorEnergyBarriers.stabilizer_fidelity_fourth_le_pauli_moment
#print axioms ShorResearch.QuantumMagicAndXorEnergyBarriers.stabilizer_extent_overlap_bound
#print axioms ShorResearch.QuantumMagicAndXorEnergyBarriers.sharp_exponent_half_counterexample_m8_r3
#print axioms ShorResearch.QuantumMagicAndXorEnergyBarriers.rank_two_tagged_flats_counterexample
#print axioms ShorResearch.QuantumMagicAndXorEnergyBarriers.xor_residue_decomposition
#print axioms ShorResearch.QuantumMagicAndXorEnergyBarriers.alt_transfer_matrix_charpoly
