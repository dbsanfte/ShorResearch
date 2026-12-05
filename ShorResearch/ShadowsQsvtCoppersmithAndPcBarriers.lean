import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Shor orbit spectra, shadow moments, and algebraic barriers

The indicator matrix has one row per exponent, decomposed into full periods and a final
partial period. Its Gram diagonal gives the squared singular values. On a cyclic orbit,
Fourier orthogonality bounds the concentration of a sparse filter. Signed bit differences
and projective second moments control the two shadow calculations.

The determinant walls use the exact cost of a finite prefix. The polynomial calculus
results use ordinary polynomials for derivations and squarefree coefficients for
multiplication modulo the Boolean equations.
-/

namespace ShorResearch

open Finset

/-! ## Indicator matrix and cyclic filters -/

/-- The column label of a row in a full period block or the final partial block. -/
def shorBlockLabel {q r s : ℕ} (hs : s ≤ r) : (Fin q × Fin r) ⊕ Fin s → Fin r
  | .inl x => x.2
  | .inr x => x.castLE hs

/-- The Shor indicator after relabelling the occupied group columns. -/
def shorIndicatorMatrix {q r s : ℕ} (hs : s ≤ r) :
    Matrix ((Fin q × Fin r) ⊕ Fin s) (Fin r) ℝ :=
  fun x j => if shorBlockLabel hs x = j then 1 else 0

/-- Each row contributes one to the squared Frobenius norm. -/
theorem shor_indicator_frobenius_sq {q r s : ℕ} (hs : s ≤ r) :
    (∑ x, ∑ j, (shorIndicatorMatrix (q := q) hs x j) ^ 2) = (q : ℝ) * r + s := by
  simp [shorIndicatorMatrix, Fintype.card_sum, Fintype.card_prod]

/-- The column Gram matrix is diagonal, with one extra row in each of the first `s` columns. -/
theorem shor_indicator_gram_entries {q r s : ℕ} (hs : s ≤ r) (j k : Fin r) :
    ((shorIndicatorMatrix (q := q) hs).transpose * shorIndicatorMatrix (q := q) hs) j k =
      if j = k then (q : ℝ) + (if j.val < s then 1 else 0) else 0 := by
  classical
  by_cases e : j = k
  · subst k
    have K (x) : shorIndicatorMatrix (q := q) hs x j * shorIndicatorMatrix (q := q) hs x j =
        (if shorBlockLabel hs x = j then (1 : ℝ) else 0) := by
      by_cases h : shorBlockLabel hs x = j <;> simp [shorIndicatorMatrix, h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, K, Fintype.sum_sum_type,
      Fintype.sum_prod_type, shorBlockLabel, ite_true]
    change (∑ _ : Fin q, ∑ i : Fin r, if i = j then (1 : ℝ) else 0) +
      (∑ i : Fin s, if i.castLE hs = j then (1 : ℝ) else 0) = _
    by_cases h : j.val < s
    · let t : Fin s := ⟨j.val, h⟩
      have E (i : Fin s) : i.castLE hs = j ↔ i = t := by
        simp [Fin.ext_iff, t]
      simp [E, h]
    · have E (i : Fin s) : i.castLE hs ≠ j := by
        intro a
        have := congrArg Fin.val a
        simp at this
        omega
      simp [E, h]
  · have E (x : (Fin q × Fin r) ⊕ Fin s) :
        (if shorBlockLabel hs x = j then (1 : ℝ) else 0) *
          (if shorBlockLabel hs x = k then 1 else 0) = 0 := by
        split_ifs <;> simp_all
    simp [Matrix.mul_apply, Matrix.transpose_apply, shorIndicatorMatrix, E, e]

private theorem shor_block_ceiling {q r s : ℕ} (hs : s < r) :
    (q * r + s + r - 1) / r = q + (if s = 0 then 0 else 1) := by
  apply Nat.div_eq_of_lt_le <;> split_ifs <;> (first | subst s | skip) <;>
    simp_all [Nat.add_mul] <;> omega

/-- The largest Gram diagonal entry is the register length divided by the period, rounded up. -/
theorem shor_indicator_top_singular_sq {q r s : ℕ} (hs : s < r) :
    IsGreatest (Set.range fun j : Fin r =>
      ((shorIndicatorMatrix (q := q) hs.le).transpose * shorIndicatorMatrix (q := q) hs.le) j j)
      (((q * r + s + r - 1) / r : ℕ) : ℝ) := by
  have R : 0 < r := by omega
  rw [shor_block_ceiling hs]
  constructor
  · refine ⟨⟨0, R⟩, ?_⟩
    simp only [shor_indicator_gram_entries]
    by_cases h : s = 0 <;> simp [h, Nat.pos_of_ne_zero]
  · rintro _ ⟨j, rfl⟩
    simp only [shor_indicator_gram_entries]
    by_cases h : s = 0
    · simp [h]
    · simp [h]
      split_ifs <;> linarith

/-- The largest diagonal entry is the maximum quadratic gain on real unit vectors. -/
theorem diagonal_quadratic_form_max_gain {i : Type*} [Fintype i]
    (a : i → ℝ) {t : ℝ} (h : IsGreatest (Set.range a) t) :
    IsGreatest {v : ℝ | ∃ x : i → ℝ, (∑ j, (x j) ^ 2) = 1 ∧
      v = ∑ j, a j * (x j) ^ 2} t := by
  classical
  obtain ⟨k, hk⟩ := h.1
  constructor
  · refine ⟨(fun j => if j = k then 1 else 0), ?_, ?_⟩ <;> simp [mul_ite, hk]
  · rintro v ⟨x, hx, rfl⟩
    calc
      _ ≤ ∑ j, t * (x j) ^ 2 := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (h.2 ⟨j, rfl⟩) (sq_nonneg _)
      _ = _ := by rw [← mul_sum, hx, mul_one]

/-- The stable rank loses exactly the fraction `(r - s) / (q + 1)` at a partial
period. The empty register has zero energy. -/
theorem shor_indicator_stable_rank_formula {q r s : ℕ} (hs : s < r) :
    (∑ x, ∑ j, (shorIndicatorMatrix (q := q) hs.le x j) ^ 2) /
        (((q * r + s + r - 1) / r : ℕ) : ℝ) =
      if s = 0 then (if q = 0 then 0 else (r : ℝ)) else
        r - ((r : ℝ) - s) / (q + 1) := by
  rw [shor_indicator_frobenius_sq, shor_block_ceiling hs]
  by_cases hs₀ : s = 0
  · by_cases hq : q = 0 <;> simp [hs₀, hq]
  · simp only [hs₀, ite_false, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- A nonempty register containing exactly `q` full periods has stable rank `r`. -/
theorem shor_indicator_stable_rank_divisible {q r : ℕ} (hr : 0 < r) (hq : 0 < q) :
    (∑ x, ∑ j, (shorIndicatorMatrix (q := q) (Nat.zero_le r) x j) ^ 2) /
      (((q * r + 0 + r - 1) / r : ℕ) : ℝ) = r := by
  simpa [hq.ne'] using shor_indicator_stable_rank_formula (q := q) hr

private theorem orbit_phase_orthogonality {r : ℕ} (hr : 0 < r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (j l : Fin r) :
    (∑ k : Fin r, (ζ ^ j.val) ^ k.val * starRingEnd ℂ ((ζ ^ l.val) ^ k.val)) =
      if j = l then (r : ℂ) else 0 := by
  have root (i : Fin r) : (ζ ^ i.val) ^ r = 1 := by
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have norm_one := Complex.norm_eq_one_of_pow_eq_one (root l) hr.ne'
  have nz := pow_ne_zero l.val (hζ.ne_zero hr.ne')
  simp_rw [map_pow (starRingEnd ℂ) (ζ ^ l.val), ← Complex.inv_eq_conj norm_one,
    ← mul_pow, ← div_eq_mul_inv]
  rw [Fin.sum_univ_eq_sum_range]
  by_cases h : j = l
  · simp [h, nz]
  · have ne : ζ ^ j.val / ζ ^ l.val ≠ 1 := fun eq =>
      h (Fin.ext (hζ.pow_inj j.isLt l.isLt ((div_eq_one_iff_eq nz).mp eq)))
    rw [ite_eq_right h, geom_sum_eq ne, div_pow, root j, root l]
    simp

private theorem orbit_fourier_energy {r : ℕ} (hr : 0 < r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (c : Fin r → ℂ) :
    (∑ k : Fin r, ‖∑ j : Fin r, c j * ζ ^ (j.val * k.val)‖ ^ 2) =
      (r : ℝ) * ∑ j, ‖c j‖ ^ 2 := by
  have expand (k : Fin r) :
      ((‖∑ j : Fin r, c j * ζ ^ (j.val * k.val)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin r, ∑ l : Fin r, (c j * starRingEnd ℂ (c l)) *
          ((ζ ^ j.val) ^ k.val * starRingEnd ℂ ((ζ ^ l.val) ^ k.val)) := by
    simp only [Complex.sq_norm, ← Complex.mul_conj, map_sum, map_mul, sum_mul_sum, pow_mul]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  have energy :
      (∑ k : Fin r, ((‖∑ j : Fin r, c j * ζ ^ (j.val * k.val)‖ ^ 2 : ℝ) : ℂ)) =
        (r : ℂ) * ∑ j, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [expand]
    rw [sum_comm]
    apply Eq.trans (sum_congr rfl fun j _ => sum_comm)
    simp_rw [← mul_sum, orbit_phase_orthogonality hr hζ]
    simp [Complex.sq_norm, ← Complex.mul_conj, mul_comm, mul_sum]
  exact_mod_cast energy

/-- On the cyclic orbit, Parseval gives the total filter energy. Cauchy–Schwarz bounds
each squared response by the fraction `S.card / r` of that energy. -/
theorem sparse_qsvt_orbit_stable_rank_lower {r : ℕ} (hr : 1 ≤ r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (S : Finset (Fin r)) (c : Fin r → ℂ)
    (hc : ∀ j ∉ S, c j = 0) :
    let eig (k : Fin r) := ∑ j ∈ S, c j * ζ ^ (j.val * k.val)
    (∑ k, ‖eig k‖ ^ 2) = (r : ℝ) * ∑ j ∈ S, ‖c j‖ ^ 2 ∧
      ∀ k, (r : ℝ) * ‖eig k‖ ^ 2 ≤ (S.card : ℝ) * ∑ l, ‖eig l‖ ^ 2 := by
  intro eig
  have full (k : Fin r) : eig k = ∑ j : Fin r, c j * ζ ^ (j.val * k.val) :=
    sum_subset (subset_univ S) fun j _ hj => by simp [hc j hj]
  have energy : (∑ k, ‖eig k‖ ^ 2) = (r : ℝ) * ∑ j ∈ S, ‖c j‖ ^ 2 := by
    simp_rw [full]
    rw [orbit_fourier_energy hr hζ]
    congr 1
    exact (sum_subset (subset_univ S) fun j _ hj => by simp [hc j hj]).symm
  refine ⟨energy, fun k => ?_⟩
  have point : ‖eig k‖ ≤ ∑ j ∈ S, ‖c j‖ := by
    simpa [norm_mul, norm_pow, hζ.norm'_eq_one (by omega)] using
      (norm_sum_le S fun j => c j * ζ ^ (j.val * k.val))
  rw [energy, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) point 2).trans sq_sum_le_card_mul_sum_sq) (by positivity)

/-! ## Pauli flips and projective moments -/

/-- Integer encoded by a little-endian bit string. -/
def bitWordVal {m : ℕ} (x : Fin m → Bool) : ℤ :=
  ∑ j, if x j then (2 : ℤ) ^ j.val else 0

/-- The bit string obtained by flipping exactly the positions in `S`. -/
def bitWordFlip {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) (j : Fin m) : Bool :=
  if j ∈ S then !(x j) else x j

/-- Each flipped bit contributes its signed place value to the change in the encoded integer. -/
theorem bit_word_flip_signed_diff {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) :
    bitWordVal (bitWordFlip S x) - bitWordVal x =
      ∑ j ∈ S, (if x j then (-1 : ℤ) else 1) * 2 ^ j.val := by
  simp only [bitWordVal, ← Finset.sum_sub_distrib]
  conv_rhs => rw [← Finset.univ_inter S, ← Finset.sum_ite_mem]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ S <;> cases e : x j <;> simp [bitWordFlip, hj, e]

/-- A Pauli flip has zero trace against any coset-supported state if its signed sums miss all
multiples of the period. -/
theorem pre_qft_pauli_vanish_of_no_signed_multiple {m : ℕ} (S : Finset (Fin m)) (r : ℤ)
    (h : ∀ b : Fin m → Bool, ¬ r ∣ ∑ j ∈ S, (if b j then (-1 : ℤ) else 1) * 2 ^ j.val)
    (phase : (Fin m → Bool) → ℂ) (a : (Fin m → Bool) → (Fin m → Bool) → ℂ) :
    Matrix.trace ((Matrix.of fun x y => if y = bitWordFlip S x then phase x else 0) *
      (Matrix.of fun y x => if r ∣ bitWordVal y - bitWordVal x then a y x else 0)) = 0 := by
  classical
  have E (x y : Fin m → Bool) :
      (if y = bitWordFlip S x then phase x else 0) *
      (if r ∣ bitWordVal y - bitWordVal x then a y x else 0) = 0 := by
    by_cases e : y = bitWordFlip S x
    · subst y
      rw [bit_word_flip_signed_diff]
      simp only [h x, ite_false, mul_zero]
    · simp [e]
  change (∑ x, ∑ y, _) = _
  exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => E x y

/-- The projective two-design second moment determines the mean chi-squared divergence
from uniform measurement outcomes. -/
theorem projective_two_design_chi_sq_exact {C Z : Type*} [Fintype C] [Fintype Z]
    (p : C → Z → ℝ) (w : C → ℝ) (Q t : ℝ) (hQ : 0 < Q)
    (dim : (Fintype.card Z : ℝ) = Q) (norm : ∀ c, ∑ z, p c z = 1)
    (mass : ∑ c, w c = 1)
    (moment : ∀ z, ∑ c, w c * p c z ^ 2 = (1 + t) / (Q * (Q + 1))) :
    ∑ c, w c * (∑ z, (Q * p c z - 1) ^ 2 / Q) = (Q * t - 1) / (Q + 1) := by
  have I (c : C) : ∑ z, (Q * p c z - 1) ^ 2 / Q = Q * (∑ z, p c z ^ 2) - 1 := by
    have e (z) : (Q * p c z - 1) ^ 2 / Q = Q * p c z ^ 2 - 2 * p c z + 1 / Q := by
      field_simp
      ring
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [norm, dim, hQ.ne']
    ring
  simp_rw [I, mul_sub, mul_one, Finset.sum_sub_distrib, mass]
  have E (c : C) : w c * (Q * ∑ z, p c z ^ 2) = Q * ∑ z, w c * p c z ^ 2 := by
    rw [← mul_sum]
    ring
  simp_rw [E]
  rw [← mul_sum, Finset.sum_comm]
  simp_rw [moment]
  simp [dim]
  field_simp
  ring

/-- At purity `1 / r`, the mixed-state chi-squared divergence is at most `1 / r`. -/
theorem mixed_shor_clifford_chi_sq_le_inv_r {Q r : ℝ} (hQ : 0 < Q) (hr : 0 < r) :
    (Q * (1 / r) - 1) / (Q + 1) ≤ 1 / r := by
  apply (div_le_iff₀ (by linarith : 0 < Q + 1)).2
  nlinarith [one_div_pos.mpr hr]

/-- Pairing of a state with a measurement projector, in matrix coordinates. -/
def matrixPairing {i : Type*} [Fintype i] (A T : Matrix i i ℂ) : ℂ :=
  ∑ u : i × i, A u.1 u.2 * T u.2 u.1

/-- Contracting the two-design moment tensor gives the identity and swap trace terms. -/
theorem projective_two_design_contraction {i C : Type*} [Fintype i] [DecidableEq i] [Fintype C]
    (A : Matrix i i ℂ) (T : C → Matrix i i ℂ) (w : C → ℂ) (D : ℂ)
    (h : ∀ a b c d, ∑ t, w t * (T t a b * T t c d) =
      ((if a = b then (if c = d then 1 else 0) else 0) +
       (if a = d then (if c = b then 1 else 0) else 0)) * D) :
    (∑ t, w t * (matrixPairing A (T t)) ^ 2) = (A.trace ^ 2 + (A * A).trace) * D := by
  classical
  let B (u v : i × i) := A u.1 u.2 * A v.1 v.2
  have ex (t) : w t * (matrixPairing A (T t)) ^ 2 =
      ∑ u, ∑ v, B u v * (w t * (T t u.2 u.1 * T t v.2 v.1)) := by
    simp only [matrixPairing, pow_two, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    dsimp [B]
    ring
  simp_rw [ex]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl (fun u _ => Finset.sum_comm))
  simp_rw [← Finset.mul_sum, h]
  simp only [B, Fintype.sum_prod_type, mul_add, add_mul, Finset.sum_add_distrib,
    ← mul_assoc, ← Finset.sum_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two,
    Finset.sum_mul_sum]
  simp [mul_ite, Finset.sum_mul]

/-! ## Regev kernel and dual covolume -/

/-- The index of the kernel of the Regev homomorphism is the cardinality of its image. -/
theorem regev_kernel_index_eq_image_card {E G : Type*} [AddGroup E] [AddGroup G] (f : E →+ G) :
    f.ker.index = Nat.card f.range := AddSubgroup.index_ker f

/-- The absolute determinant of the inverse transpose is the reciprocal covolume. -/
theorem regev_dual_basis_det_inv {i : Type*} [Fintype i] [DecidableEq i] (B : Matrix i i ℝ) :
    |(B.transpose)⁻¹.det| = |B.det|⁻¹ := by
  simp [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]

/-! ## Finite and continuous determinant walls -/

/-- A single shift with a missing coefficient column can violate the prefix wall. -/
theorem coppersmith_singleton_gap_counterexample :
    (1 : ℝ) * (1 / 2) ^ 2 + (1 - 1) < (1 / 2) * 1 := by
  norm_num

/-- Twice the determinant exponent of a complete prefix, including its short-prefix correction. -/
theorem coppersmith_prefix_det_exact (d m : ℕ) (z : ℝ) :
    2 * (∑ k ∈ range d, ((k : ℝ) * z + (m : ℝ) - (min k m : ℕ))) =
    z * d * ((d : ℝ) - 1) + 2 * (min d m : ℕ) * (m : ℝ) -
      (min d m : ℕ) * ((min d m : ℕ) - 1 : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    by_cases h : d < m
    · rw [min_eq_left (by omega : d + 1 ≤ m), min_eq_left h.le]
      rw [min_eq_left h.le] at ih
      push_cast at ih ⊢
      linarith only [ih]
    · have h' : m ≤ d := by omega
      rw [min_eq_right (by omega : m ≤ d + 1), min_eq_right h']
      rw [min_eq_right h'] at ih
      push_cast at ih ⊢
      linarith only [ih]

/-- Every complete prefix satisfies the determinant wall at and above `b ^ 2`. -/
theorem coppersmith_finite_prefix_wall (d m : ℕ) (b z : ℝ) (hb : 0 ≤ b) (h1 : b ≤ 1)
    (hz : b ^ 2 ≤ z) :
    (d : ℝ) * b * m ≤ ∑ k ∈ range d, ((k : ℝ) * z + (m : ℝ) - (min k m : ℕ)) := by
  have H := coppersmith_prefix_det_exact d m z
  cases d with
  | zero => simp
  | succ n =>
    simp only [Nat.cast_succ] at H ⊢
    have nz : 0 ≤ (n : ℝ) := by positivity
    have mz : 0 ≤ (m : ℝ) := by positivity
    have extra := mul_nonneg (sub_nonneg.mpr hz)
      (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) nz)
    by_cases h : n < m
    · rw [min_eq_left (by omega : n + 1 ≤ m)] at H
      simp only [Nat.cast_succ] at H
      have hn : (n : ℝ) ≤ m := by exact_mod_cast h.le
      have hB := mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ 1 + b)
      have T : 0 ≤ 2 * (m : ℝ) * (1 - b) - (n : ℝ) * (1 - b ^ 2) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hn) hB,
          mul_nonneg mz (sq_nonneg (1 - b))]
      nlinarith only [H, extra, mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) T]
    · rw [min_eq_right (by omega : m ≤ n + 1)] at H
      have hn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
      by_cases h0 : n = 0
      · have : m = 0 := by omega
        subst n; subst m; norm_num at *
      · have np : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        have T : 0 ≤ b ^ 2 * ((n : ℝ) + 1) * n + m * ((m : ℝ) + 1) - 2 * ((n : ℝ) + 1) * b * m := by
          apply nonneg_of_mul_nonneg_left (b := (n : ℝ)) _ np
          nlinarith only [mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)
            (sq_nonneg ((n : ℝ) * b - m)), mul_nonneg mz (sub_nonneg.mpr hn)]
        linarith only [H, extra, T]

/-- Lowering individual prefix weights preserves the determinant wall. -/
theorem coppersmith_arbitrary_prefix_weights_wall (d m : ℕ) (i : ℕ → ℕ)
    (hi : ∀ k < d, i k ≤ min k m) (b z : ℝ) (hb : 0 ≤ b) (h1 : b ≤ 1) (hz : b ^ 2 ≤ z) :
    (d : ℝ) * b * m ≤ ∑ k ∈ range d, ((k : ℝ) * z + (m : ℝ) - (i k : ℕ)) := by
  apply (coppersmith_finite_prefix_wall d m b z hb h1 hz).trans
  exact sum_le_sum fun k hk => sub_le_sub_left (by exact_mod_cast hi k (mem_range.mp hk)) _

/-- At balanced divisor size, the finite wall holds for every long prefix.
At the threshold, the margin vanishes at `2 * m + 1` and `2 * m + 2`. -/
theorem coppersmith_balanced_finite_margin (d m : ℕ) (hm : 1 ≤ m) (hd : m + 1 ≤ d)
    (z : ℝ) (hz : (m : ℝ) / (4 * m + 2) ≤ z) :
    (d : ℝ) * (1 / 2) * m ≤ ∑ k ∈ range d, ((k : ℝ) * z + m - (min k m : ℕ)) := by
  have prefixSum := coppersmith_prefix_det_exact d m z
  rw [min_eq_right (by omega : m ≤ d)] at prefixSum
  have den : 0 < 4 * (m : ℝ) + 2 := by positivity
  have dpos : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have slack := mul_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ den).mp hz))
    (Nat.cast_nonneg (α := ℝ) d)) (sub_nonneg.mpr dpos)
  have consecutive : 0 ≤ ((d : ℝ) - (2 * m + 1)) * (d - (2 * m + 2)) := by
    by_cases h : d ≤ 2 * m + 1
    · have h' : (d : ℝ) ≤ 2 * m + 1 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : 2 * (m : ℝ) + 2 ≤ d := by exact_mod_cast (show 2 * m + 2 ≤ d by omega)
      exact mul_nonneg (by linarith) (by linarith)
  apply (mul_le_mul_iff_left₀ den).mp
  nlinarith only [congrArg ((4 * (m : ℝ) + 2) * ·) prefixSum, slack,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) consecutive]

/-- The balanced threshold is sharp across prefix lengths. Necessity already follows
by testing the prefix of length `2 * m + 1`. -/
theorem coppersmith_balanced_finite_margin_iff (m : ℕ) (hm : 1 ≤ m) (z : ℝ) :
    (∀ d : ℕ, m + 1 ≤ d →
      (d : ℝ) * (1 / 2) * m ≤ ∑ k ∈ range d, ((k : ℝ) * z + m - (min k m : ℕ))) ↔
      (m : ℝ) / (4 * m + 2) ≤ z := by
  refine ⟨fun h => ?_, fun hz d hd => coppersmith_balanced_finite_margin d m hm hd z hz⟩
  have bound := h (2 * m + 1) (by omega)
  have cost := coppersmith_prefix_det_exact (2 * m + 1) m z
  rw [min_eq_right (by omega : m ≤ 2 * m + 1)] at cost
  push_cast at bound cost
  apply (div_le_iff₀ (by positivity : 0 < 4 * (m : ℝ) + 2)).2
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast (show 0 < m by omega) : 0 < (m : ℝ))).mp
  linarith only [bound, cost]

/-- The continuous long-prefix excess is nonnegative at and above the quadratic threshold. -/
theorem coppersmith_continuous_integral_wall (b z r : ℝ) (hz : b ^ 2 ≤ z) :
    0 ≤ z * r ^ 2 - 2 * b * r + 1 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg r), sq_nonneg (b * r - 1)]

/-- The continuous excess for the unravelled Boneh–Durfee wedge is nonnegative. -/
theorem boneh_durfee_unravelled_continuous_wall (z t : ℝ) (h : (1 - z) ^ 2 ≤ 1 / 2) :
    0 ≤ t ^ 2 + (4 * z - 2) * t + 4 * z - 1 := by
  nlinarith only [sq_nonneg (t + 2 * z - 1), h]

/-- The arithmetic–geometric mean inequality bounds the cost of one unravelled run. -/
theorem boneh_durfee_unravelled_run_lower (i h a δ : ℝ) (hi : 0 < i) (hh : 0 < h) :
    (δ - 1 + 1 / Real.sqrt 2) * i + a / 2 ≤
      δ * i + a / 2 - i + h / 4 + i ^ 2 / (2 * h) := by
  have product : ((1 / Real.sqrt 2 * i) / 2) ^ 2 = (h / 4) * (i ^ 2 / (2 * h)) := by
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    ring
  have run := two_mul_le_add_of_sq_le_mul (by positivity : 0 ≤ h / 4)
    (div_pos (pow_pos hi 2) (by positivity : 0 < 2 * h)).le product.le
  linarith only [run]

/-! ## Polynomial calculus and Boolean degree -/

open MvPolynomial

variable {K I J : Type*} [Field K]

/-- Substituting polynomials of degree at most one cannot increase total degree. -/
theorem mvpoly_affine_subst_degree_le (v : I → MvPolynomial J K) (hv : ∀ i, (v i).totalDegree ≤ 1)
    (p : MvPolynomial I K) :
    ((eval₂Hom C v) p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd s.support _).trans
  apply le_trans _ (le_totalDegree hs)
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (s i) (hv i))

/-- Pinning one factor of a product equation leaves a scalar multiple of the other factor. -/
theorem mvpoly_pin_product_linear (v : I → MvPolynomial J K) (a y : MvPolynomial I K)
    (c n : K) (hc : eval₂Hom C v a = C c) :
    eval₂Hom C v (a * y - C n) = C c * eval₂Hom C v y - C n := by
  rw [map_sub, map_mul, hc, eval₂Hom_C]

/-- Polynomial calculus derivations from the input equations `G`, with degree cap `D`. -/
inductive PolyCalc (G : Set (MvPolynomial I K)) (D : ℕ) : MvPolynomial I K → Prop
  /-- Use an input equation within the degree cap. -/
  | ax {p} : p ∈ G → p.totalDegree ≤ D → PolyCalc G D p
  /-- Add two derived polynomials. -/
  | add {p q} : PolyCalc G D p → PolyCalc G D q → PolyCalc G D (p + q)
  /-- Multiply a derived polynomial by a field element. -/
  | scale (c : K) {p} : PolyCalc G D p → PolyCalc G D (C c * p)
  /-- Multiply by one variable when the result fits within the cap. -/
  | var (i : I) {p} : PolyCalc G D p → (X i * p).totalDegree ≤ D → PolyCalc G D (X i * p)

/-- Substituting constants or variables transports a derivation at its original degree cap. -/
theorem pc_degree_monotone_under_pinning {G : Set (MvPolynomial I K)} {H : Set (MvPolynomial J K)}
    {D : ℕ} (v : I → MvPolynomial J K)
    (hv : ∀ i, (∃ c, v i = C c) ∨ (∃ j, v i = X j))
    (ha : ∀ p ∈ G, p.totalDegree ≤ D → PolyCalc H D (eval₂Hom C v p))
    {p} (h : PolyCalc G D p) : PolyCalc H D (eval₂Hom C v p) := by
  have lin (i) : (v i).totalDegree ≤ 1 := by
    rcases hv i with ⟨c, hc⟩ | ⟨j, hj⟩
    · simp [hc]
    · simp [hj]
  induction h with
  | ax hm hd => exact ha _ hm hd
  | add _ _ h₁ h₂ => rw [map_add]; exact .add h₁ h₂
  | scale c _ ih => rw [map_mul, eval₂Hom_C]; exact .scale c ih
  | var i _ hd ih =>
    have b := (mvpoly_affine_subst_degree_le v lin _).trans hd
    rw [map_mul] at b ⊢
    simp only [coe_eval₂Hom, eval₂_X] at b ⊢
    rcases hv i with ⟨c, hc⟩ | ⟨j, hj⟩
    · rw [hc]; exact .scale c ih
    · rw [hj] at b ⊢; exact .var j ih b

variable {V : Type*} [CharZero K]

/-- Below the middle layer, the kernel of the subset inclusion matrix is trivial in
characteristic zero. -/
theorem char_zero_inclusion_matrix_injective (U : Finset V) (k : ℕ) (hn : 2 * k < U.card)
    (a : Finset V → K) (h : ∀ t ∈ U.powersetCard (k + 1),
      ∑ s ∈ t.powersetCard k, a s = 0) {s} (hs : s ∈ U.powersetCard k) :
    a s = 0 := by
  classical
  let B := U.powersetCard k
  -- Count each k-subset once for every one-element extension inside T.
  have lift (T : Finset V) (hT : T ⊆ U) (hc : k < T.card) :
      ∑ u ∈ B, (if u ⊆ T then a u else 0) = 0 := by
    have inner (t : Finset V) (ht : t ⊆ U) :
        ∑ u ∈ B, (if u ⊆ t then a u else 0) = ∑ u ∈ t.powersetCard k, a u := by
      rw [← sum_filter]
      congr 1
      ext u
      simp only [B, mem_filter, mem_powersetCard]
      exact ⟨fun e => ⟨e.2, e.1.2⟩, fun e => ⟨⟨e.1.trans ht, e.2⟩, e.1⟩⟩
    have zero : (∑ t ∈ T.powersetCard (k + 1), ∑ u ∈ B,
        if u ⊆ t then a u else 0) = 0 := by
      refine sum_eq_zero fun t ht => ?_
      have e := mem_powersetCard.mp ht
      rw [inner t (e.1.trans hT)]
      exact h _ (mem_powersetCard.mpr ⟨e.1.trans hT, e.2⟩)
    rw [sum_comm] at zero
    have Z : ((T.card - k : ℕ) : K) * (∑ u ∈ B, if u ⊆ T then a u else 0) = 0 := by
      apply Eq.trans _ zero
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      by_cases e : u ⊆ T
      · have c := (mem_powersetCard.mp (show u ∈ U.powersetCard k from hu)).2
        simp only [e, ite_true]
        rw [card_filter_powersetCard_subset _ _ _ e (by omega),
          c, Nat.add_sub_cancel_left, Nat.choose_one_right]
      · simp only [e, ite_false, mul_zero]
        have emp : ((T.powersetCard (k + 1)).filter (u ⊆ ·)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro t ht
          have j := mem_filter.mp ht
          exact e (j.2.trans (mem_powersetCard.mp j.1).1)
        simp [emp]
    exact (mul_eq_zero.mp Z).resolve_left (by exact_mod_cast (show T.card - k ≠ 0 by omega))
  -- Inclusion–exclusion over subsets removed from U isolates the coefficient of s.
  have se := mem_powersetCard.mp hs
  have W : (∑ t ∈ s.powerset, ∑ u ∈ B,
      (if u ⊆ U \ t then (-1 : K) ^ t.card * a u else 0)) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have et := mem_powerset.mp ht
    have ct := card_le_card et
    have q := lift (U \ t) sdiff_subset (by rw [card_sdiff_of_subset (et.trans se.1)]; omega)
    simpa only [mul_sum, mul_ite, mul_zero] using congrArg ((-1 : K) ^ t.card * ·) q
  rw [sum_comm] at W
  have term (u : Finset V) (hu : u ∈ B) :
      (∑ t ∈ s.powerset, if u ⊆ U \ t then (-1 : K) ^ t.card * a u else 0) =
        if s = u then a u else 0 := by
    have eu := mem_powersetCard.mp (show u ∈ U.powersetCard k from hu)
    rw [← sum_filter, ← sum_mul]
    have sets : s.powerset.filter (fun t => u ⊆ U \ t) = (s \ u).powerset := by
      ext t
      simp only [mem_filter, mem_powerset, subset_sdiff]
      grind [Disjoint.symm]
    rw [sets]
    have alt : (∑ t ∈ (s \ u).powerset, (-1 : K) ^ t.card) =
        if s \ u = ∅ then 1 else 0 := by
      exact_mod_cast (sum_powerset_neg_one_pow_card (x := s \ u))
    rw [alt]
    by_cases he : s = u
    · simp [he]
    · have ne : s \ u ≠ ∅ := fun z => he (eq_of_subset_of_card_le
          (sdiff_eq_empty_iff_subset.mp z) (by omega))
      simp [ne, he]
  rw [sum_congr rfl term] at W
  simpa [hs, B] using W

variable [DecidableEq V]

/-- Scaling by nonzero variable weights preserves injectivity of the inclusion matrix. -/
theorem char_zero_weighted_layer_injective (U : Finset V) (k : ℕ) (hn : 2 * k < U.card)
    (w : V → K) (hw : ∀ i, w i ≠ 0) (a : Finset V → K)
    (h : ∀ t ∈ U.powersetCard (k + 1),
      ∑ s ∈ t.powersetCard k, a s * ∏ i ∈ t \ s, w i = 0)
    {s} (hs : s ∈ U.powersetCard k) : a s = 0 := by
  classical
  let W := fun (t : Finset V) => ∏ i ∈ t, w i
  have nz (t) : W t ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hw i
  have H := char_zero_inclusion_matrix_injective U k hn (fun t => a t / W t) (by
    intro t ht
    apply (mul_eq_zero_iff_left (nz t)).mp
    apply Eq.trans _ (h t ht)
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    have E : (∏ i ∈ t \ u, w i) * W u = W t :=
      prod_sdiff (mem_powersetCard.mp hu).1
    rw [← E]
    field_simp [nz u]) hs
  exact (div_eq_zero_iff.mp H).resolve_right (nz s)

/-- Squarefree coefficients of a Boolean linear form times a multilinear polynomial. -/
def boolLinearTimes (w : V → K) (b : K) (a : Finset V → K) (t : Finset V) : K :=
  ((∑ i ∈ t, w i) - b) * a t + if t = ∅ then 0 else
    ∑ s ∈ t.powersetCard (t.card - 1), a s * ∏ i ∈ t \ s, w i

/-- Below the middle layer, Boolean multiplication by a linear form with nonzero weights
raises the exact multilinear degree by one. -/
theorem ips_char_zero_degree_rise (U : Finset V) (k : ℕ) (hn : 2 * k < U.card)
    (w : V → K) (hw : ∀ i, w i ≠ 0) (b : K) (a : Finset V → K)
    (degree_le : ∀ t ⊆ U, k < t.card → a t = 0)
    {s : Finset V} (hs : s ∈ U.powersetCard k) (ha : a s ≠ 0) :
    (∃ t ∈ U.powersetCard (k + 1), boolLinearTimes w b a t ≠ 0) ∧
      ∀ t ⊆ U, k + 1 < t.card → boolLinearTimes w b a t = 0 := by
  constructor
  · by_contra! no
    apply ha (char_zero_weighted_layer_injective U k hn w hw a (by
      intro t ht
      obtain ⟨sub, card⟩ := mem_powersetCard.mp ht
      have ne : t ≠ ∅ := by intro he; simp [he] at card
      simpa [boolLinearTimes, degree_le t sub (by omega), ne, card] using no t ht) hs)
  · intro t sub ht
    have ne : t ≠ ∅ := by intro he; simp [he] at ht
    simp only [boolLinearTimes, degree_le t sub (by omega), mul_zero, ne, ite_false, zero_add]
    refine sum_eq_zero fun u hu => ?_
    obtain ⟨ut, card⟩ := mem_powersetCard.mp hu
    rw [degree_le u (ut.trans sub) (by omega), zero_mul]

end ShorResearch
