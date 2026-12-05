import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Stabilizer extent, affine supports, and Schmidt rank

Finite dictionary decompositions give extent bounds for exact and approximate states.
Integer Walsh coefficients test when an affine binary word stays in one residue class.
The remaining results count compatible group labels and identify radix and Fibonacci
relations used in period-finding states.
-/

namespace ShorResearch

open Finset
open scoped Matrix

section Dictionary

variable {I S : Type*} [Fintype I] [Fintype S]

/-- The unnormalized complex inner product in coordinates. -/
def dictOverlap (x y : I → ℂ) : ℂ := ∑ i, star (x i) * y i

/-- The largest squared overlap with an atom of the dictionary. -/
noncomputable def dictFidelity (a : S → I → ℂ) (x : I → ℂ) : ℝ :=
  sSup (Set.range fun j => ‖dictOverlap (a j) x‖ ^ 2)

/-- The infimum of squared coefficient ℓ₁ norms of decompositions of a vector. -/
noncomputable def dictExtent (a : S → I → ℂ) (x : I → ℂ) : ℝ :=
  sInf {v : ℝ | ∃ c : S → ℂ, (∀ i, x i = ∑ j, c j * a j i) ∧ v = (∑ j, ‖c j‖) ^ 2}

/-- Every vector has a decomposition in the dictionary. -/
def dictSpans (a : S → I → ℂ) : Prop :=
  ∀ x : I → ℂ, ∃ c : S → ℂ, ∀ i, x i = ∑ j, c j * a j i

/-- Extent minimized over unit vectors meeting an amplitude-overlap threshold. -/
noncomputable def dictSmoothExtent (a : S → I → ℂ) (x : I → ℂ) (e : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ y : I → ℂ, dictOverlap y y = 1 ∧
    1 - e ≤ ‖dictOverlap x y‖ ∧ v = dictExtent a y}

private theorem norm_overlap_swap (x y : I → ℂ) : ‖dictOverlap x y‖ = ‖dictOverlap y x‖ := by
  have h : star (dictOverlap x y) = dictOverlap y x := by
    simp [dictOverlap, star_sum, star_mul]
  rw [← h, norm_star]

/-- Pairing with a witness bounds the cost of every dictionary decomposition. -/
theorem stabilizer_extent_witness_bound [Nonempty S] (a : S → I → ℂ) (ha : dictSpans a)
    (w x : I → ℂ) : ‖dictOverlap w x‖ ^ 2 ≤ dictFidelity a w * dictExtent a x := by
  have atom (j : S) : ‖dictOverlap (a j) w‖ ^ 2 ≤ dictFidelity a w :=
    le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self j)
  have hF := (sq_nonneg _).trans (atom (Classical.arbitrary S))
  have bound (c : S → ℂ) (hc : ∀ i, x i = ∑ j, c j * a j i) :
      ‖dictOverlap w x‖ ^ 2 ≤ dictFidelity a w * (∑ j, ‖c j‖) ^ 2 := by
    have hexpand : dictOverlap w x = ∑ j, c j * dictOverlap w (a j) := by
      simp only [dictOverlap, hc, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring
    have hnorm : ‖dictOverlap w x‖ ≤ (∑ j, ‖c j‖) * √(dictFidelity a w) := by
      rw [hexpand, sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_overlap_swap]
      exact mul_le_mul_of_nonneg_left ((Real.le_sqrt (norm_nonneg _) hF).2 (atom j)) (norm_nonneg _)
    simpa [mul_pow, Real.sq_sqrt hF, mul_comm] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  obtain ⟨c, hc⟩ := ha x
  rcases hF.eq_or_lt with hz | hpos
  · simpa [← hz] using bound c hc
  · rw [mul_comm, ← div_le_iff₀ hpos]
    refine le_csInf ⟨_, c, hc, rfl⟩ ?_
    rintro _ ⟨d, hd, rfl⟩
    exact (div_le_iff₀ hpos).2 (by simpa [mul_comm] using bound d hd)

/-- The reciprocal fidelity lies between the fourth-moment bound and the extent. -/
theorem stabilizer_extent_magic_chain [Nonempty S] (a : S → I → ℂ) (ha : dictSpans a)
    (x : I → ℂ) (hx : dictOverlap x x = 1) (P : ℝ) (hP : 0 < P)
    (hF : 0 < dictFidelity a x) (hm : dictFidelity a x ^ 4 ≤ P) :
    (dictFidelity a x)⁻¹ ≤ dictExtent a x ∧
      Real.rpow P (-(1 : ℝ) / 4) ≤ (dictFidelity a x)⁻¹ := by
  constructor
  · rw [← one_div, div_le_iff₀ hF, mul_comm]
    simpa [hx] using stabilizer_extent_witness_bound a ha x x
  · change P ^ (-(1 : ℝ) / 4) ≤ _
    rw [neg_div, Real.rpow_neg hP.le, inv_le_inv₀ (Real.rpow_pos_of_pos hP _) hF]
    have h := Real.rpow_le_rpow (pow_nonneg hF.le 4) hm (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast_mul hF.le, show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h

/-- Amplitude error at most `e` costs a factor of `(1 - e)²` in the witness bound. -/
theorem smoothed_stabilizer_extent_lower_bound [Nonempty S] (a : S → I → ℂ) (ha : dictSpans a)
    (x : I → ℂ) (hx : dictOverlap x x = 1) (e : ℝ) (he : e ∈ Set.Icc 0 1)
    (hF : 0 < dictFidelity a x) : (1 - e) ^ 2 / dictFidelity a x ≤ dictSmoothExtent a x e := by
  refine le_csInf ⟨_, x, hx, ?_, rfl⟩ ?_
  · simpa [hx] using (sub_le_self 1 he.1)
  · rintro _ ⟨y, _, hy, rfl⟩
    rw [div_le_iff₀ hF, mul_comm]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr he.2) hy 2).trans (stabilizer_extent_witness_bound a ha x y)

end Dictionary

/-- Two Cauchy–Schwarz inequalities interpolate the second moment between ℓ₁ and ℓ₄. -/
theorem pauli_l1_fourth_moment_interpolation {J : Type*} [Fintype J]
    (v : J → ℝ) (D : ℝ) (hD : 0 < D) (h₂ : ∑ j, v j ^ 2 = D) :
    D ^ 3 ≤ (∑ j, |v j|) ^ 2 * (∑ j, v j ^ 4) := by
  let L := ∑ j, |v j|
  let C := ∑ j, |v j| ^ 3
  have h₁ : D ^ 2 ≤ L * C := by
    rw [← h₂]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ => abs_nonneg _) (fun _ _ => by positivity)
    intro j _
    rw [← pow_succ', ← sq_abs (v j)]
    exact le_of_eq (by ring)
  have h₃ : C ^ 2 ≤ D * ∑ j, v j ^ 4 := by
    rw [← h₂]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ => sq_nonneg _) (fun _ _ => by positivity)
    intro j _
    rw [← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, sq_abs]
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left (a := D) _ hD
  calc
    D * D ^ 3 = (D ^ 2) ^ 2 := by ring
    _ ≤ (L * C) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = L ^ 2 * C ^ 2 := mul_pow ..
    _ ≤ L ^ 2 * (D * ∑ j, v j ^ 4) := mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
    _ = _ := by dsimp [L]; ring

/-- Squaring the mixed-state overlap estimate gives a lower bound for the Pauli norm. -/
theorem pauli_l1_mixed_smoothing_bound (α P D : ℝ) (hα : 0 ≤ α) (hP : 0 < P) (hD : 0 ≤ D)
    (h : α ≤ Real.rpow P ((1 : ℝ) / 4) * Real.rpow D ((1 : ℝ) / 2)) :
    α ^ 2 * Real.rpow P (-(1 : ℝ) / 2) ≤ D := by
  change α ^ 2 * P ^ (-(1 : ℝ) / 2) ≤ D
  change α ≤ P ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 2) at h
  rw [neg_div, Real.rpow_neg hP.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hP _)]
  have hs := pow_le_pow_left₀ hα h 2
  rw [mul_pow, ← Real.rpow_mul_natCast hP.le, ← Real.rpow_mul_natCast hD] at hs
  norm_num at hs
  simpa [mul_comm] using hs

/-- The binary dot product of a label and a flat parameter. -/
def flatParity {k : ℕ} (u t : Fin k → ZMod 2) : ZMod 2 := ∑ j, u j * t j

/-- The integer represented by the affine bits, least significant coordinate first. -/
def flatWord {m k : ℕ} (b : Fin m → ZMod 2) (v : Fin m → Fin k → ZMod 2)
    (t : Fin k → ZMod 2) : ℤ :=
  ∑ i, (2 : ℤ) ^ i.val * ((b i + flatParity (v i) t).val : ℤ)

private def flatChar {k : ℕ} (u t : Fin k → ZMod 2) : ℤ := (-1) ^ (flatParity u t).val

private theorem flatSign_add : ∀ x y : ZMod 2,
    (-1 : ℤ) ^ (x + y).val = (-1) ^ x.val * (-1) ^ y.val := by decide

private theorem flatChar_sum {k : ℕ} (u : Fin k → ZMod 2) :
    ∑ t, flatChar u t = if u = 0 then (2 : ℤ) ^ k else 0 := by
  split_ifs with hu
  · subst u
    simp [flatChar, flatParity, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    have hone : u i = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hi
    let e : Fin k → ZMod 2 := Pi.single i 1
    have he : flatParity u e = 1 := by simp [flatParity, e, Pi.single_apply, mul_ite, hone]
    have shift (t : Fin k → ZMod 2) : flatChar u (t + e) = -flatChar u t := by
      have hp : flatParity u (t + e) = flatParity u t + flatParity u e := by
        simp [flatParity, mul_add, sum_add_distrib]
      rw [flatChar, hp, flatSign_add, he]
      change _ * (-1 : ℤ) ^ 1 = _
      simp [flatChar]
    have h := Equiv.sum_comp (Equiv.addRight e) (flatChar u)
    simp only [Equiv.coe_addRight, shift, sum_neg_distrib] at h
    omega

private theorem flatChar_pair {k : ℕ} (z u : Fin k → ZMod 2) :
    ∑ t, flatChar z t * flatChar u t = if z = u then (2 : ℤ) ^ k else 0 := by
  have prodChar (t : Fin k → ZMod 2) : flatChar z t * flatChar u t = flatChar (z + u) t := by
    simp [flatChar, flatParity, add_mul, sum_add_distrib, flatSign_add]
  have hneg : -u = u := funext fun i => ZMod.neg_eq_self_mod_two (u i)
  simp only [prodChar, flatChar_sum, add_eq_zero_iff_eq_neg, hneg]

private def flatCoeff {m k : ℕ} (b : Fin m → ZMod 2) (v : Fin m → Fin k → ZMod 2)
    (u : Fin k → ZMod 2) : ℤ :=
  ∑ i, if v i = u then (-1 : ℤ) ^ (b i).val * 2 ^ i.val else 0

private theorem flatWord_difference {m k : ℕ} (b : Fin m → ZMod 2)
    (v : Fin m → Fin k → ZMod 2) (t : Fin k → ZMod 2) :
    2 * (flatWord b v t - flatWord b v 0) = ∑ u, flatCoeff b v u * (1 - flatChar u t) := by
  have digit : ∀ d p : ZMod 2, 2 * (((d + p).val : ℤ) - d.val) =
      (-1 : ℤ) ^ d.val * (1 - (-1) ^ p.val) := by decide
  have hzero (u : Fin k → ZMod 2) : flatParity u 0 = 0 := by simp [flatParity]
  simp only [flatCoeff, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, flatWord, hzero, add_zero,
    ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold flatChar
  linear_combination (2 : ℤ) ^ i.val * digit (b i) (flatParity (v i) t)

/-- An affine binary word is constant modulo an odd modulus precisely when every
nonconstant Walsh coefficient is divisible by that modulus. -/
theorem affine_flat_in_progression_iff {m k : ℕ} (r : ℕ) (hr : Odd r) (b : Fin m → ZMod 2)
    (v : Fin m → Fin k → ZMod 2) :
    (∀ t, (r : ℤ) ∣ flatWord b v t - flatWord b v 0) ↔
    ∀ u : Fin k → ZMod 2, u ≠ 0 → (r : ℤ) ∣
      ∑ i : Fin m, if v i = u then (-1 : ℤ) ^ (b i).val * 2 ^ i.val else 0 := by
  have cop : IsCoprime (r : ℤ) 2 := (show Odd (r : ℤ) by exact_mod_cast hr).isCoprime_two
  change _ ↔ ∀ u, u ≠ 0 → (r : ℤ) ∣ flatCoeff b v u
  constructor
  · intro h u hu
    have transform (z : Fin k → ZMod 2) :
        ∑ t, (flatCoeff b v z * (1 - flatChar z t)) * flatChar u t =
          -(flatCoeff b v z * (if z = u then (2 : ℤ) ^ k else 0)) := by
      simp only [mul_assoc, sub_mul, one_mul, ← mul_sum, sum_sub_distrib, flatChar_sum,
        ite_eq_right hu, flatChar_pair, zero_sub, mul_neg]
    have hd := Finset.dvd_sum (s := univ) (f := fun t =>
      (2 * (flatWord b v t - flatWord b v 0)) * flatChar u t)
      (fun t _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h t) 2) _)
    simp only [flatWord_difference, sum_mul] at hd
    rw [sum_comm] at hd
    simpa [transform, mul_ite, (cop.pow_right (n := k)).dvd_mul_right_iff] using hd
  · intro h t
    apply cop.dvd_mul_left_iff.mp
    rw [flatWord_difference]
    apply Finset.dvd_sum
    intro u _
    by_cases hu : u = 0
    · subst u
      simp [flatChar, flatParity]
    · exact dvd_mul_of_dvd_left (h u hu) _

/-- Disjoint label fibers of size at least `w` consume at least `U.card * w` positions. -/
theorem affine_flat_weight_packing_bound {m : ℕ} {α : Type*} [DecidableEq α]
    (v : Fin m → α) (U : Finset α) (w : ℕ)
    (hw : ∀ u ∈ U, w ≤ (univ.filter fun i => v i = u).card) : U.card * w ≤ m := by
  calc
    U.card * w = ∑ _ ∈ U, w := by simp
    _ ≤ ∑ u ∈ U, (univ.filter fun i => v i = u).card := sum_le_sum hw
    _ = _ := sum_card_fiberwise_eq_card_filter univ U v
    _ ≤ m := by simpa using card_filter_le univ (fun i => v i ∈ U)

/-- The coset kernel has one rank-one block for each label reached from both sides. -/
theorem regev_coset_kernel_schmidt_rank {L R G : Type*} [Fintype L] [Fintype R]
    [Group G] [DecidableEq G] (f : L → G) (g : R → G) (h : G)
    (a : L → ℂ) (b : R → ℂ) (ha : ∀ l, a l ≠ 0) (hb : ∀ t, b t ≠ 0) :
    (Matrix.of fun l t => if f l * g t = h then a l * b t else 0).rank =
      ((univ.image f) ∩ (univ.image fun t => h * (g t)⁻¹)).card := by
  classical
  let q (t : R) := h * (g t)⁻¹
  let U := univ.image f ∩ univ.image q
  let K := Matrix.of fun l t => if f l = q t then a l * b t else 0
  have matchLabel (l : L) (t : R) : f l * g t = h ↔ f l = q t := eq_mul_inv_iff_mul_eq.symm
  simp only [matchLabel]
  change K.rank = U.card
  apply le_antisymm
  · let X := Matrix.of fun l (s : U) => if f l = s.val then a l else 0
    let Y := Matrix.of fun (s : U) t => if s.val = q t then b t else 0
    have factor : K = X * Y := by
      ext l t
      simp only [K, X, Y, Matrix.of_apply, Matrix.mul_apply]
      by_cases he : f l = q t
      · let s : U := ⟨f l, mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),
            he ▸ mem_image_of_mem _ (mem_univ _)⟩⟩
        rw [ite_eq_left he, sum_eq_single s]
        · simp [s, he]
        · intro z _ hz
          have hn : f l ≠ z.val := fun hh => hz (Subtype.ext hh.symm)
          simp [hn]
        · simp
      · rw [ite_eq_right he]
        symm
        apply sum_eq_zero
        intro z _
        by_cases hz : f l = z.val
        · simp [show z.val ≠ q t from fun hq => he (hz.trans hq)]
        · simp [hz]
    rw [factor]
    simpa using (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width
  · have reps (s : U) : (∃ l, f l = s.val) ∧ (∃ t, q t = s.val) := by
      simpa only [U, mem_inter, mem_image, mem_univ, true_and] using s.property
    choose row hrow using fun s => (reps s).1
    choose col hcol using fun s => (reps s).2
    let d (s : U) := a (row s) * b (col s)
    have minor : K.submatrix row col = Matrix.diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [K, Matrix.submatrix_apply, hrow, hcol, d]
      · simp [K, Matrix.submatrix_apply, hrow, hcol, hij]
    have unit : IsUnit (Matrix.diagonal d) := by
      apply (Matrix.isUnit_iff_isUnit_det _).2
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact prod_ne_zero_iff.mpr fun s _ => mul_ne_zero (ha _) (hb _)
    simpa [minor, Matrix.rank_of_isUnit _ unit] using K.rank_submatrix_le row col

/-- Normalizing the compatible left and right weights yields Schmidt probabilities. -/
theorem regev_schmidt_weights_sum_one {G : Type*} [Fintype G] [Group G]
    (A B : G → ℝ) (h : G) (hA : ∀ s, 0 < A s) (hB : ∀ s, 0 < B s)
    (Z : ℝ) (hZ : Z = ∑ s, A s * B (s⁻¹ * h)) (hpos : 0 < Z) :
    let p := fun s => A s * B (s⁻¹ * h) / Z
    (∑ s, p s) = 1 ∧ ∀ s, 0 ≤ p s := by
  dsimp only
  constructor
  · simp only [div_eq_mul_inv, ← sum_mul, ← hZ, mul_inv_cancel₀ hpos.ne']
  · exact fun s => div_nonneg (mul_nonneg (hA s).le (hB _).le) hpos.le

/-- The three allowed digit pairs on a free hexadecimal position. -/
theorem shor_b_minus_3_local_digit_solutions (u v' : ℕ) (hu : u ≤ 3) (hv : v' ≤ 7) :
    v' = 3 * u ↔ (u = 0 ∧ v' = 0) ∨ (u = 1 ∧ v' = 3) ∨ (u = 2 ∧ v' = 6) := by
  omega

/-- The low digit contributes thirteen and every higher digit contributes fifteen. -/
theorem shor_b_minus_3_carry_free_sum (t : ℕ) (ht : 1 ≤ t) (u v' : ℕ → ℕ)
    (hu : u 0 = 0) (hv : v' 0 = 2)
    (hd : ∀ j, 1 ≤ j → j < t → v' j = 3 * u j ∧ v' j ≤ 15) :
    3 * (∑ j ∈ range t, 16 ^ j * u j) + (∑ j ∈ range t, 16 ^ j * (15 - v' j)) =
      16 ^ t - 3 := by
  induction t, ht using Nat.le_induction with
  | base => simp [hu, hv]
  | succ t ht ih =>
    specialize ih (fun j hj hjt => hd j hj (by omega))
    obtain ⟨hm, hle⟩ := hd t ht (by omega)
    have digit : 3 * (16 ^ t * u t) + 16 ^ t * (15 - v' t) = 16 ^ t * 15 := by
      rw [mul_left_comm, ← Nat.mul_add, ← hm, show v' t + (15 - v' t) = 15 by omega]
    have hp : 3 ≤ 16 ^ t :=
      (by decide : 3 ≤ 16 ^ 1).trans (Nat.pow_le_pow_right (by decide) ht)
    rw [sum_range_succ, sum_range_succ, pow_succ]
    omega

/-- Two digit strings summing to five at each position encode a third of the Mersenne period. -/
theorem shor_mersenne_alternating_digit_sum (t : ℕ) (ht : 1 ≤ t) (u v : ℕ → ℕ)
    (hd : ∀ j < t, u j + v j = 5) :
    (∑ j ∈ range t, 16 ^ j * u j) + (∑ j ∈ range t, 16 ^ j * v j) = (16 ^ t - 1) / 3 := by
  suffices h : 3 * ((∑ j ∈ range t, 16 ^ j * u j) + (∑ j ∈ range t, 16 ^ j * v j)) + 1 =
      16 ^ t by omega
  induction t, ht using Nat.le_induction with
  | base => simpa using congrArg (fun n : ℕ => 3 * n + 1) (hd 0 (by decide))
  | succ t _ ih =>
    specialize ih (fun j hj => hd j (by omega))
    have digit : 16 ^ t * u t + 16 ^ t * v t = 16 ^ t * 5 := by
      rw [← Nat.mul_add, hd t (by omega)]
    rw [sum_range_succ, sum_range_succ, pow_succ]
    omega

/-- Exactly the recurrence and its negative cancel among the eight sign triples. -/
theorem fibonacci_three_probe_zero_frequencies (k : ℕ) (hk : 1 ≤ k) (s : ℤ × ℤ × ℤ)
    (hs : s ∈ ({(-1 : ℤ), 1} ×ˢ {(-1 : ℤ), 1} ×ˢ {(-1 : ℤ), 1} : Finset _)) :
    s.1 * (Nat.fib k : ℤ) + s.2.1 * (Nat.fib (k + 1) : ℤ) +
      s.2.2 * (Nat.fib (k + 2) : ℤ) = 0 ↔ s = (1, 1, -1) ∨ s = (-1, -1, 1) := by
  obtain ⟨a, b, c⟩ := s
  have ha : 0 < Nat.fib k := Nat.fib_pos.mpr hk
  have hb : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  simp only [mem_product, mem_insert, mem_singleton] at hs
  rcases hs with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;>
    norm_num [Nat.fib_add_two] <;> omega

/-- The Fibonacci companion matrix. -/
def fibMat : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

/-- Powers of the companion matrix record three consecutive Fibonacci numbers. -/
theorem fibonacci_matrix_pow_eq (k : ℕ) :
    fibMat ^ (k + 1) = !![(Nat.fib (k + 2) : ℤ), (Nat.fib (k + 1) : ℤ);
      (Nat.fib (k + 1) : ℤ), (Nat.fib k : ℤ)] := by
  induction k with
  | zero => norm_num [fibMat, Nat.fib_add_two]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fibMat, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two, Nat.add_assoc] <;> ring

/-- A Fibonacci multiple of the modulus makes the corresponding power scalar. -/
theorem fibonacci_matrix_scalar_resonance (k r : ℕ) (hr : r ∣ Nat.fib (k + 1)) :
    (fibMat.map (Int.castRingHom (ZMod r))) ^ (k + 1) =
      ((Nat.fib k : ℤ) : ZMod r) • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
  have hz : (Nat.fib (k + 1) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff ..).2 hr
  rw [← Matrix.map_pow, fibonacci_matrix_pow_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.map_apply, Nat.fib_add_two, hz]

end ShorResearch
