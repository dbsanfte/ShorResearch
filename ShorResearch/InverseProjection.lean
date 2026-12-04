import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

namespace ShorResearch

open Polynomial

/-- Clearing the inverse only uses the pseudoinverse identity, so this step
also holds when the shifted point is zero. -/
theorem squared_inverse_annihilator {R : Type*} [CommRing R] (x c v u w : R)
    (hshift : (x + c)^2 * v = x + c) (hunit : x * w = 1) :
    x * (x + c)^2 * (v - w - u) =
      x * (x + c) - x * (x + c)^2 * u - (x + c)^2 := by
  linear_combination x * hshift - (x + c)^2 * hunit

private theorem shifted_power_repeats {R : Type*} [Monoid R] (z : R)
    {p : ℕ} (hp : 0 < p) (hz : z^p = z) (k : ℕ) :
    z^((p - 1)*k + 1) = z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show (p - 1)*k + (p - 1) + 1 =
        ((p - 1)*k + 1) + (p - 1) by omega, pow_add, ih]
    simpa only [← pow_succ', Nat.sub_add_cancel hp] using hz

/-- Evaluation at an eighth root, or at the class of X in a cyclic quotient.
The value corresponding to the offset is allowed to be arbitrary. -/
theorem inverse_projection_identity {R : Type*} [CommRing R] (x c : R)
    {p q : ℕ} (hp : 0 < p) (hq : p - 1 ∣ q + 1) (hw : 8 ∣ q + 1)
    (hx : x^8 = 1) (hfrob : (x + c)^p = x + c) :
    x * (x + c)^2 * ((x + c)^q - x^q - c^q) =
      x * (x + c) - x * (x + c)^2 * c^q - (x + c)^2 := by
  apply squared_inverse_annihilator
  · obtain ⟨k, hk⟩ := hq
    rw [← pow_add, show 2 + q = (p - 1)*k + 1 by omega]
    exact shifted_power_repeats _ hp hfrob k
  · obtain ⟨k, hk⟩ := hw
    rw [← pow_succ', hk, pow_mul, hx, one_pow]

/-- The top four Laurent moments form a singular Hankel matrix when the
folded coefficient recurrence holds. Its right kernel contains (0,c²,2c,1). -/
theorem hankel_four_singular {R : Type*} [CommRing R] (b : ℕ → R) (c : R)
    (h : ∀ j < 4, c^2 * b (6-j) + (2*c) * b (5-j) + b (4-j) = 0) :
    (Matrix.of (fun i j : Fin 4 ↦ b (7-i.val-j.val))).det = 0 := by
  let v : Fin 4 → R := ![0, c^2, 2*c, 1]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (v := v) (i := (3 : Fin 4))
  · funext i
    have hi := i.isLt
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, v,
      show 7-i.val-1 = 6-i.val by omega,
      show 7-i.val-2 = 5-i.val by omega,
      show 7-i.val-3 = 4-i.val by omega, mul_comm] using h i.val hi
  · simp [v]

/-- A degree-three residue and a wrap of degree at most two give precisely
the coefficient recurrence used by the width-eight determinant test. -/
theorem width_eight_hankel_of_polynomial_certificate {R : Type*} [CommRing R]
    (b low wrap : R[X]) (c : R) (hlow : low.natDegree ≤ 3) (hwrap : wrap.natDegree ≤ 2)
    (h : (X^3 + C (2*c)*X^2 + C (c^2)*X) * b = low + (X^8-1)*wrap) :
    (Matrix.of (fun i j : Fin 4 ↦ b.coeff (7-i.val-j.val))).det = 0 := by
  apply hankel_four_singular _ c
  intro j hj
  have hc := congrArg (fun f : R[X] ↦ f.coeff (7-j)) h
  simp only [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    sub_mul, one_mul, coeff_sub] at hc
  rw [show X * b = X^1 * b by rw [pow_one], coeff_X_pow_mul'] at hc
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega : low.natDegree < 7-j),
    coeff_eq_zero_of_natDegree_lt (by omega : wrap.natDegree < 7-j)] at hc
  simpa [show 7-j-1 = 6-j by omega, show 7-j-2 = 5-j by omega,
    show 7-j-3 = 4-j by omega, add_assoc, add_comm, add_left_comm, mul_assoc] using hc

#print axioms inverse_projection_identity
#print axioms width_eight_hankel_of_polynomial_certificate

/-- Interior binomial contributions at offset 2, folded by exponent modulo 8. -/
private def residue17 (r : ℕ) : ℕ :=
  ((List.range 17).foldl (fun s k ↦
    if 0 < k ∧ k % 8 = r then s + Nat.choose 17 k * 2^(17-k) else s) 0) % 5

theorem fourth_minor_seventeen_mod_five :
    (Matrix.of (fun i j : Fin 4 ↦ (residue17 (i.val+j.val+1) : ZMod 5))).det = 3 := by
  have values : Matrix.of (fun i j : Fin 4 ↦ (residue17 (i.val+j.val+1) : ZMod 5)) =
      !![2, 2, 4, 1; 2, 4, 1, 3; 4, 1, 3, 3; 1, 3, 3, 1] := by
    funext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [values, Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix]
  decide

#print axioms fourth_minor_seventeen_mod_five

theorem third_minor_seventeen_mod_five :
    (Matrix.of (fun i j : Fin 3 ↦ (residue17 (i.val+j.val+1) : ZMod 5))).det = 2 := by
  have values : Matrix.of (fun i j : Fin 3 ↦ (residue17 (i.val+j.val+1) : ZMod 5)) =
      !![2, 2, 4; 2, 4, 1; 4, 1, 3] := by
    funext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [values, Matrix.det_fin_three]
  decide

#print axioms third_minor_seventeen_mod_five

/-- In characteristic five, an eighth root and its translate by a scalar
fixed by the second Frobenius can be powered using exponents modulo 24.
The representative 17 is positive, so this includes zero translates. -/
theorem eighth_root_defect_period_five {R : Type*} [CommRing R] [CharP R 5]
    (x c : R) (hx : x^8 = 1) (hc : c^25 = c) (n : ℕ) (hn : n % 24 = 17) :
    (c+x)^n - x^n - c^n = (c+x)^17 - x^17 - c^17 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hx25 : x^25 = x := by
    rw [show 25 = 8*3+1 by decide, pow_succ, pow_mul, hx, one_pow, one_mul]
  have hsum : (c+x)^25 = c+x := by
    simpa only [show 5^2 = 25 by decide, hc, hx25] using add_pow_char_pow c x 5 2
  have hperiod (z : R) (hz : z^25 = z) : z^n = z^17 := by
    have he : n = ((25-1)*(n/24) + 1) + 16 := by omega
    rw [he, pow_add, shifted_power_repeats z (by decide : 0 < 25) hz, ← pow_succ']
  rw [hperiod _ hsum, hperiod x hx25, hperiod c hc]

#print axioms eighth_root_defect_period_five

/-- The fourth leading Hankel determinant of the actual folded defect over
the prime field. This conclusion holds for every offset, including zero. -/
theorem folded_fourth_minor_zero (p q : ℕ) [Fact p.Prime]
    (hm : 8 ∣ p - 1) (hq : p - 1 ∣ q + 1) (c : ZMod p) :
    let b := ((X + C c)^(p*q) - X^(p*q) - C (c^(p*q))) %ₘ (X^8-1)
    (Matrix.of (fun i j : Fin 4 ↦ b.coeff (7-i.val-j.val))).det = 0 := by
  let A : (ZMod p)[X] := X^8 - 1
  let φ := AdjoinRoot.mk A
  let f : (ZMod p)[X] := (X + C c)^(p*q) - X^(p*q) - C (c^(p*q))
  let b := f %ₘ A
  let G : (ZMod p)[X] := X * (X + C c)^2
  let low : (ZMod p)[X] := X * (X + C c) - G * C (c^q) - (X + C c)^2
  change (Matrix.of (fun i j : Fin 4 ↦ b.coeff (7-i.val-j.val))).det = 0
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hx8 : φ X ^ 8 = 1 := by
    have hz : φ A = 0 := AdjoinRoot.mk_self
    simpa only [A, map_sub, map_pow, map_one, sub_eq_zero] using hz
  have hxp : φ X ^ p = φ X := by
    obtain ⟨k, hk⟩ := hm
    calc
      φ X ^ p = φ X ^ (8*k+1) := congrArg (fun e : ℕ ↦ φ X ^ e) (by omega)
      _ = _ := by rw [pow_succ, pow_mul, hx8, one_pow, one_mul]
  have hcp : φ (C c) ^ p = φ (C c) := by rw [← map_pow, ← C_pow, ZMod.pow_card]
  have hsp : (φ X + φ (C c)) ^ p = φ X + φ (C c) := by
    simpa only [map_pow, map_add, hxp, hcp] using
      congrArg φ (add_pow_char (X : (ZMod p)[X]) (C c) p)
  have hb : φ b = (φ X + φ (C c))^q - φ X ^ q - φ (C c)^q := by
    calc
      φ b = φ f := AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub f A)
      _ = _ := by simp only [f, map_sub, map_pow, map_add, pow_mul, hsp, hxp, hcp]
  have hquot : A ∣ G*b - low := by
    apply AdjoinRoot.mk_eq_mk.mp
    change φ (G*b) = φ low
    simpa only [G, low, map_sub, map_add, map_pow, map_mul, C_pow, hb] using
      inverse_projection_identity (φ X) (φ (C c)) hp hq (hm.trans hq) hx8 hsp
  have hdegA : A.natDegree = 8 := by
    simpa only [A, map_one] using (natDegree_X_pow_sub_C (n := 8) (r := (1 : ZMod p)))
  have hmonic : A.Monic := by
    simpa only [A, map_one] using monic_X_pow_sub_C (1 : ZMod p) (by decide : 8 ≠ 0)
  have hne : A ≠ 1 := fun h ↦ by simp [h] at hdegA
  have hdegB : b.natDegree < 8 := hdegA ▸ natDegree_modByMonic_lt f hmonic hne
  have hdegG : G.natDegree ≤ 3 := by dsimp [G]; compute_degree
  have hdegL : low.natDegree ≤ 3 := by dsimp [low, G]; compute_degree
  obtain ⟨wrap, hw⟩ := hquot
  have hdegW : wrap.natDegree ≤ 2 := by
    by_cases hzero : wrap = 0
    · simp [hzero]
    have hdeg := natDegree_sub_le (G*b) low
    rw [hw, natDegree_mul hmonic.ne_zero hzero, hdegA] at hdeg
    have hbound := natDegree_mul_le (p := G) (q := b)
    omega
  apply width_eight_hankel_of_polynomial_certificate b low wrap c hdegL hdegW
  have hexpand : (X^3 + C (2*c)*X^2 + C (c^2)*X) = G := by
    simp only [G, map_mul, map_ofNat, map_pow]
    ring
  rw [hexpand]
  change G*b = low + A*wrap
  rw [← hw]
  ring

#print axioms folded_fourth_minor_zero

end ShorResearch
