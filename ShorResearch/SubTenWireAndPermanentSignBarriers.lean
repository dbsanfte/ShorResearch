import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# Wire counts for multiplication and cancellation in integer permanents

The wire bounds use the modulus capacities, prefix widths, and random-cut estimate
as hypotheses. For a two-port matrix, reduction modulo two turns the four bordered
permanents into determinants. When the interior is invertible, these four determinants
determine the four entries of its Schur complement.
-/

namespace ShorResearch.SubTenWireAndPermanentSignBarriers

open Equiv Finset

/-! ## Modular multiplication tests and wire counts -/

/-- A multiple of the modulus strictly inside the absolute error window must vanish. -/
theorem modular_window_eq {a b c q : ℤ}
    (hd : q ∣ a * b - c) (hw : |a * b - c| < q) : a * b = c :=
  sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hw)

/-- Intersecting product and output intervals of widths below `2 * s` and `s`
place the product within `3 * s` of the proposed output. -/
theorem prefix_window_bound {a b c al ah bl bh cl ch s : ℤ}
    (hab : al * bl ≤ a * b) (hab' : a * b ≤ ah * bh)
    (hc : cl ≤ c) (hc' : c ≤ ch) (hlo : al * bl ≤ ch) (hhi : cl ≤ ah * bh)
    (hp : ah * bh - al * bl < 2 * s) (hz : ch - cl < s) :
    |a * b - c| < 3 * s := by
  rw [abs_lt]
  constructor <;> linarith

/-- Agreement of two residues at every modulus makes their difference divisible by the lcm. -/
theorem multiple_lcm_dvd_abs_sub {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    {x y : ℕ} (h : ∀ i ∈ s, Nat.ModEq (q i) x y) :
    (s.lcm q : ℕ) ∣ Int.natAbs ((y : ℤ) - x) := by
  apply Finset.lcm_dvd
  intro i hi
  simpa using Int.natAbs_dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp (h i hi))

/-- If zero is the only output in the range divisible by a positive modulus,
the modulus must cover the entire output range. -/
theorem modular_capacity_necessary {m q : ℕ}
    (h : ∀ c < 2 ^ (2 * m), q ∣ c → c = 0) (hq : 0 < q) : 2 ^ (2 * m) ≤ q := by
  by_contra! hlt
  exact hq.ne' (h q hlt (dvd_refl q))

/-- Three separate residue streams and the designated input and output wires cost at least
`10 * m` wires when the moduli cover the full output range. -/
theorem three_streams_ten_m_lower {ι : Type*} (s : Finset ι) (q w : ι → ℕ) (m W : ℕ)
    (hc : 2 ^ (2 * m) ≤ ∏ i ∈ s, q i) (hw : ∀ i ∈ s, q i ≤ 2 ^ w i)
    (he : 4 * m + 3 * (∑ i ∈ s, w i) ≤ W) : 10 * m ≤ W := by
  have hp := hc.trans (Finset.prod_le_prod hw)
  rw [Finset.prod_pow_eq_pow_sum] at hp
  have hs : 2 * m ≤ ∑ i ∈ s, w i :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  omega

/-- Routing both prefixes saves strictly more than `4 * m / u` wires in the two-ended
construction, expressed without division. -/
theorem two_ends_sub_ten_saving {m u b e v : ℕ} (hu : 2 ≤ u)
    (hb : u ^ 2 * b < m + 3 * u ^ 2) (hl : m ≤ u ^ 2 * b)
    (hc : 18 * u ^ 3 + 8 * u ^ 3 * e + 2 * u * v ≤ 2 * m) :
    u * (4 * m + (2 * u - 2) * u * (3 * b + 4 * e) + 2 * v) + 4 * m < 10 * u * m := by
  have hz : (2 * u - 2) + 2 = 2 * u := by omega
  have ht := congrArg (fun t : ℕ => t * u ^ 2 * (3 * b + 4 * e)) hz
  have hh := Nat.mul_lt_mul_of_pos_left hb (show 0 < 6 * u by omega)
  nlinarith only [ht, hh, hl, hc, Nat.zero_le (8 * u ^ 2 * e)]

/-- Up to `4 ^ 10` input bits, the degree `3 * m` of the split construction fits
the tenth-power degree bound. -/
theorem split_fits_pow_ten {m : ℕ} (hm : m ≤ 4 ^ 10) : (3 * m) ^ 10 ≤ 12 ^ 10 * m ^ 9 := by
  calc
    (3 * m) ^ 10 = (3 ^ 10 * m ^ 9) * m := by ring
    _ ≤ (3 ^ 10 * m ^ 9) * 4 ^ 10 := Nat.mul_le_mul_left _ hm
    _ = 12 ^ 10 * m ^ 9 := by ring

/-- The random-cut estimate for shifted operand bits gives a wire bound in terms of
maximum degree `D`. -/
theorem random_cut_general_wire_bound {m W D : ℕ} (hD : 1 ≤ D)
    (hpairs : 2 * (D - 1) ≤ m) (hw : 4 * m ≤ W)
    (hcut : 2 * (m - 2 * (D - 1)) ≤ 8 * (W - 4 * m)) :
    4 * W + 2 * D ≥ 17 * m + 2 := by omega

/-! ## Signed weights, block products, and relative-error intervals -/

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Weight of the matching that assigns row `p i` to column `i`. -/
def permWeight (A : Matrix I I ℤ) (p : Perm I) : ℤ := ∏ i, A (p i) i

/-- The integer permanent is the sum of the matching weights. -/
def matrixPerm (A : Matrix I I ℤ) : ℤ := ∑ p : Perm I, permWeight A p

/-- Total weight of the positive matching terms. -/
def permPlus (A : Matrix I I ℤ) : ℤ := ∑ p : Perm I, max (permWeight A p) 0

/-- Total magnitude of the negative matching terms. -/
def permMinus (A : Matrix I I ℤ) : ℤ := ∑ p : Perm I, max (-(permWeight A p)) 0

/-- Entrywise absolute value of an integer matrix. -/
def matrixMag (A : Matrix I J ℤ) : Matrix I J ℤ := fun i j => |A i j|

/-- Ratio of the unsigned matching mass to the absolute signed permanent,
using rational division (hence zero when the denominator vanishes). -/
def signBlowupRatio (A : Matrix I I ℤ) : ℚ :=
  (matrixPerm (matrixMag A) : ℚ) / |(matrixPerm A : ℚ)|

/-- The signed permanent subtracts the negative mass, and the unsigned permanent adds it. -/
theorem perm_pos_neg_decomp (A : Matrix I I ℤ) :
    matrixPerm A = permPlus A - permMinus A ∧
      matrixPerm (matrixMag A) = permPlus A + permMinus A := by
  constructor
  · unfold matrixPerm permPlus permMinus
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by omega
  · unfold matrixPerm permPlus permMinus
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    have h : permWeight (matrixMag A) p = |permWeight A p| := (Finset.abs_prod _ _).symm
    rw [h, abs_eq_max_neg]
    omega

/-- Rational relative-error intervals for background `B` and signal `B + d` separate
when the gap exceeds the combined error. -/
theorem fpras_background_separation_rat (B d e : ℚ) (h : e * (2 * B + d) < d) :
    (1 + e) * B < (1 - e) * (B + d) := by linarith only [h]

/-- Real relative-error intervals for background `B` and signal `B + d` separate
when the gap exceeds the combined error. -/
theorem fpras_background_separation_real (B d e : ℝ) (h : e * (2 * B + d) < d) :
    (1 + e) * B < (1 - e) * (B + d) := by linarith only [h]

/-- The permanent of a block diagonal matrix factors over its two diagonal blocks. -/
theorem perm_fromBlocks_diag (A : Matrix I I ℤ) (D : Matrix J J ℤ) :
    matrixPerm (Matrix.fromBlocks A 0 0 D) = matrixPerm A * matrixPerm D := by
  classical
  unfold matrixPerm permWeight
  let f : Perm I × Perm J → Perm (I ⊕ J) := fun p => p.1.sumCongr p.2
  have hf : Function.Injective f := Perm.sumCongrHom_injective
  rw [sum_mul_sum, ← sum_product', univ_product_univ]
  let weight (p : Perm (I ⊕ J)) := ∏ i, (Matrix.fromBlocks A 0 0 D) (p i) i
  change ∑ p, weight p = _
  calc
    _ = ∑ p ∈ univ.image f, weight p := by
      symm
      apply sum_subset (subset_univ _)
      intro p _ hp
      by_contra hn
      have hm : Set.MapsTo p (Set.range Sum.inl) (Set.range Sum.inl) := by
        rintro _ ⟨i, rfl⟩
        cases he : p (Sum.inl i) with
        | inl k => exact ⟨k, rfl⟩
        | inr k => exact (hn (prod_eq_zero (mem_univ (Sum.inl i)) (by simp [he]))).elim
      obtain ⟨a, ha⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
      exact hp (mem_image.mpr ⟨a, mem_univ _, ha⟩)
    _ = _ := by
      rw [sum_image hf.injOn]
      apply sum_congr rfl
      intro p _
      simp [weight, f, Fintype.prod_sum_type]

/-- The unsigned matching mass factors over diagonal blocks. -/
theorem perm_mag_fromBlocks_diag (A : Matrix I I ℤ) (D : Matrix J J ℤ) :
    matrixPerm (matrixMag (Matrix.fromBlocks A 0 0 D)) =
      matrixPerm (matrixMag A) * matrixPerm (matrixMag D) := by
  have h : matrixMag (Matrix.fromBlocks A 0 0 D) =
      Matrix.fromBlocks (matrixMag A) 0 0 (matrixMag D) := by
    ext i j
    cases i <;> cases j <;> simp [matrixMag]
  rw [h, perm_fromBlocks_diag]

/-- The sign blowup ratio multiplies under block diagonal composition. -/
theorem sign_blowup_fromBlocks_diag (A : Matrix I I ℤ) (D : Matrix J J ℤ) :
    signBlowupRatio (Matrix.fromBlocks A 0 0 D) = signBlowupRatio A * signBlowupRatio D := by
  simp only [signBlowupRatio, perm_mag_fromBlocks_diag, perm_fromBlocks_diag, Int.cast_mul,
    abs_mul, div_mul_div_comm]

/-- Summing disjoint witness masses gives a factor of three per inactive gadget. -/
theorem inactive_gadget_mass_lower {W : Type*} [Fintype W] (T : W → ℤ) (g h : ℕ) (Z : ℤ)
    (localMass : ∀ w, (3 : ℤ) ^ (g - h) ≤ T w) (distinctMass : ∑ w, T w ≤ Z) :
    (Fintype.card W : ℤ) * 3 ^ (g - h) ≤ Z := by
  calc
    _ = ∑ _w : W, (3 : ℤ) ^ (g - h) := by simp
    _ ≤ ∑ w, T w := sum_le_sum fun w _ => localMass w
    _ ≤ Z := distinctMass

/-! ## Two-port obstruction in characteristic two -/

/-- Modulo two every permutation sign equals one, so the permanent reduces to the determinant. -/
theorem perm_eq_det_zmod_two (A : Matrix I I ℤ) :
    (matrixPerm A : ZMod 2) = (A.map (fun x : ℤ => (x : ZMod 2))).det := by
  simp only [matrixPerm, permWeight, Int.cast_sum, Int.cast_prod, Matrix.det_apply',
    Matrix.map_apply]
  apply sum_congr rfl
  intro p _
  rcases Int.units_eq_one_or (Perm.sign p) with h | h <;> rw [h] <;> simp

/-- Retain port row `i`, port column `j`, and every interior row and column of `D`. -/
def borderMatrix {R : Type*} (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) I R)
    (C : Matrix I (Fin 2) R) (D : Matrix I I R) (i j : Fin 2) : Matrix (Unit ⊕ I) (Unit ⊕ I) R :=
  Matrix.fromBlocks (A.submatrix (fun _ => i) (fun _ => j)) (B.submatrix (fun _ => i) id)
    (C.submatrix id (fun _ => j)) D

/-- Vanishing of the four single-port bordered determinants forces the product of the full
and interior determinants to vanish over the field of two elements. -/
theorem det_two_port_obstruction_zmod_two (A : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (B : Matrix (Fin 2) I (ZMod 2)) (C : Matrix I (Fin 2) (ZMod 2)) (D : Matrix I I (ZMod 2))
    (h : ∀ i j, (borderMatrix A B C D i j).det = 0) :
    (Matrix.fromBlocks A B C D).det * D.det = 0 := by
  by_cases hd : D.det = 0
  · simp [hd]
  · let _ : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hd)
    have hz : A - B * ⅟D * C = 0 := by
      ext i j
      have hij := h i j
      rw [borderMatrix, Matrix.det_fromBlocks₂₂, Matrix.det_eq_elem_of_subsingleton _ ()] at hij
      exact (mul_eq_zero.mp hij).resolve_left hd
    rw [Matrix.det_fromBlocks₂₂, hz, Matrix.det_zero]
    simp

/-- In every finite interior dimension, four even single-port permanents force the product
of the full and interior permanents to be even. -/
theorem desnanot_jacobi_mod_two_gadget (A : Matrix (Fin 2) (Fin 2) ℤ) (B : Matrix (Fin 2) I ℤ)
    (C : Matrix I (Fin 2) ℤ) (D : Matrix I I ℤ)
    (h : ∀ i j, (matrixPerm (borderMatrix A B C D i j) : ZMod 2) = 0) :
    (2 : ℤ) ∣ matrixPerm (Matrix.fromBlocks A B C D) * matrixPerm D := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [Int.cast_mul, perm_eq_det_zmod_two, perm_eq_det_zmod_two, Matrix.fromBlocks_map]
  apply det_two_port_obstruction_zmod_two
  intro i j
  have hij := h i j
  rw [perm_eq_det_zmod_two, borderMatrix, Matrix.fromBlocks_map] at hij
  exact hij

/-! ## The three-by-three core and residue precision -/

/-- First-column Laplace expansion of the permanent, skipping zero entries. Swapping the
chosen row with row zero puts the remaining rows in bijection with `Fin n`. -/
def permLaplace : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, A => ∑ i : Fin (n + 1), if A i 0 = 0 then 0 else
      A i 0 * permLaplace n (fun r c => A (Equiv.swap 0 i r.succ) c.succ)

private theorem skip_zero_mul (x y : ℤ) : (if x = 0 then 0 else x * y) = x * y := by
  split_ifs with h
  · rw [h, zero_mul]
  · rfl

private theorem matrix_perm_eq_perm_laplace (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixPerm A = permLaplace n A := by
  induction n with
  | zero => simp [matrixPerm, permWeight, permLaplace]
  | succ n ih =>
    unfold matrixPerm permWeight
    rw [Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
    simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product, permLaplace,
      skip_zero_mul]
    apply sum_congr rfl
    intro i _
    simp only [Fin.prod_univ_succ, Perm.decomposeFin_symm_apply_zero,
      Perm.decomposeFin_symm_apply_succ, ← Finset.mul_sum]
    exact congrArg (fun t : ℤ => A i 0 * t)
      (ih (fun r c => A (Equiv.swap 0 i r.succ) c.succ))

/-- Integer residue core obtained by replacing each negative entry of the signed core by
`P - 1`. -/
def coreModMatrix (P : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 1, P - 1; P - 1, P - 1, 1; 1, 1, 1]

/-- Signed three-by-three core of Lemma 3.4, with its three negative entries equal to `-1`. -/
def coreBaseMatrix : Matrix (Fin 3) (Fin 3) ℤ := coreModMatrix 0

/-- The six matching weights of the residue core sum to an exact quadratic in `P`. -/
theorem core_mod_perm_poly (P : ℤ) : matrixPerm (coreModMatrix P) = 2 * (P ^ 2 - P + 1) := by
  rw [matrix_perm_eq_perm_laplace]
  simp only [permLaplace, skip_zero_mul]
  simp [Fin.sum_univ_succ, Equiv.swap_apply_def, coreModMatrix]
  ring

/-- The core has signed permanent two and unsigned permanent six, giving a ratio of three. -/
theorem core_base_exact :
    matrixPerm coreBaseMatrix = 2 ∧ matrixPerm (matrixMag coreBaseMatrix) = 6 := by
  rw [matrix_perm_eq_perm_laplace, matrix_perm_eq_perm_laplace]
  decide

/-- For moduli at least three, the closed residue core weighs at least `P / 2` times
its unsigned weight of six. -/
theorem residue_exceeds_abs_core {P : ℤ} (hP : 3 ≤ P) : 3 * P ≤ 2 * (P ^ 2 - P + 1) := by
  nlinarith only [mul_nonneg (show 0 ≤ 2 * P - 1 by omega) (show 0 ≤ P - 2 by omega)]

/-- At or above the precision threshold, the relative-error intervals for two consecutive
nonnegative counts overlap. -/
theorem fpras_residue_overlap {Z e : ℝ} (_hZ : 0 ≤ Z) (_he : 0 ≤ e) (h : 1 ≤ e * (2 * Z + 1)) :
    (1 - e) * (Z + 1) ≤ (1 + e) * Z := by linarith only [h]

#print axioms modular_window_eq
#print axioms prefix_window_bound
#print axioms multiple_lcm_dvd_abs_sub
#print axioms modular_capacity_necessary
#print axioms three_streams_ten_m_lower
#print axioms two_ends_sub_ten_saving
#print axioms split_fits_pow_ten
#print axioms random_cut_general_wire_bound
#print axioms perm_pos_neg_decomp
#print axioms fpras_background_separation_rat
#print axioms fpras_background_separation_real
#print axioms perm_fromBlocks_diag
#print axioms perm_mag_fromBlocks_diag
#print axioms sign_blowup_fromBlocks_diag
#print axioms inactive_gadget_mass_lower
#print axioms perm_eq_det_zmod_two
#print axioms det_two_port_obstruction_zmod_two
#print axioms desnanot_jacobi_mod_two_gadget
#print axioms core_mod_perm_poly
#print axioms core_base_exact
#print axioms residue_exceeds_abs_core
#print axioms fpras_residue_overlap

end ShorResearch.SubTenWireAndPermanentSignBarriers
