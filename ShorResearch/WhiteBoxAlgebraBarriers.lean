import ShorResearch.ReadoutPhaseTransition
import ShorResearch.ReadoutLowerBounds
import ShorResearch.QuadraticChirp
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Totient
import Batteries.Tactic.OpenPrivate

/-!
# Algebraic barriers and finite Fourier readout

The character calculations use the positive additive character on the residue ring
and the negative Fourier phase on the readout grid. The digit-split moment needs
a nontrivial residue ring: at modulus one even zero is a unit.
-/

namespace ShorResearch.WhiteBoxAlgebraBarriers

open Finset Polynomial ShorResearch.ScatteredReadout ShorResearch.ReadoutPhaseTransition
open ShorResearch.ReadoutLowerBounds (distToInt distToInt_le)

/-- The positive additive character at the integer frequency numerator `t`. -/
noncomputable def addChar (N : ℕ) (t : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (N : ℂ))

/-- The normalized hybrid Korobov sum at character index `c` and readout bin `y`. -/
noncomputable def korobovSum (N Q : ℕ) (a : (ZMod N)ˣ) (c y : ℕ) : ℂ :=
  (Q : ℂ)⁻¹ * ∑ x ∈ range Q, addChar N ((c : ℤ) * (((a ^ x : (ZMod N)ˣ) : ZMod N).val : ℤ)) *
    Complex.exp (-2 * Real.pi * Complex.I * ((x * y : ℕ) : ℂ) / (Q : ℂ))

/-- The same character as an additive homomorphism on the residue ring. -/
private noncomputable def residueChar (N : ℕ) [NeZero N] : AddChar (ZMod N) ℂ :=
  AddChar.zmodChar N (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one

private theorem residueChar_nat {N : ℕ} [NeZero N] (n : ℕ) :
    residueChar N n = addChar N n := by
  rw [residueChar, AddChar.zmodChar_apply', ← Complex.exp_nat_mul]
  unfold addChar
  congr 1
  push_cast
  ring

private theorem residueChar_val {N : ℕ} [NeZero N] (z : ZMod N) :
    addChar N z.val = residueChar N z := by
  rw [← residueChar_nat, ZMod.natCast_zmod_val]

private theorem residueChar_scaled {N : ℕ} [NeZero N] (c : ℕ) (z : ZMod N) :
    addChar N ((c : ℤ) * z.val) = residueChar N ((c : ZMod N) * z) := by
  rw [← Nat.cast_mul, ← residueChar_nat, Nat.cast_mul, ZMod.natCast_zmod_val]

private theorem residueChar_primitive (N : ℕ) [NeZero N] : (residueChar N).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root N (Complex.isPrimitiveRoot_exp N (NeZero.ne N))

private theorem residueChar_conj {N : ℕ} [NeZero N] (z : ZMod N) :
    starRingEnd ℂ (residueChar N z) = residueChar N (-z) := by
  rw [AddChar.starComp_apply (by rw [ringChar.eq (ZMod N) N]; exact Nat.pos_of_ne_zero (NeZero.ne N))]
  rfl

private theorem sum_residues {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    ∑ c ∈ range N, f c = ∑ z, f z := by
  rw [← Fin.sum_univ_eq_sum_range (fun c : ℕ => f c)]
  exact Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun i => by
    congr 1
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem char_orthogonal {N : ℕ} [NeZero N] (z : ZMod N) :
    ∑ c ∈ range N, residueChar N ((c : ZMod N) * z) = if z = 0 then (N : ℂ) else 0 := by
  rw [sum_residues (fun c => residueChar N (c*z)), AddChar.sum_mulShift _ (residueChar_primitive N),
    ZMod.card]
  split <;> simp

private theorem normSq_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, f i * starRingEnd ℂ (f j) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
  simp only [mul_sum]

/-- Averaging the hybrid character energies exactly recovers the Shor bin probability. -/
theorem shorProb_eq_avg_korobov_normSq {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (a : (ZMod N)ˣ) (y : ℕ) :
    shorProb a Q y = (N : ℝ)⁻¹ * ∑ c ∈ range N, ‖korobovSum N Q a c y‖ ^ 2 := by
  let : NeZero N := ⟨hN.ne'⟩
  let z (x : ℕ) : ZMod N := ↑(a ^ x)
  let w (x : ℕ) := Complex.exp (-2 * Real.pi * Complex.I * ((x * y : ℕ) : ℂ) / (Q : ℂ))
  let term (c x : ℕ) := residueChar N ((c : ZMod N) * z x) * w x
  have hexp (c : ℕ) : korobovSum N Q a c y = (Q : ℂ)⁻¹ * ∑ x ∈ range Q, term c x := by
    simp only [korobovSum, residueChar_scaled, term, z, w]
  have hterm (c i j : ℕ) : term c i * starRingEnd ℂ (term c j) =
      residueChar N ((c : ZMod N)*(z i-z j)) * (w i * starRingEnd ℂ (w j)) := by
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    simp only [term, map_mul, residueChar_conj]
    ring
  have kernel (i j : ℕ) : w i * starRingEnd ℂ (w j) =
      Complex.exp (2 * Real.pi * Complex.I * (((y : ℤ) * ((j : ℤ) - i) : ℤ) : ℂ) / Q) := by
    dsimp [w]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast]
    push_cast
    ring
  have energy : ∑ c ∈ range N, ((‖∑ x ∈ range Q, term c x‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ) * ∑ j ∈ range Q, ∑ i ∈ range Q,
        if a ^ j = a ^ i then w i * starRingEnd ℂ (w j) else 0 := by
    simp_rw [normSq_sum, hterm]
    rw [sum_comm]
    simp_rw [sum_comm (s := range N) (t := range Q), ← sum_mul, char_orthogonal]
    rw [sum_comm]
    simp only [mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    by_cases h : a ^ j = a ^ i
    · have hz : z j = z i := congrArg Units.val h
      simp [hz,h]
    · have hz : z i ≠ z j := fun he => h (Units.ext he.symm)
      simp [h, sub_ne_zero.mpr hz]
  have hre := congrArg Complex.re energy
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.natCast_re, Complex.mul_re,
    Complex.natCast_im, zero_mul, sub_zero, kernel] at hre
  unfold shorProb
  simp only [hexp, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum]
  simp only [Complex.re_sum]
  rw [hre]
  field_simp

/-- The character matrix for a rectangular split of the residue product. -/
noncomputable def digitSplitMatrix {N B T : ℕ} (u : Fin B → ZMod N) (v : Fin T → ZMod N)
    (c : ℕ) : Matrix (Fin B) (Fin T) ℂ :=
  fun i t => addChar N ((c : ℤ) * ((u i * v t).val : ℤ))

/-- The row Gram matrix of the digit-split character matrix. -/
noncomputable def digitSplitGram {N B T : ℕ} (u : Fin B → ZMod N) (v : Fin T → ZMod N)
    (c : ℕ) : Matrix (Fin B) (Fin B) ℂ :=
  digitSplitMatrix u v c * (digitSplitMatrix u v c).conjTranspose

/-- Averaging the squared Gram trace counts the two diagonals of the index rectangle,
with their intersection counted once. The unit-difference test requires `1 < N`. -/
theorem korobov_digitSplit_fourth_moment {N B T : ℕ} (hN : 1 < N)
    (u : Fin B → ZMod N) (v : Fin T → ZMod N)
    (hu : ∀ i j, i ≠ j → IsUnit (u i-u j)) (hv : ∀ s t, s ≠ t → IsUnit (v s-v t)) :
    (N : ℂ)⁻¹ * ∑ c ∈ range N, Matrix.trace (digitSplitGram u v c * digitSplitGram u v c) =
      (B : ℂ) * T * (B + T - 1) := by
  let : NeZero N := ⟨by omega⟩
  let : Fact (1 < N) := ⟨hN⟩
  let M := digitSplitMatrix u v
  let δ (i j : Fin B) (s t : Fin T) := (u i-u j)*(v s-v t)
  have box (c : ℕ) (i j : Fin B) (s t : Fin T) :
      M c i s * star (M c j s) * (M c j t * star (M c i t)) =
        residueChar N ((c : ZMod N)*δ i j s t) := by
    change _ * starRingEnd ℂ _ * (_ * starRingEnd ℂ _) = _
    simp only [M, digitSplitMatrix, residueChar_scaled, residueChar_conj,
      ← AddChar.map_add_eq_mul]
    congr 1
    dsimp [δ]
    ring
  have tr (c : ℕ) : Matrix.trace (digitSplitGram u v c * digitSplitGram u v c) =
      ∑ i, ∑ j, ∑ s, ∑ t, residueChar N ((c : ZMod N)*δ i j s t) := by
    simp only [Matrix.trace, Matrix.diag_apply, digitSplitGram, Matrix.mul_apply,
      Matrix.conjTranspose_apply, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => box c i j s t
  have diag (i j : Fin B) (s t : Fin T) :
      (if δ i j s t = 0 then (N : ℂ) else 0) =
        (if i = j then (N : ℂ) else 0) + (if s = t then (N : ℂ) else 0) -
        (if i = j then (if s = t then (N : ℂ) else 0) else 0) := by
    by_cases hij : i = j <;> by_cases hst : s = t
    · simp [δ,hij,hst]
    · simp [δ,hij,hst]
    · simp [δ,hij,hst]
    · simp [show δ i j s t ≠ 0 from ((hu i j hij).mul (hv s t hst)).ne_zero, hij,hst]
  simp_rw [tr, sum_comm (s := range N) (t := univ), char_orthogonal, diag]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, sum_ite_eq, mem_univ, ite_true]
  simp only [sum_ite_irrel, sum_ite_eq, mem_univ, ite_true, sum_const_zero, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast (show N ≠ 0 by omega)]
  ring

/-- Cauchy–Schwarz bounds the energy retained by any `R` singular directions. -/
theorem singular_values_approx_rank_ge {r R : ℕ} (σ : Fin r → ℝ) (S : Finset (Fin r))
    {E M4 η : ℝ} (_hσ : ∀ i, 0 ≤ σ i) (_hE : ∑ i, σ i ^ 2 = E) (hpos : 0 < E)
    (hfour : ∑ i, σ i ^ 4 ≤ M4) (hcard : S.card = R) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hkeep : (1 - η ^ 2) * E ≤ ∑ i ∈ S, σ i ^ 2) :
    (1 - η ^ 2) ^ 2 * E ^ 2 ≤ (R : ℝ) * M4 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => σ i ^ 2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hcard,
    ← pow_mul] at h
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg (by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη')]) hpos.le)
    hkeep 2).trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => by exact show 0 ≤ σ i ^ 4 by positivity)).trans hfour) (Nat.cast_nonneg _)

/-- The normalized Fourier transform of the complete quadratic phase. -/
noncomputable def quadPhaseFourier (N : ℕ) (c h : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ z ∈ range N, addChar N ((c * (z : ZMod N)^2 + h * z).val : ℤ)

/-- An odd modulus and a unit quadratic coefficient give equal energy at every frequency. -/
theorem quadPhase_fourier_flat_spectrum {N : ℕ} (hN : 0 < N) (hodd : Odd N)
    (c h : ZMod N) (hc : IsUnit c) : ‖quadPhaseFourier N c h‖ ^ 2 = (N : ℝ)⁻¹ := by
  let : NeZero N := ⟨hN.ne'⟩
  let ψ := residueChar N
  have htwo : IsUnit (2 : ZMod N) := by
    simpa using (ZMod.isUnit_iff_coprime 2 N).2 hodd.coprime_two_left
  have ker (t : ZMod N) : 2*c*t = 0 ↔ t = 0 := by
    simpa using (htwo.mul hc).mul_right_inj (b := t) (c := 0)
  have prod := quadraticChirp_product ψ c h (residueChar_primitive N)
  simp only [ker, sum_ite_eq', mem_univ, ite_true, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, AddChar.map_zero_eq_one, mul_one, ZMod.card] at prod
  have conj : starRingEnd ℂ (quadraticChirp ψ c h) = quadraticChirp ψ (-c) (-h) := by
    unfold quadraticChirp
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [show starRingEnd ℂ (ψ _) = ψ (-_) from residueChar_conj _]
    congr 1
    ring
  rw [← conj, Complex.mul_conj, ← Complex.sq_norm] at prod
  have hn : ‖quadraticChirp ψ c h‖ ^ 2 = N := by exact_mod_cast prod
  unfold quadPhaseFourier
  simp_rw [residueChar_val]
  rw [sum_residues (fun z => ψ (c*z^2+h*z)), ← quadraticChirp, norm_mul, mul_pow, hn,
    norm_inv, Complex.norm_natCast]
  field_simp


/-- The iterated forward difference of a sequence, based at `x`. -/
def fwdDiff {R : Type*} [AddCommGroup R] : ℕ → (ℕ → R) → ℕ → R
  | 0, f, x => f x
  | d + 1, f, x => fwdDiff d f (x + 1) - fwdDiff d f x

private theorem diff_step {R : Type*} [AddCommGroup R] (d : ℕ) (f : ℕ → R) (x : ℕ) :
    fwdDiff (d + 1) f x = fwdDiff d (fun n => f (n + 1) - f n) x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => exact congrArg₂ (· - ·) (ih (x+1)) (ih x)

private theorem diff_congr {R : Type*} [AddCommGroup R] {f g : ℕ → R} (d x : ℕ)
    (h : ∀ n, x ≤ n → n ≤ x+d → f n = g n) : fwdDiff d f x = fwdDiff d g x := by
  induction d generalizing x with
  | zero => exact h x le_rfl le_rfl
  | succ d ih =>
    exact congrArg₂ (· - ·) (ih (x+1) fun n hn hn' => h n (by omega) (by omega))
      (ih x fun n hn hn' => h n hn (by omega))

/-- Geometric sequences are eigenfunctions of the forward difference. -/
theorem fwdDiff_pow_eq {R : Type*} [CommRing R] (a : R) (d x₀ : ℕ) :
    fwdDiff d (fun x => a ^ x) x₀ = a ^ x₀ * (a-1)^d := by
  induction d generalizing x₀ with
  | zero => simp [fwdDiff]
  | succ d ih => simp only [fwdDiff, ih, pow_succ]; ring

private theorem diff_zero {R : Type*} [AddCommGroup R] (d x : ℕ) :
    fwdDiff d (fun _ => (0 : R)) x = 0 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp [fwdDiff, ih]

/-- A polynomial of degree below the difference order has vanishing forward difference. -/
theorem fwdDiff_poly_eq_zero {R : Type*} [CommRing R] (P : Polynomial R) (d x₀ : ℕ)
    (hP : P.natDegree < d ∨ P = 0) : fwdDiff d (fun x => P.eval (x : R)) x₀ = 0 := by
  induction d generalizing P with
  | zero =>
    have hp := hP.resolve_left (Nat.not_lt_zero _)
    simp [hp, fwdDiff]
  | succ d ih =>
    by_cases hz : P = 0
    · simpa [hz] using (diff_zero (R := R) (d+1) x₀)
    let Q := taylor 1 P - P
    have he (n : ℕ) : P.eval ((n+1 : ℕ) : R) - P.eval (n : R) = Q.eval (n : R) := by
      simp [Q, taylor_eval]
    rw [diff_step]
    simp_rw [he]
    apply ih
    by_cases hQ : Q = 0
    · exact Or.inr hQ
    have hd : Q.degree < P.degree :=
      degree_sub_lt_right (degree_taylor P 1) hz (leadingCoeff_taylor ..)
    rw [degree_eq_natDegree hQ, degree_eq_natDegree hz, Nat.cast_lt] at hd
    exact Or.inl (by have := hP.resolve_right hz; omega)

/-- Agreement on `d + 2` consecutive inputs forces polynomial degree greater than `d`. -/
theorem no_low_deg_poly_interp_pow {K : Type*} [Field K] (a : K) (_ha : a ≠ 0)
    (ha₁ : a ≠ 1) (P : Polynomial K) (d : ℕ)
    (h : ∀ x ≤ d+1, P.eval (x : K) = a ^ x) : d < P.natDegree := by
  by_contra! hd
  have he := diff_congr (f := fun x => P.eval (x : K)) (g := fun x => a ^ x) (d+1) 0
    (fun n _ hn => h n (by omega))
  rw [fwdDiff_poly_eq_zero P _ _ (Or.inl (by omega)), fwdDiff_pow_eq, pow_zero, one_mul] at he
  exact pow_ne_zero _ (sub_ne_zero.mpr ha₁) he.symm

private theorem twisted_diff {K : Type*} [Field K] {a : K} (ha : a ≠ 1)
    (d : ℕ) (P : Polynomial K) (hp : P ≠ 0) :
    ∃ Q : Polynomial K, Q ≠ 0 ∧ Q.natDegree ≤ P.natDegree ∧ ∀ x : ℕ,
      fwdDiff d (fun n => a^n * P.eval (n : K)) x = a^x * Q.eval (x : K) := by
  induction d generalizing P with
  | zero => exact ⟨P, hp, le_rfl, fun _ => rfl⟩
  | succ d ih =>
    let T := C a * taylor 1 P - P
    have hcoeff : T.coeff P.natDegree = (a-1)*P.leadingCoeff := by
      simp [T, coeff_C_mul, sub_mul]
    have ht : T ≠ 0 := by
      intro h
      rw [h, coeff_zero] at hcoeff
      exact mul_ne_zero (sub_ne_zero.mpr ha) (leadingCoeff_ne_zero.mpr hp) hcoeff.symm
    have hdeg : T.natDegree ≤ P.natDegree := (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans_eq (natDegree_taylor ..)) le_rfl)
    obtain ⟨Q,hQ,hQdeg,h⟩ := ih T ht
    refine ⟨Q,hQ,hQdeg.trans hdeg,fun x => ?_⟩
    rw [diff_step, ← h]
    apply diff_congr
    intro n _ _
    simp [T, taylor_eval, pow_succ]
    ring

/-- A denominator of degree below the characteristic cannot interpolate the exponential
with a numerator of degree at most `u` on `u + v + 2` consecutive inputs. -/
theorem no_low_deg_rational_interp_pow {K : Type*} [Field K] {p : ℕ}
    [CharP K p] (a : K) (ha : a ≠ 0) (ha₁ : a ≠ 1) (C D : Polynomial K) (hD : D ≠ 0)
    {u v : ℕ} (hu : C.natDegree ≤ u) (hv : D.natDegree ≤ v) (hp : v < p)
    (h : ∀ x < u+v+2, a^x * D.eval (x : K) = C.eval (x : K)) : False := by
  obtain ⟨Q,hQ,hdeg,he⟩ := twisted_diff ha₁ (u+1) D hD
  apply hQ
  apply Q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := fun i : Fin (v+1) => (i.val : K))
  · intro i j hij
    exact Fin.ext (((CharP.natCast_eq_natCast K p).mp hij).eq_of_lt_of_lt
      (by have := i.isLt; omega) (by have := j.isLt; omega))
  · intro i
    have hi := i.isLt
    have ht := diff_congr (f := fun x => a^x * D.eval (x : K)) (g := fun x => C.eval (x : K))
      (u+1) i.val (fun n _ hn => h n (by omega))
    rw [he, fwdDiff_poly_eq_zero C _ _ (Or.inl (by omega))] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ ha)
  · simpa using Nat.lt_succ_of_le (hdeg.trans hv)

/-- Lift one coordinate to the nearest preimage indicated by the preceding observation. -/
noncomputable def regevDecodeStep (B : ℕ) (yPrev xCurr : ℝ) : ℝ :=
  (xCurr + (round ((B : ℝ) * yPrev - xCurr) : ℝ)) / (B : ℝ)

/-- Decode from the highest-power coordinate down to the base coordinate. -/
noncomputable def regevDecodeChain (B : ℕ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => y 0
  | k+1 => regevDecodeStep B (y (k+1)) (regevDecodeChain B y k)

private theorem decode_step_error {B : ℕ} (hB : 2 ≤ B) {x y θ e : ℝ}
    (hx : distToInt (x - B*θ) ≤ e) (hy : distToInt (y-θ) ≤ (4*(B : ℝ))⁻¹)
    (he : e ≤ (4*(B : ℝ))⁻¹) :
    distToInt (regevDecodeStep B y x - θ) ≤ e / B := by
  let n := round (x-B*θ)
  let m := round (y-θ)
  change |x-B*θ-(n : ℝ)| ≤ e at hx
  change |y-θ-(m : ℝ)| ≤ _ at hy
  have hb : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hbpos : (0 : ℝ) < B := by linarith
  have hquarter : (B : ℝ)*(4*(B : ℝ))⁻¹ = 1/4 := by field_simp
  have hsmall : (4*(B : ℝ))⁻¹ < 1/4 := by
    rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  have hround : round (B*y-x) = (B : ℤ)*m-n := by
    apply round_eq_iff.mpr
    constructor <;> push_cast
    · nlinarith [mul_le_mul_of_nonneg_left hy₁ hbpos.le]
    · nlinarith [mul_le_mul_of_nonneg_left hy₂ hbpos.le]
  refine (distToInt_le _ m).trans ?_
  unfold regevDecodeStep
  rw [hround]
  push_cast
  rw [show (x + (B*m-n))/B - θ - m = (x-B*θ-n)/B by field_simp; ring,
    abs_div, abs_of_pos hbpos]
  exact div_le_div_of_nonneg_right hx hbpos.le

/-- Each nearest-preimage step divides the propagated torus error by `B`. -/
theorem regev_dual_chain_decode {B r d j : ℕ} (hB : 2 ≤ B) (_hr : r ≠ 0) (y : ℕ → ℝ)
    (hy : ∀ k ≤ d, distToInt (y k - ((B^(d-k) : ℕ) : ℝ) * j / r) ≤ (4*(B : ℝ))⁻¹) :
    distToInt (regevDecodeChain B y d - (j : ℝ)/r) ≤ (4*(B : ℝ)^(d+1))⁻¹ := by
  let θ (k : ℕ) := (B : ℝ)^(d-k) * j / r
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hobs (k : ℕ) (hk : k ≤ d) : distToInt (y k-θ k) ≤ (4*(B : ℝ))⁻¹ := by
    simpa only [θ,Nat.cast_pow] using hy k hk
  have chain (k : ℕ) (hk : k ≤ d) :
      distToInt (regevDecodeChain B y k - θ k) ≤ (4*(B : ℝ)^(k+1))⁻¹ := by
    induction k with
    | zero => simpa [regevDecodeChain] using hobs 0 hk
    | succ k ih =>
      have hθ : θ k = B * θ (k+1) := by
        dsimp [θ]
        rw [show d-k = d-(k+1)+1 by omega, pow_succ]
        ring
      have hx := ih (by omega)
      rw [hθ] at hx
      have he : (4*(B : ℝ)^(k+1))⁻¹ ≤ (4*(B : ℝ))⁻¹ := by
        apply inv_anti₀ (by positivity)
        gcongr
        simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ k+1 by omega)
      refine (decode_step_error hB hx (hobs (k+1) hk) he).trans_eq ?_
      simp only [pow_succ (B : ℝ) (k+1), mul_inv_rev, div_eq_mul_inv]
      ring
  simpa [θ] using chain d le_rfl

/-- An approximation to the principal-character value at minus one recovers the totient
once its absolute error is strictly less than one twenty-fourth. -/
theorem totient_from_L_neg_one (N : ℕ) (v : ℝ)
    (h : |v - (-(Nat.totient N : ℝ) / 12)| < 1/24) :
    round (-12*v) = (Nat.totient N : ℤ) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  apply round_eq_iff.mpr
  constructor <;> push_cast <;> linarith

/-- A nonzero numerator leaves a prime factor or the entire prime product in the reduced
denominator. In the latter case the denominator determines the sum of the safe primes. -/
theorem safe_semiprime_factor_from_reduced_denom {p' q' p q r j D : ℕ}
    (hp : p = 2*p'+1) (hq : q = 2*q'+1) (hp' : p'.Prime) (hq' : q'.Prime)
    (_hpq : p' ≠ q') (hr : r = p'*q') (hj : 1 ≤ j) (hjr : j < r)
    (hD : D = r / Nat.gcd j r) :
    2*D+1 = p ∨ 2*D+1 = q ∨ (p+q = p*q+1-4*D ∧ p*q = p*q) := by
  have hd : D ∣ p'*q' := hr ▸ hD ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_right j r)
  have hne : D ≠ 1 := by
    intro h
    have he := Nat.div_mul_cancel (Nat.gcd_dvd_right j r)
    rw [← hD,h,one_mul] at he
    have hle := Nat.le_of_dvd (by omega : 0 < j) (Nat.gcd_dvd_left j r)
    omega
  obtain ⟨s,t,hs,ht,hst⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases (Nat.dvd_prime hp').mp hs with rfl | rfl <;>
    rcases (Nat.dvd_prime hq').mp ht with rfl | rfl
  · simp [hst] at hne
  · exact Or.inr (Or.inl (by simpa [hst] using hq.symm))
  · exact Or.inl (by simpa [hst] using hp.symm)
  · right; right
    refine ⟨?_, rfl⟩
    rw [hp,hq,hst]
    exact Nat.eq_sub_of_add_eq (by ring)


/-- Young's inequality for a finite difference convolution at conjugate exponents satisfying
`2 / p + 1 / q = 2`. -/
theorem return_convolution_young_general {p q : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (hpq : 2/p + 1/q = 2) (H U : Finset ℤ) (a b : ℤ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ u, 0 ≤ b u) (hd : ∀ i ∈ H, ∀ j ∈ H, i - j ∈ U) :
    (∑ i ∈ H, ∑ j ∈ H, a i * a j * b (i - j)) ≤
      (∑ i ∈ H, a i ^ p) ^ (2/p) *
      (∑ u ∈ U, b u ^ q) ^ (1/q) := by
  let s := p / (2-p)
  have hp₀ : 0 < p := by linarith
  have hs₀ : 0 < 2-p := by linarith
  have hconj : s.HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · exact (one_lt_div hs₀).mpr (by linarith)
    · dsimp [s]
      rw [inv_div, ← one_div q]
      have he : (2-p)/p = 2/p-1 := by field_simp
      linarith
  have hspos := hconj.pos
  have hqpos := hconj.symm.pos
  have hprod : (p-1)*q*2 = p := by
    field_simp at hpq
    linarith
  let A (i : ℤ) := a i ^ p
  let B (u : ℤ) := b u ^ q
  let X := ∑ i ∈ H, A i
  let Y := ∑ u ∈ U, B u
  let P := H ×ˢ H
  let f (ij : ℤ × ℤ) := (a ij.1 * a ij.2) ^ (2-p)
  let g (ij : ℤ × ℤ) := (a ij.1 * a ij.2) ^ (p-1) * b (ij.1-ij.2)
  have hA (i : ℤ) : 0 ≤ A i := Real.rpow_nonneg (ha _) _
  have hB (i : ℤ) : 0 ≤ B i := Real.rpow_nonneg (hb _) _
  have hX : 0 ≤ X := sum_nonneg fun i _ => hA i
  have hY : 0 ≤ Y := sum_nonneg fun i _ => hB i
  have hfg (ij : ℤ × ℤ) : f ij * g ij = a ij.1 * a ij.2 * b (ij.1-ij.2) := by
    dsimp only [f,g]
    rw [← mul_assoc, ← Real.rpow_add_of_nonneg (mul_nonneg (ha _) (ha _)) hs₀.le (by linarith : 0 ≤ p-1),
      show 2-p+(p-1) = 1 by ring, Real.rpow_one]
  have h₁ (ij : ℤ × ℤ) : (f ij)^s = A ij.1 * A ij.2 := by
    dsimp [f,A]
    rw [← Real.rpow_mul (mul_nonneg (ha _) (ha _)), show (2-p)*s = p by dsimp [s]; field_simp,
      Real.mul_rpow (ha _) (ha _)]
  have h₂ (ij : ℤ × ℤ) : (g ij)^q ≤ ((A ij.1 + A ij.2)/2) * B (ij.1-ij.2) := by
    dsimp only [g]
    rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg (ha _) (ha _)) _) (hb _),
      ← Real.rpow_mul (mul_nonneg (ha _) (ha _)), Real.mul_rpow (ha _) (ha _)]
    apply mul_le_mul_of_nonneg_right _ (hB _)
    have hs (i : ℤ) : (a i ^ ((p-1)*q))^2 = A i := by
      rw [← Real.rpow_mul_natCast (ha _)]
      rw [Nat.cast_ofNat, hprod]
    nlinarith [sq_nonneg (a ij.1 ^ ((p-1)*q) - a ij.2 ^ ((p-1)*q)), hs ij.1, hs ij.2]
  have htrans (φ : ℤ → ℤ) (hinj : Function.Injective φ) (hφ : ∀ i ∈ H, φ i ∈ U) :
      (∑ i ∈ H, B (φ i)) ≤ Y := by
    rw [← sum_image (f := B) (by exact hinj.injOn)]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hφ) (fun i _ _ => hB i)
  have hpair (flip : Bool) :
      (∑ i ∈ H, ∑ j ∈ H, A i * B (if flip then j-i else i-j)) ≤ X*Y := by
    rw [show X*Y = ∑ i ∈ H, A i * Y by rw [← sum_mul]]
    apply sum_le_sum
    intro i hi
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hA _)
    cases flip
    · exact htrans (fun j => i-j) (by intro x y h; dsimp at h; omega) (hd i hi)
    · exact htrans (fun j => j-i) (by intro x y h; dsimp at h; omega) (fun j hj => hd j hj i hi)
  have hf : (∑ ij ∈ P, f ij ^ s) = X*X := by
    simp only [h₁, P, X, sum_product, mul_sum, sum_mul]
    rw [sum_comm]
  have hg : (∑ ij ∈ P, g ij ^ q) ≤ X*Y := by
    refine (sum_le_sum (fun ij _ => h₂ ij)).trans ?_
    dsimp only [P]
    rw [sum_product]
    simp only [div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
    have he := hpair true
    simp only [ite_true] at he
    rw [sum_comm] at he
    have he' := hpair false
    simp only [Bool.false_eq_true, ↓reduceIte] at he'
    linarith
  have HH := Real.inner_le_Lp_mul_Lq_of_nonneg P (f := f) (g := g)
    (p := s) (q := q) hconj
    (fun ij _ => Real.rpow_nonneg (mul_nonneg (ha _) (ha _)) _)
    (fun ij _ => mul_nonneg (Real.rpow_nonneg (mul_nonneg (ha _) (ha _)) _) (hb _))
  rw [hf] at HH
  simp only [hfg, P, sum_product] at HH
  refine HH.trans ?_
  calc
    _ ≤ (X*X)^(1/s) * (X*Y)^(1/q) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (mul_nonneg hX hX) _)
      apply Real.rpow_le_rpow _ (by simpa only [P,sum_product] using hg) (by positivity)
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg (mul_nonneg (ha _) (ha _)) _) (hb _)) _
    _ = _ := by
      rw [Real.mul_rpow hX hX, Real.mul_rpow hX hY, ← mul_assoc,
        ← Real.rpow_add_of_nonneg hX (by positivity) (by positivity),
        ← Real.rpow_add_of_nonneg hX (by positivity) (by positivity)]
      have he : 1/s+1/s+1/q = 2/p := by
        have hh := hconj.one_div_add_one_div
        linarith
      rw [he]

open private window_mem returnCoeff wave bitAverage wave_sub norm_bitAverage norm_returnCoeff
  character_second_moment marginal_signed aSeq_nonneg bSeq_nonneg from ShorResearch.ReadoutPhaseTransition

/-- The signed-return cylinder bound at the exponents 32/27 and 16/5. -/
theorem cylinder_chiSq_le_return_convolution_32_27 {G : Type*} [Group G] [DecidableEq G]
    (a : G) (hr : 0 < orderOf a) {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m) :
    let r := orderOf a
    let H := (returnWindow (2 ^ m) r).erase 0
    let U := returnWindow (2 * 2 ^ m) r
    marginalChiSq m (shorProb a (2 ^ m)) F ≤
      (∑ h ∈ H, aSeq m r F h ^ 2) +
      (∑ h ∈ H, aSeq m r F h ^ (32 / 27 : ℝ)) ^ (27 / 16 : ℝ) *
      (∑ u ∈ U, bSeq m r F u ^ (16 / 5 : ℝ)) ^ (5 / 16 : ℝ) := by
  dsimp only
  let r := orderOf a
  let H := (returnWindow (2^m) r).erase 0
  let U := returnWindow (2*2^m) r
  let A := aSeq m r F
  let B := bSeq m r F
  let c := returnCoeff m r F
  let z (i : ℤ) := wave m (i*r)
  let p := shorProb a (2^m)
  let K (i j : ℤ) := ‖bitAverage F (z i * (starRingEnd ℂ) (z j))‖
  have hdiff {i j : ℤ} (hi : i ∈ H) (hj : j ∈ H) : i-j ∈ U := by
    obtain ⟨hi₁,hi₂⟩ := abs_lt.mp (mem_filter.mp (mem_erase.mp hi).2).2
    obtain ⟨hj₁,hj₂⟩ := abs_lt.mp (mem_filter.mp (mem_erase.mp hj).2).2
    apply window_mem hr
    rw [sub_mul, abs_lt]
    push_cast at *
    constructor <;> linarith
  have hK (i j : ℤ) : K i j = freqCosProd m (range m \ F) ((i-j)*r).natAbs := by
    have he : (range m \ (range m \ F)) = F := by
      ext x
      have hs : x ∈ F → x < m := fun hx => mem_range.mp (hF hx)
      simp only [mem_sdiff, mem_range]; tauto
    dsimp [K,z]
    rw [← wave_sub, ← sub_mul, ← norm_bitAverage, he]
  have hpair (i : ℤ) (hi : i ∈ H) (j : ℤ) (hj : j ∈ H) :
      ‖c i‖ * ‖c j‖ * K i j =
        (if j = i then A i ^ 2 else 0) + A i * A j * B (i-j) := by
    rw [show ‖c i‖ = A i from norm_returnCoeff F hi, show ‖c j‖ = A j from norm_returnCoeff F hj,
      hK]
    by_cases h : j = i
    · subst j
      simp [B, bSeq, freqCosProd, sq]
    · have hmem : i-j ∈ U.erase 0 := mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm h), hdiff hi hj⟩
      simp [h,B,bSeq,show i-j ∈ (returnWindow (2*2^m) r).erase 0 from hmem]
  have hgram := character_second_moment F H c z
  have he : (2:ℝ)^F.card * marginalChiSq m p F =
      ∑ V ∈ F.powerset, (∑ i ∈ H, c i * z i ^ (∑ j ∈ V, 2^j)).re^2 := by
    simp only [marginalChiSq, mul_sum]
    apply sum_congr rfl
    intro V hV
    rw [← marginal_signed a hr F hF (mem_powerset.mp hV)]
    dsimp only [p]
    rw [inv_pow]
    field_simp
  have hh : marginalChiSq m p F ≤ ∑ i ∈ H, ∑ j ∈ H, ‖c i‖ * ‖c j‖ * K i j :=
    (le_of_mul_le_mul_left (he.trans_le hgram) (by positivity : (0:ℝ) < 2^F.card))
  have hdiag : (∑ i ∈ H, ∑ j ∈ H, ‖c i‖ * ‖c j‖ * K i j) =
      (∑ i ∈ H, A i ^ 2) + ∑ i ∈ H, ∑ j ∈ H, A i * A j * B (i-j) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [sum_congr rfl (hpair i hi), sum_add_distrib, sum_ite_eq', ite_eq_left hi]
  rw [hdiag] at hh
  have young := return_convolution_young_general (p := 32/27) (q := 16/5)
    (by norm_num) (by norm_num) (by norm_num) H U A B (aSeq_nonneg m r F)
    (bSeq_nonneg m r F) (fun _ hi _ hj => hdiff hi hj)
  norm_num only [div_div_eq_mul_div, one_mul, one_div_div] at young
  convert hh.trans (add_le_add_right young _) using 2

private theorem shell_cos_zero {m k : ℕ} (hk : k < m) (n z : ℤ)
    (hn : n = 2^k*(2*z+1)) :
    |Real.cos (Real.pi * (n.natAbs : ℝ) / 2^(m-(m-(k+1))))| = 0 := by
  have hc : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [show m-(m-(k+1)) = k+1 by omega, hc,
    show Real.pi * |(n : ℝ)| / 2^(k+1) = |Real.pi * n / 2^(k+1)| by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2^(k+1))],
    Real.cos_abs, hn]
  push_cast
  rw [show Real.pi * (2^k*(2*(z : ℝ)+1))/2^(k+1) = Real.pi/2 + z*Real.pi by
    rw [pow_succ]; field_simp; ring, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero, abs_zero]

private theorem ordered_shell {m a b : ℕ} {F : Finset ℕ}
    (ha : 0 < a) (ham : a < 2^m) (hb : 0 < b)
    (hf : freqCosProd m F a ≠ 0) (hab : padicValNat 2 a < padicValNat 2 b) :
    freqCosProd m (range m \ F) (a+b) = 0 ∧
      freqCosProd m (range m \ F) ((a : ℤ)-b).natAbs = 0 := by
  obtain ⟨k,o,ho,hao⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have hk : k < m := by
    have hle : 2^k ≤ a := by
      rw [hao]
      exact Nat.le_mul_of_pos_right _ (by obtain ⟨w,hw⟩ := ho; omega)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hle.trans_lt ham)
  have hval : padicValNat 2 a = k := by
    rw [hao,padicValNat.mul (by positivity) (by obtain ⟨w,hw⟩ := ho; omega),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd ho.not_two_dvd_nat, add_zero]
  obtain ⟨v,hb'⟩ := (padicValNat_dvd_iff_le (p := 2) hb.ne').mpr (show k+1 ≤ _ by omega)
  obtain ⟨w,hw⟩ := ho
  have h₁ : (a : ℤ) = 2^k*(2*(w : ℤ)+1) := by exact_mod_cast (hao.trans (congrArg (2^k * ·) hw))
  have h₂ : (b : ℤ) = 2^k*2*(v : ℤ) := by exact_mod_cast (hb'.trans (by rw [pow_succ]))
  let j := m-(k+1)
  have hj : j ∈ range m := mem_range.mpr (by dsimp [j]; omega)
  have hjF : j ∈ F := by
    by_contra hn
    apply hf
    exact prod_eq_zero (mem_sdiff.mpr ⟨hj,hn⟩) (shell_cos_zero hk a w h₁)
  have hj' : j ∈ range m \ (range m \ F) :=
    mem_sdiff.mpr ⟨hj,fun h => (mem_sdiff.mp h).2 hjF⟩
  constructor
  · apply prod_eq_zero hj'
    apply shell_cos_zero hk ((a+b : ℕ) : ℤ) ((w : ℤ)+v)
    rw [Nat.cast_add, h₁, h₂]
    ring
  · apply prod_eq_zero hj'
    apply shell_cos_zero hk _ ((w : ℤ)-v)
    rw [h₁,h₂]
    ring

/-- Distinct surviving 2-adic shells force a complementary half-turn for both the
unwrapped sum and the absolute difference of the two frequencies. -/
theorem valuation_shell_orthogonality {m d₁ d₂ : ℕ} (F : Finset ℕ) (_hF : F ⊆ range m)
    (h₁ : 0 < d₁) (h₁m : d₁ < 2^m) (h₂ : 0 < d₂) (h₂m : d₂ < 2^m)
    (hf₁ : freqCosProd m F d₁ ≠ 0) (hf₂ : freqCosProd m F d₂ ≠ 0)
    (hne : padicValNat 2 d₁ ≠ padicValNat 2 d₂) :
    freqCosProd m (range m \ F) (d₁+d₂) = 0 ∧
      freqCosProd m (range m \ F) ((d₁ : ℤ)-d₂).natAbs = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered_shell h₁ h₁m h₂ hf₁ h
  · have hr := ordered_shell h₂ h₂m h₁ hf₂ h
    rwa [Nat.add_comm, ← Int.natAbs_neg ((d₂ : ℤ)-d₁), neg_sub] at hr

open private dirichletSum_add_int sum_range_mul_eq validRunsFrom_mem_bounds card_runsFinset
  from ShorResearch.ScatteredReadout
open private list_amgm from ShorResearch.ReadoutPhaseTransition

private theorem run_kernel_bound {m : ℕ} (bound : ℕ → ℝ) (hpos : ∀ t, 0 ≤ bound t)
    (hbound : ∀ t θ, (∑ h ∈ range (2^t),
      ‖dirichletSum (2^t) (((h : ℝ)+θ)/2^t)‖) ≤ (2 : ℝ)^t * bound t) :
    ∀ {lo : ℕ} (runs : List (ℕ × ℕ)), ValidRunsFrom lo m runs →
      (∑ d ∈ range (2 ^ m),
        (runs.map fun p => ‖dirichletSum (2 ^ p.2) ((d : ℝ) / (2 ^ (m - p.1) : ℝ))‖).prod) /
        (2 ^ m : ℝ) ≤
        (runs.map fun p => bound p.2).prod
  | _, [], _ => by
    simp
  | _, (u, t) :: rest, ⟨_, hutm, hrest⟩ => by
    let F : ℕ → ℝ := fun d =>
      (rest.map fun p => ‖dirichletSum (2 ^ p.2) ((d : ℝ) / (2 ^ (m - p.1) : ℝ))‖).prod
    have hF_nonneg : ∀ d, 0 ≤ F d := fun d =>
      List.prod_nonneg fun x hx => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
        exact norm_nonneg _
    let M : ℕ := m - u
    let s : ℕ := m - (u + t)
    have hs_eq : u + t + s = m := Nat.add_sub_of_le hutm
    have hM_eq : t + s = M := by omega
    have hF_per : ∀ a r : ℕ, F (a * 2 ^ s + r) = F r := by
      intro a r
      dsimp only [F]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hbound := validRunsFrom_mem_bounds hrest p hp
      have hle : m - p.1 ≤ s := by omega
      let c : ℕ := a * 2 ^ (s - (m - p.1))
      have hdiv : ((a * 2 ^ s + r : ℕ) : ℝ) / (2 ^ (m - p.1) : ℝ) =
          (r : ℝ) / (2 ^ (m - p.1) : ℝ) + ((c : ℤ) : ℝ) := by
        have hpow : (2 : ℝ) ^ s = (2 : ℝ) ^ (m - p.1) * (2 : ℝ) ^ (s - (m - p.1)) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        have hne : (2 : ℝ) ^ (m - p.1) ≠ 0 := by positivity
        dsimp only [c]
        push_cast
        rw [hpow]
        field_simp [hne]
        ring
      rw [hdiv, dirichletSum_add_int]
    have hD_per : ∀ q h r : ℕ,
        dirichletSum (2 ^ t) (((((q * 2 ^ t + h) * 2 ^ s + r : ℕ) : ℝ) / (2 ^ M : ℝ))) =
          dirichletSum (2 ^ t) (((h : ℝ) + (r : ℝ) / (2 ^ s : ℝ)) / (2 ^ t : ℝ)) := by
      intro q h r
      have hdiv :
          ((((q * 2 ^ t + h) * 2 ^ s + r : ℕ) : ℝ) / (2 ^ M : ℝ)) =
            (((h : ℝ) + (r : ℝ) / (2 ^ s : ℝ)) / (2 ^ t : ℝ)) + ((q : ℤ) : ℝ) := by
        have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ t * (2 : ℝ) ^ s := by
          rw [← pow_add, hM_eq]
        have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
        have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
        push_cast
        rw [hpow]
        field_simp [h2t, h2s]
        ring
      rw [hdiv, dirichletSum_add_int]
    have hpow_m : 2 ^ m = 2 ^ (u + t) * 2 ^ s := by
      rw [← pow_add, hs_eq]
    have hpow_ut : 2 ^ (u + t) = 2 ^ u * 2 ^ t := pow_add 2 u t
    have hF_avg :
        (∑ d ∈ range (2 ^ m), F d) = (2 ^ (u + t) : ℝ) * ∑ r ∈ range (2 ^ s), F r := by
      rw [hpow_m, sum_range_mul_eq]
      simp_rw [hF_per, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      norm_cast
    have hmain_sum :
        (∑ d ∈ range (2 ^ m),
          ‖dirichletSum (2 ^ t) ((d : ℝ) / (2 ^ M : ℝ))‖ * F d) ≤
          bound t * (∑ d ∈ range (2 ^ m), F d) := by
      conv_lhs => rw [hpow_m, sum_range_mul_eq]
      calc
        (∑ r ∈ range (2 ^ s), ∑ a ∈ range (2 ^ (u + t)),
            ‖dirichletSum (2 ^ t) (((a * 2 ^ s + r : ℕ) : ℝ) / (2 ^ M : ℝ))‖ * F (a * 2 ^ s + r))
          = ∑ r ∈ range (2 ^ s),
              (∑ h ∈ range (2 ^ t), ∑ q ∈ range (2 ^ u),
                ‖dirichletSum (2 ^ t) ((((q * 2 ^ t + h) * 2 ^ s + r : ℕ) : ℝ) / (2 ^ M : ℝ))‖) *
                F r := by
            apply Finset.sum_congr rfl
            intro r _
            simp_rw [hF_per, ← Finset.sum_mul]
            congr 1
            rw [hpow_ut, sum_range_mul_eq]
        _ = ∑ r ∈ range (2 ^ s),
              ((2 ^ u : ℝ) * ∑ h ∈ range (2 ^ t),
                ‖dirichletSum (2 ^ t) (((h : ℝ) + (r : ℝ) / (2 ^ s : ℝ)) / (2 ^ t : ℝ))‖) *
                F r := by
            apply Finset.sum_congr rfl
            intro r _
            congr 1
            simp_rw [hD_per, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
            norm_cast
        _ ≤ ∑ r ∈ range (2 ^ s),
              ((2 ^ u : ℝ) * ((2 ^ t : ℝ) * bound t)) * F r := by
            apply Finset.sum_le_sum
            intro r _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hbound t ((r : ℝ) / (2 ^ s : ℝ)))
                (by positivity))
              (hF_nonneg r)
        _ = bound t * ((2 ^ (u + t) : ℝ) * ∑ r ∈ range (2 ^ s), F r) := by
            rw [← Finset.mul_sum, pow_add]
            ring
        _ = bound t * (∑ d ∈ range (2 ^ m), F d) := by
            rw [hF_avg]
    have hih := run_kernel_bound bound hpos hbound rest hrest
    simp only [List.map_cons, List.prod_cons]
    calc
      (∑ d ∈ range (2 ^ m), ‖dirichletSum (2 ^ t) ((d : ℝ) / (2 ^ M : ℝ))‖ * F d) / (2 ^ m : ℝ)
        ≤ (bound t * (∑ d ∈ range (2 ^ m), F d)) / (2 ^ m : ℝ) :=
          div_le_div_of_nonneg_right hmain_sum (by positivity)
      _ = bound t * ((∑ d ∈ range (2 ^ m), F d) / (2 ^ m : ℝ)) := by ring
      _ ≤ bound t * (rest.map fun p => bound p.2).prod :=
          mul_le_mul_of_nonneg_left hih (hpos t)

/-- The Fourier ℓ¹ norm depends on the number of free runs and their total length,
with the sharp uniform Dirichlet-average slope. -/
theorem cylinder_fourier_l1_le_runs_sharp {m k t : ℕ} (fixed : Finset ℕ)
    (hfixed : fixed ⊆ range m) (hk : fixed.card = k) (val : ℕ → Bool)
    (runs : List (ℕ × ℕ)) (hvalid : ValidRunsFrom 0 m runs)
    (hcover : runsFinset runs = range m \ fixed) (hlen : runs.length = t) (ht : 1 ≤ t) :
    (∑ d ∈ range (2^m), ‖cylinderFourierCoeff m fixed val d‖) ≤
      (1 + (2 * Real.log 2 / Real.pi) * ((m-k : ℕ) : ℝ) / (t : ℝ)) ^ t := by
  let slope := 2 * Real.log 2 / Real.pi
  let bound (n : ℕ) := 1 + slope*n
  have hs : 0 ≤ slope := by
    dsimp [slope]
    positivity
  have hp (n : ℕ) : 0 ≤ bound n := by dsimp [bound]; positivity
  have hsingle (n : ℕ) (θ : ℝ) :
      (∑ h ∈ range (2^n), ‖dirichletSum (2^n) (((h : ℝ)+θ)/2^n)‖) ≤
        (2 : ℝ)^n * bound n := by
    have h := dirichlet_avg_abs_le_sharp n θ
    unfold dirichletAvg at h
    push_cast at h
    calc
      _ = (2 : ℝ)^n * ((2^n : ℝ)⁻¹ * ∑ h ∈ range (2^n),
          ‖dirichletSum (2^n) (((h : ℝ)+θ)/2^n)‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  let L := runs.map (fun p => bound p.2)
  have hL : L.length = t := by simpa [L] using hlen
  have havg := list_amgm L (by omega) (fun x hx => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact hp p.2)
  have hsum (l : List (ℕ × ℕ)) :
      (l.map (fun p => bound p.2)).sum = (l.length : ℝ) + slope * ((l.map Prod.snd).sum : ℕ) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih, bound]
      ring
  have hbits : (runs.map Prod.snd).sum = m-k := by
    rw [← card_runsFinset hvalid, hcover, card_sdiff_of_subset hfixed, card_range, hk]
  simp_rw [norm_cylinderFourierCoeff_eq_run_prod fixed hfixed val runs hvalid hcover, ← sum_div]
  refine (run_kernel_bound bound hp hsingle runs hvalid).trans (havg.trans_eq ?_)
  rw [hL, show L.sum = _ from hsum runs, hlen, hbits, add_div,
    div_self (by exact_mod_cast (show t ≠ 0 by omega))]

#print axioms shorProb_eq_avg_korobov_normSq
#print axioms korobov_digitSplit_fourth_moment
#print axioms singular_values_approx_rank_ge
#print axioms quadPhase_fourier_flat_spectrum
#print axioms fwdDiff_pow_eq
#print axioms fwdDiff_poly_eq_zero
#print axioms no_low_deg_poly_interp_pow
#print axioms no_low_deg_rational_interp_pow
#print axioms regev_dual_chain_decode
#print axioms totient_from_L_neg_one
#print axioms safe_semiprime_factor_from_reduced_denom
#print axioms return_convolution_young_general
#print axioms cylinder_chiSq_le_return_convolution_32_27
#print axioms valuation_shell_orthogonality
#print axioms cylinder_fourier_l1_le_runs_sharp

end ShorResearch.WhiteBoxAlgebraBarriers
