import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Modular traces, CM twist identities, and Parseval bounds

The trace calculations count fixed residues, including zero. The average sign is
the modulus of a normalized sum of equally spaced unit phases. The final two
sections give the algebraic identities for labeled CM twists and the energy and
cardinality bounds for deterministic hitting sets.
-/

namespace ShorResearch.Dqc1TraceTwistAndParsevalBarriers

open Finset
open scoped BigOperators Matrix

noncomputable section

/-! ## Modular multiplication and power-map fixed points -/

/-- The matrix sending the basis vector at `j` to the one at `a * j` modulo `N`. -/
def modMulMatrix (N a : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  fun i j => if i = (a : ZMod N) * j then 1 else 0

/-- Iterating modular multiplication raises its multiplier to the same power. -/
theorem mod_mul_matrix_pow (N a t : ℕ) [NeZero N] :
    modMulMatrix N a ^ t = modMulMatrix N (a ^ t) := by
  classical
  induction t with
  | zero => ext i j; simp [modMulMatrix, Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply, modMulMatrix, mul_ite, pow_succ, mul_assoc]

/-- The trace counts the kernel of multiplication by `a ^ t - 1` on the residues. -/
theorem trace_mod_mul_pow_eq_gcd (N a t : ℕ) [NeZero N] (ha : 0 < a) :
    (modMulMatrix N a ^ t).trace = (Nat.gcd (a ^ t - 1) N : ℂ) := by
  classical
  let b := a ^ t - 1
  have hb : (b : ZMod N) = (a ^ t : ℕ) - (1 : ZMod N) := by
    dsimp [b]
    rw [Nat.cast_sub (show 1 ≤ a ^ t from Nat.pow_pos ha)]
    simp
  have hk (z : ZMod N) :
      z = (↑(a ^ t) : ZMod N) * z ↔ z ∈ (nsmulAddMonoidHom b).ker := by
    change _ ↔ b • z = 0
    rw [nsmul_eq_mul, hb, sub_mul, one_mul, sub_eq_zero, eq_comm]
  have hc : (univ.filter (fun z : ZMod N => z = (↑(a ^ t) : ZMod N) * z)).card =
      Nat.gcd b N := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.subtypeEquivRight hk)).trans
      ((IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod N) b).trans
        (by rw [Nat.card_eq_fintype_card, ZMod.card, Nat.gcd_comm]))
  rw [mod_mul_matrix_pow]
  simpa [Matrix.trace, Matrix.diag, modMulMatrix, ← Finset.sum_filter] using
    congrArg (fun v : ℕ => (v : ℂ)) hc

/-- When precisely the prime `p` divides `b`, the normalized gcd is `1 / q`. -/
theorem dqc1_split_trace_ratio (p q b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hp' : p ∣ b) (hq' : ¬ q ∣ b) :
    (Nat.gcd b (p * q) : ℚ) / ((p : ℚ) * q) = 1 / (q : ℚ) := by
  rw [((Nat.coprime_primes hp hq).2 hne).gcd_mul, Nat.gcd_eq_right hp',
    (hq.coprime_iff_not_dvd.mpr hq').symm.gcd_eq_one, mul_one]
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp

/-- The block at control label `x` multiplies the residue register by `a ^ (s * x.val)`. -/
def controlledModExpMatrix (Q N a s : ℕ) :
    Matrix (Fin Q × ZMod N) (Fin Q × ZMod N) ℂ :=
  fun i j => if i.1 = j.1 then modMulMatrix N (a ^ (s * j.1.val)) i.2 j.2 else 0

/-- The controlled trace sums the modular fixed-point count over the control register. -/
theorem trace_controlled_modexp (Q N a s : ℕ) [NeZero N] (ha : 0 < a) :
    (controlledModExpMatrix Q N a s).trace =
      ∑ x : Fin Q, (Nat.gcd (a ^ (s * x.val) - 1) N : ℂ) := by
  classical
  unfold Matrix.trace
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simpa [controlledModExpMatrix, Matrix.trace, Matrix.diag, mod_mul_matrix_pow] using
    trace_mod_mul_pow_eq_gcd N a (s * x.val) ha

/-- The subtype of elements fixed by the power map with exponent `e`. -/
def frobFixSet (R : Type*) [Monoid R] (e : ℕ) := {x : R // x ^ e = x}

/-- Over a prime field the fixed points are zero and the units killed by the `d`th power. -/
theorem frobenius_fixed_points_prime (p d : ℕ) [Fact p.Prime] :
    Nat.card (frobFixSet (ZMod p) (d + 1)) = 1 + d.gcd (p - 1) := by
  classical
  let K := (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).ker
  let f : Unit ⊕ K → frobFixSet (ZMod p) (d + 1)
    | .inl _ => ⟨0, by simp⟩
    | .inr u => ⟨(u.val : ZMod p), by
        have h : u.val ^ d = 1 := u.property
        have hc := congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) h
        simpa [pow_succ, Units.val_pow_eq_pow_val] using
          congrArg (fun v : ZMod p => v * (u.val : ZMod p)) hc⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y => rfl
        | inr v => exact False.elim (v.val.ne_zero (congrArg Subtype.val h).symm)
      | inr u =>
        cases y with
        | inl y => exact False.elim (u.val.ne_zero (congrArg Subtype.val h))
        | inr v => exact congrArg Sum.inr (Subtype.ext (Units.ext (congrArg Subtype.val h)))
    · intro x
      by_cases hx : x.val = 0
      · exact ⟨.inl (), Subtype.ext hx.symm⟩
      · let u := Units.mk0 x.val hx
        have hu : u ∈ K := by
          change u ^ d = 1
          apply Units.ext
          change x.val ^ d = 1
          exact (mul_eq_right₀ hx).mp (by simpa [pow_succ] using x.property)
        exact ⟨.inr ⟨u, hu⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sum, Nat.card_unique,
    IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units, Nat.gcd_comm]

/-- CRT identifies the fixed residues modulo `p * q` with pairs of local fixed points. -/
theorem frobenius_fixed_points_crt (p q e : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (he : 0 < e) :
    Nat.card (frobFixSet (ZMod (p * q)) e) =
      (1 + (e - 1).gcd (p - 1)) * (1 + (e - 1).gcd (q - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let c := ZMod.chineseRemainder ((Nat.coprime_primes hp.out hq.out).mpr hpq)
  let v : frobFixSet (ZMod (p * q)) (d + 1) ≃
      frobFixSet (ZMod p) (d + 1) × frobFixSet (ZMod q) (d + 1) :=
    (c.toEquiv.subtypeEquiv (fun x => by
      change x ^ (d + 1) = x ↔ (c x).1 ^ (d + 1) = (c x).1 ∧ (c x).2 ^ (d + 1) = (c x).2
      rw [← c.injective.eq_iff, map_pow, Prod.ext_iff]
      rfl)).trans Equiv.subtypeProdEquivProd
  rw [Nat.card_congr v, Nat.card_prod, frobenius_fixed_points_prime, frobenius_fixed_points_prime]
  simp

/-- At exponent `p * q` both local fixed-point counts equal one plus the same gcd. -/
theorem frobenius_fixed_points_modulus (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) :
    Nat.card (frobFixSet (ZMod (p * q)) (p * q)) = (1 + (p - 1).gcd (q - 1)) ^ 2 := by
  have reduce (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      (a * b - 1).gcd (a - 1) = (b - 1).gcd (a - 1) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    simp [Nat.succ_mul, Nat.add_comm]
  rw [frobenius_fixed_points_crt p q _ hpq (Nat.mul_pos hp.out.pos hq.out.pos),
    reduce p q hp.out.pos hq.out.pos, Nat.mul_comm p q, reduce q p hq.out.pos hp.out.pos,
    Nat.gcd_comm (q - 1) (p - 1), sq]

/-! ## Average sign of a finite path sum -/

/-- A full turn has length one in this complex phase convention. -/
def unitPhase (z : ℝ) : ℂ := Complex.exp (2 * Real.pi * z * Complex.I)

/-- The modulus of the mean of the first `M` successive powers of a unit phase. -/
def dirichletSign (M : ℕ) (z : ℝ) : ℝ := ‖∑ j ∈ range M, unitPhase (j * z)‖ / M

private theorem unit_phase_nat_mul (j : ℕ) (z : ℝ) :
    unitPhase (j * z) = unitPhase z ^ j := by
  unfold unitPhase
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

/-- At zero frequency every path has the same phase, giving average sign one. -/
theorem dirichlet_sign_zero (M : ℕ) (hM : 0 < M) : dirichletSign M 0 = 1 := by
  simp [dirichletSign, unitPhase, hM.ne']

/-- A nonnegative weight contributes its full magnitude on each of the `M` paths. -/
theorem feynman_path_l1_norm (M : ℕ) (c z : ℝ) (hc : 0 ≤ c) :
    (∑ j ∈ range M, ‖(c : ℂ) * unitPhase (j * z)‖) = M * c := by
  simp [unitPhase, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

/-- Away from phase one, the geometric sum gives the exact average sign. -/
theorem dirichlet_sign_geom_ratio (M : ℕ) (z : ℝ) (h : unitPhase z ≠ 1) :
    dirichletSign M z = ‖unitPhase z ^ M - 1‖ / (‖unitPhase z - 1‖ * M) := by
  unfold dirichletSign
  simp_rw [unit_phase_nat_mul]
  rw [geom_sum_eq h, norm_div, div_div]


private theorem grid_root_orthogonality {Q : ℕ} (hQ : 0 < Q) {u v : ℂ}
    (hu : u ^ Q = 1) (hv : v ^ Q = 1) :
    (∑ k ∈ range Q, u ^ k * starRingEnd ℂ (v ^ k)) = if u = v then (Q : ℂ) else 0 := by
  have hn := Complex.norm_eq_one_of_pow_eq_one hv hQ.ne'
  have hv₀ : v ≠ 0 := by
    rintro rfl
    simp at hn
  simp_rw [map_pow, ← Complex.inv_eq_conj hn, ← mul_pow, ← div_eq_mul_inv]
  by_cases h : u = v
  · simp [h, hv₀]
  · rw [ite_eq_right h, geom_sum_eq (fun he => h ((div_eq_one_iff_eq hv₀).mp he)), div_pow, hu, hv]
    simp

/-- Up to the period `Q / gcd Q r`, distinct path indices are orthogonal on the grid.
Consequently the grid mean of the squared sign is exactly `1 / M`. -/
theorem dirichlet_sign_rms_eq_inv_card (M Q r : ℕ) (hM : 0 < M) (hQ : 0 < Q)
    (hlen : M ≤ Q / Nat.gcd Q r) :
    (∑ k ∈ range Q, dirichletSign M ((k : ℝ) * r / Q) ^ 2) / Q = 1 / (M : ℝ) := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hω : IsPrimitiveRoot ω Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  let f (j : ℕ) := (ω ^ r) ^ j
  have period := hω.pow_div_gcd r (Nat.gcd_pos_of_pos_left r hQ).ne'
  have root (j : ℕ) : f j ^ Q = 1 := by
    dsimp [f]
    rw [pow_right_comm _ j Q, pow_right_comm ω r Q, hω.pow_eq_one, one_pow, one_pow]
  have phase (k j : ℕ) : unitPhase (j * ((k : ℝ) * r / Q)) = f j ^ k := by
    unfold unitPhase f ω
    simp only [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have energy : (∑ k ∈ range Q, ((‖∑ j ∈ range M, f j ^ k‖ ^ 2 : ℝ) : ℂ)) =
      (M : ℂ) * Q := by
    simp only [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ range M, (Q : ℂ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_comm]
        calc
          _ = ∑ j ∈ range M, (if i = j then (Q : ℂ) else 0) := by
            refine sum_congr rfl fun j hj => ?_
            rw [grid_root_orthogonality hQ (root i) (root j)]
            have hij : f i = f j ↔ i = j :=
              ⟨period.pow_inj ((mem_range.mp hi).trans_le hlen) ((mem_range.mp hj).trans_le hlen),
                congrArg f⟩
            simp only [hij]
          _ = _ := sum_ite_eq_of_mem _ _ _ hi
      _ = _ := by simp
  have energy' : (∑ k ∈ range Q, ‖∑ j ∈ range M, f j ^ k‖ ^ 2) = (M : ℝ) * Q := by
    exact_mod_cast energy
  simp only [dirichletSign, phase, div_pow, ← sum_div, energy']
  field_simp [hM.ne', hQ.ne']

private theorem unit_phase_chord (z : ℝ) : ‖unitPhase z - 1‖ = 2 * |Real.sin (Real.pi * z)| := by
  have he : unitPhase z = Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ)) := by
    unfold unitPhase
    push_cast
    rw [mul_comm Complex.I]
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * z / 2 = Real.pi * z by ring]
  simp

/-- Throughout the half-bin interval the normalized phase sum has magnitude at least `2 / π`. -/
theorem dirichlet_sign_near_peak (M : ℕ) (hM : 0 < M) (z : ℝ)
    (h : |(M : ℝ) * z| ≤ 1 / 2) : 2 / Real.pi ≤ dirichletSign M z := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases hz : unitPhase z = 1
  · simp [dirichletSign, unit_phase_nat_mul, hz, hM.ne']
    exact (div_le_one Real.pi_pos).mpr Real.two_le_pi
  have lower : 2 * |(M : ℝ) * z| ≤ |Real.sin (Real.pi * ((M : ℝ) * z))| := by
    calc
      _ = 2 / Real.pi * |Real.pi * ((M : ℝ) * z)| := by
        rw [abs_mul Real.pi, abs_of_pos Real.pi_pos]
        field_simp
      _ ≤ _ := Real.mul_abs_le_abs_sin (by
        rw [abs_mul Real.pi, abs_of_pos Real.pi_pos]
        linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
  have upper : |Real.sin (Real.pi * z)| ≤ Real.pi * |z| := by
    simpa only [abs_mul, abs_of_pos Real.pi_pos] using (Real.abs_sin_le_abs (x := Real.pi * z))
  rw [dirichlet_sign_geom_ratio M z hz]
  apply (div_le_div_iff₀ Real.pi_pos (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) hM')).mpr
  rw [← unit_phase_nat_mul, unit_phase_chord, unit_phase_chord]
  calc
    _ ≤ 2 * (2 * (Real.pi * |z|) * M) := by gcongr
    _ = 2 * (2 * |(M : ℝ) * z|) * Real.pi := by rw [abs_mul, abs_of_pos hM']; ring
    _ ≤ _ := by gcongr

/-! ## Odd torsion, resultants, and CM twist cycles -/

/-- An element killed by an odd power has a root of every two-power degree
that is killed by the same odd power. -/
theorem odd_order_pow_two_root {G : Type*} [Monoid G] (x : G) (s k : ℕ)
    (h : x ^ (2 * s + 1) = 1) :
    ∃ y : G, y ^ (2 ^ k) = x ∧ y ^ (2 * s + 1) = 1 := by
  induction k with
  | zero => exact ⟨x, by simp, h⟩
  | succ k ih =>
    obtain ⟨w, hw, ho⟩ := ih
    refine ⟨w ^ (s + 1), ?_, ?_⟩
    · have hsq : (w ^ (s + 1)) ^ 2 = w := by
        rw [← pow_mul, show (s + 1) * 2 = (2 * s + 1) + 1 by omega, pow_succ, ho, one_mul]
      rw [pow_succ' (2 : ℕ) k, pow_mul, hsq, hw]
    · rw [← pow_mul, Nat.mul_comm, pow_mul, ho, one_pow]

/-- A homomorphism into a monoid of two-power exponent kills every odd-order factor. -/
theorem two_primary_hom_odd_invariant {G H : Type*} [Monoid G] [Monoid H]
    (π : G →* H) (s k : ℕ) (e : ∀ t : H, t ^ (2 ^ k) = 1)
    (x y : G) (h : x ^ (2 * s + 1) = 1) : π (x * y) = π y := by
  obtain ⟨w, hw, _⟩ := odd_order_pow_two_root x s k h
  rw [map_mul, ← hw, map_pow, e, one_mul]

/-- Cubing removes a commuting factor whose cube is one. -/
theorem cube_order_three_cancel {G : Type*} [CommMonoid G] (x y : G) (h : x ^ 3 = 1) :
    (x * y) ^ 3 = y ^ 3 := by simp [mul_pow, h]

open Polynomial in
/-- A divisor of a nonzero evaluation bounds the absolute resultant with the linear factor. -/
theorem resultant_eval_lower_bound (f : ℤ[X]) (m N : ℤ)
    (hd : N ∣ f.eval m) (hz : f.eval m ≠ 0) :
    N.natAbs ≤ (f.resultant (X - C m) f.natDegree 1).natAbs := by
  rw [resultant_X_sub_C_right f _ m le_rfl, Int.natAbs_mul]
  simpa using Int.natAbs_le_of_dvd_ne_zero hd hz

/-- Summing the four labeled quartic counts isolates the correlation of the two trace pairs. -/
theorem quartic_twist_sum_identity (P Q a b c d : ℤ) :
    (P - 2 * a) * (Q - 2 * c) + (P + 2 * a) * (Q + 2 * c) +
      (P - 2 * b) * (Q - 2 * d) + (P + 2 * b) * (Q + 2 * d) =
      4 * P * Q + 8 * (a * c + b * d) := by ring

/-- Composing two binary norms with either sign gives two representations of
their product. Their determinant contains the full second norm. -/
theorem cornacchia_norm_pair_identities (D a b c d : ℤ) :
    (a * c + D * b * d) ^ 2 + D * (a * d - b * c) ^ 2 = (a ^ 2 + D * b ^ 2) * (c ^ 2 + D * d ^ 2) ∧
    (a * c - D * b * d) ^ 2 + D * (a * d + b * c) ^ 2 = (a ^ 2 + D * b ^ 2) * (c ^ 2 + D * d ^ 2) ∧
    (a * c + D * b * d) * (a * d + b * c) - (a * c - D * b * d) * (a * d - b * c) =
      2 * a * b * (c ^ 2 + D * d ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Eliminating the trace correlation `T` shows that `(p + 1) * (q + 1)`
satisfies the quadratic with coefficients determined by the twist cycle. -/
theorem twist_cycle_norm_recovery_quad (n p q S C T R : ℚ) (hn : n = p * q)
    (hs : S = (p + 1) * (q + 1)) (hc : C = S + T)
    (hr : R = (p + 1) ^ 2 * q + (q + 1) ^ 2 * p + S * T) :
    S ^ 2 - (C + n + 1) * S + (n - 1) ^ 2 + R = 0 := by
  rw [hr, hc, hs, hn]
  ring

/-! ## Character energy, hitting thresholds, and exponent boxes -/

/-- Orthogonality of columns gives the total character energy of a finite set. -/
theorem character_table_parseval {G C K : Type*} [Fintype G] [Fintype C]
    [DecidableEq G] [CommRing K] (S : Finset G) (A B : C → G → K)
    (orth : ∀ x y, (∑ c, A c x * B c y) = if x = y then (Fintype.card G : K) else 0) :
    (∑ c, (∑ x ∈ S, A c x) * (∑ y ∈ S, B c y)) = (S.card : K) * (Fintype.card G : K) := by
  classical
  simp only [sum_mul, mul_sum]
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ c, A c y * B c x := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp [orth]

/-- Removing the trivial character subtracts its squared mass from the total energy. -/
theorem nontrivial_character_energy {C : Type*} [Fintype C] [DecidableEq C]
    (t : C) (E : C → ℝ) (n m : ℝ) (total : ∑ c, E c = n * m) (triv : E t = m ^ 2) :
    (∑ c ∈ univ.erase t, E c) = m * (n - m) := by
  have h := sum_erase_add (s := univ) E (mem_univ t)
  rw [total, triv] at h
  linarith

/-- A uniform bound on nontrivial squared bias must accommodate all nontrivial energy. -/
theorem bias_energy_lower_bound {C : Type*} [Fintype C] [DecidableEq C]
    (t : C) (E : C → ℝ) (m b : ℝ)
    (energy : (∑ c ∈ univ.erase t, E c) = m * ((Fintype.card C : ℝ) - m))
    (cap : ∀ c ≠ t, E c ≤ m ^ 2 * b ^ 2) :
    m * ((Fintype.card C : ℝ) - m) ≤ ((univ.erase t).card : ℝ) * m ^ 2 * b ^ 2 := by
  rw [← energy]
  calc
    _ ≤ ∑ _c ∈ univ.erase t, m ^ 2 * b ^ 2 :=
      sum_le_sum (fun c hc => cap c (mem_erase.mp hc).1)
    _ = _ := by simp [mul_assoc]

/-- For positive target density, the strict point-mixing criterion is the pigeonhole threshold. -/
theorem point_mix_threshold_iff (n m u : ℝ) (hu : 0 < u) :
    (n - m) * u * (1 - u) < m * u ^ 2 ↔ n * (1 - u) < m := by
  constructor
  · intro h
    apply lt_of_mul_lt_mul_right (a := u)
    · nlinarith
    · exact hu.le
  · intro h
    have h' := mul_lt_mul_of_pos_right h hu
    nlinarith

/-- The image of a half-relation is killed by doubling. -/
theorem half_relation_involution {V H : Type*} [AddCommGroup V] [AddCommGroup H]
    (f : V →+ H) (v : V) (hv : f (v + v) = 0) : f v + f v = 0 := by
  simpa using hv

/-- Each of the `m` coordinates in the exponent box has `b` choices. -/
theorem exponent_box_card (b m : ℕ) : Fintype.card (Fin m → Fin b) = b ^ m := by simp

/-- Inner and outer box embeddings bound the total cardinality of the coset cells. -/
theorem coset_box_sandwich {U : Type*} [Fintype U] {n r lo hi : ℕ}
    (a : (Fin r → Fin lo) ↪ (U × Fin n)) (b : (U × Fin n) ↪ (Fin r → Fin hi)) :
    lo ^ r ≤ Fintype.card U * n ∧ Fintype.card U * n ≤ hi ^ r := by
  exact ⟨by simpa using Fintype.card_le_of_injective a a.injective,
    by simpa using Fintype.card_le_of_injective b b.injective⟩

open Filter in
/-- Limits of one half and eight in the two domain parameters give exponent three
when the normalized counting error tends to zero. -/
theorem cogentic_domain_exponent_three {X Y Z : ℕ → ℝ}
    (hx : Tendsto X atTop (nhds (1 / 2 : ℝ))) (hy : Tendsto Y atTop (nhds 8))
    (hz : Tendsto Z atTop (nhds 0)) :
    Tendsto (fun i => X i * Y i - 1 + Z i) atTop (nhds 3) := by
  convert ((hx.mul hy).sub (tendsto_const_nhds (x := (1 : ℝ)))).add hz using 1
  norm_num

end

#print axioms mod_mul_matrix_pow
#print axioms trace_mod_mul_pow_eq_gcd
#print axioms dqc1_split_trace_ratio
#print axioms trace_controlled_modexp
#print axioms frobenius_fixed_points_prime
#print axioms frobenius_fixed_points_crt
#print axioms frobenius_fixed_points_modulus
#print axioms dirichlet_sign_zero
#print axioms feynman_path_l1_norm
#print axioms dirichlet_sign_geom_ratio
#print axioms dirichlet_sign_rms_eq_inv_card
#print axioms dirichlet_sign_near_peak
#print axioms odd_order_pow_two_root
#print axioms two_primary_hom_odd_invariant
#print axioms cube_order_three_cancel
#print axioms resultant_eval_lower_bound
#print axioms quartic_twist_sum_identity
#print axioms cornacchia_norm_pair_identities
#print axioms twist_cycle_norm_recovery_quad
#print axioms character_table_parseval
#print axioms nontrivial_character_energy
#print axioms bias_energy_lower_bound
#print axioms point_mix_threshold_iff
#print axioms half_relation_involution
#print axioms exponent_box_card
#print axioms coset_box_sandwich
#print axioms cogentic_domain_exponent_three

end ShorResearch.Dqc1TraceTwistAndParsevalBarriers
