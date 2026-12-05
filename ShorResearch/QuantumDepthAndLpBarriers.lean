import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Binary modular arithmetic, Fourier negation, and relaxation gaps

The modular reductions use canonical residues and the unit promise for exact orders.
The binary relaxation keeps the McCormick upper bounds on products with pinned bits.
-/

namespace ShorResearch.QuantumDepthAndLpBarriers

open Finset

/-! ## Parity from ordinary binary modular exponentiation -/

/-- Binary exponent with a constant low bit and one input bit at each positive multiple of `s`. -/
def parityExponent {m : ℕ} (s : ℕ) (b : Fin m → Bool) : ℕ :=
  1 + ∑ j : Fin m, if b j then 2 ^ (s * (j.val + 1)) else 0

/-- Number of true input bits. -/
def hammingWeight {m : ℕ} (b : Fin m → Bool) : ℕ :=
  (univ.filter fun j => b j = true).card

/-- Every positive power of the stride `2^s` has the same residue modulo `2(2^s-1)`. -/
theorem pow_two_mul_idempotent_mod {s : ℕ} (hs : 1 ≤ s) (j : ℕ) :
    let k := 2 ^ s - 1
    2 ^ (s * (j + 1)) ≡ k + 1 [MOD 2 * k] := by
  let k := 2 ^ s - 1
  have h : 2 ^ s = k + 1 := by dsimp [k]; have := Nat.two_pow_pos s; omega
  have he : 2 ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
  have idem : (k + 1) * (k + 1) ≡ k + 1 [MOD 2 * k] := by
    rw [show (k + 1) * (k + 1) = (2 * k) * 2 ^ (s - 1) + (k + 1) by
      nlinarith [congrArg (k * ·) (h.symm.trans he)]]
    exact Nat.ModEq.modulus_mul_add
  change _ ≡ k + 1 [MOD 2 * k]
  rw [pow_mul, h]
  induction j with
  | zero => rw [pow_one]
  | succ j ih =>
    rw [pow_succ]
    exact (ih.mul_right (k + 1)).trans idem

/-- In the Fermat-type modulus, each true input bit contributes a factor of negative two. -/
theorem two_pow_parity_exponent_mod {m s : ℕ} (hs : 1 ≤ s) (b : Fin m → Bool) :
    let k := 2 ^ s - 1
    (2 : ZMod (2 ^ k + 1)) ^ parityExponent s b = 2 * (-2) ^ hammingWeight b := by
  let k := 2 ^ s - 1
  let R := ZMod (2 ^ k + 1)
  have hk : (2 : R) ^ k = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast ZMod.natCast_self (2 ^ k + 1)
  have hperiod : (2 : R) ^ (2 * k) = 1 := by rw [mul_comm, pow_mul, hk]; norm_num
  change (2 : R) ^ _ = _
  rw [parityExponent, ← sum_filter, pow_add, pow_one, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  calc
    _ = ∏ _j ∈ univ.filter (fun j => b j = true), (-2 : R) := by
      apply prod_congr rfl
      intro j _
      rw [pow_eq_pow_of_modEq (pow_two_mul_idempotent_mod hs j.val) hperiod]
      change (2 : R) ^ (k + 1) = -2
      rw [pow_succ, hk, neg_one_mul]
    _ = _ := by simp [hammingWeight]

/-- The canonical natural residue on the two Hamming-weight parity classes. -/
theorem two_pow_parity_exponent_residue {m s : ℕ} (hs : 1 ≤ s) (hm : m + 2 ≤ 2 ^ s)
    (b : Fin m → Bool) :
    let k := 2 ^ s - 1
    let N := 2 ^ k + 1
    let w := hammingWeight b
    2 ^ parityExponent s b % N = if Even w then 2 ^ (w + 1) else N - 2 ^ (w + 1) := by
  let k := 2 ^ s - 1
  let N := 2 ^ k + 1
  let w := hammingWeight b
  have hw : w ≤ m := by simpa [w, hammingWeight] using
    (card_le_card (filter_subset (fun j => b j = true) univ))
  have hlt : 2 ^ (w + 1) < N := by
    apply Nat.lt_succ_of_le
    exact Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
  let t := 2 ^ (w + 1)
  have ht : (t : ZMod N).val = t := ZMod.val_natCast_of_lt hlt
  have castT : (t : ZMod N) = 2 * (2 : ZMod N) ^ w := by simp [t, pow_succ, mul_comm]
  change _ % N = if Even w then t else N - t
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat, two_pow_parity_exponent_mod hs b]
  change (2 * (-2 : ZMod N) ^ w).val = _
  by_cases he : Even w
  · rw [ite_eq_left he, he.neg_pow, ← castT, ht]
  · rw [ite_eq_right he, (Nat.not_even_iff_odd.mp he).neg_pow, mul_neg, ← castT]
    have : NeZero (t : ZMod N) := ⟨fun h => by
      have := congrArg ZMod.val h
      rw [ht, ZMod.val_zero] at this
      exact (Nat.two_pow_pos _).ne' this⟩
    rw [ZMod.val_neg_of_ne_zero, ht]

/-- Least significant bit of the modular power equals the parity of the input. -/
theorem lsb_binary_modexp_eq_parity {m s : ℕ} (hs : 1 ≤ s) (hm : m + 2 ≤ 2 ^ s)
    (b : Fin m → Bool) :
    let k := 2 ^ s - 1
    (2 ^ parityExponent s b % (2 ^ k + 1)) % 2 = hammingWeight b % 2 := by
  let k := 2 ^ s - 1
  let w := hammingWeight b
  have hw : w ≤ m := by simpa [w, hammingWeight] using
    (card_le_card (filter_subset (fun j => b j = true) univ))
  have hle : 2 ^ (w + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
  have hk : k = (k - 1) + 1 := by dsimp [k]; omega
  dsimp only
  rw [two_pow_parity_exponent_residue hs hm b]
  change (if Even w then _ else 2 ^ k + 1 - 2 ^ (w + 1)) % 2 = w % 2
  split_ifs with he
  · rw [Nat.even_iff.mp he, pow_succ]; omega
  · rw [Nat.even_iff] at he
    rw [pow_succ] at hle ⊢
    nth_rw 1 [hk, pow_succ] at hle
    nth_rw 1 [hk, pow_succ]
    omega

private theorem exponent_width {s : ℕ} (hs : 1 ≤ s) (m : ℕ) (b : Fin m → Bool) :
    parityExponent s b < 2 ^ (s * m + 1) := by
  induction m with
  | zero => simp [parityExponent]
  | succ m ih =>
    have prev := ih (fun j => b j.castSucc)
    have h := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2)
      (show s * m + 1 ≤ s * (m + 1) by rw [Nat.mul_succ]; omega)
    rw [parityExponent, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← Nat.add_assoc]
    change parityExponent s (fun j => b j.castSucc) + _ < _
    rw [pow_succ]
    split <;> omega

/-- The projected binary exponent fits in the standard twice-`k`-bit register. -/
theorem parity_exponent_width_le {m s : ℕ} (hs : 2 ≤ s) (b : Fin m → Bool)
    (hwidth : s * m + 1 ≤ 2 * (2 ^ s - 1)) :
    parityExponent s b < 2 ^ (2 * (2 ^ s - 1)) :=
  (exponent_width (by omega) m b).trans_le (Nat.pow_le_pow_right (by decide) hwidth)

/-! ## Canonical factors and exact orders -/

/-- Hexadecimal input positions shared by the canonical factor and order projections. -/
def hexBitSum {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if b j then 16 ^ (j.val + 1) else 0

/-- Odd composite used for the least-prime-factor projection. -/
def canonicalMod3Input {m : ℕ} (b : Fin m → Bool) : ℕ :=
  5 * (3 + 3 * 16 ^ (m + 1) + hexBitSum b)

private theorem selected_sum_mod_three {m : ℕ} (b : Fin m → Bool) (f : Fin m → ℕ)
    (hf : ∀ j, f j ≡ 1 [MOD 3]) :
    (∑ j, if b j then f j else 0) ≡ hammingWeight b [MOD 3] := by
  rw [← sum_filter, ← ZMod.natCast_eq_natCast_iff, Nat.cast_sum]
  calc
    _ = ∑ _j ∈ univ.filter (fun j => b j = true), (1 : ZMod 3) := by
      exact sum_congr rfl fun j _ => by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hf j)
    _ = _ := by simp [hammingWeight]

private theorem hex_weight {m : ℕ} (b : Fin m → Bool) : hexBitSum b ≡ hammingWeight b [MOD 3] :=
  selected_sum_mod_three b _ fun j => by
    simpa using (show 16 ≡ 1 [MOD 3] by decide).pow (j.val + 1)

/-- The least prime factor of the encoded composite detects divisibility of the weight by three. -/
theorem canonical_minFac_mod3 {m : ℕ} (b : Fin m → Bool) :
    (canonicalMod3Input b).minFac = if 3 ∣ hammingWeight b then 3 else 5 := by
  let X := canonicalMod3Input b
  have h5 : 5 ∣ X := dvd_mul_right _ _
  have hs : 2 ∣ hexBitSum b := by
    unfold hexBitSum
    rw [← sum_filter]
    exact dvd_sum fun j _ => dvd_trans (by decide : 2 ∣ 16) (dvd_pow_self 16 (by omega))
  have hpow : 2 ∣ 16 ^ (m + 1) := dvd_trans (by decide : 2 ∣ 16) (dvd_pow_self _ (by omega))
  have h2 : ¬ 2 ∣ X := by dsimp [X, canonicalMod3Input]; omega
  have h3 : 3 ∣ X ↔ 3 ∣ hammingWeight b := by
    have hw := hex_weight b
    dsimp [Nat.ModEq] at hw
    dsimp [X, canonicalMod3Input]
    omega
  have hp := Nat.minFac_prime (n := X) (show X ≠ 1 by omega)
  have hlow := hp.two_le
  have hhigh := Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) h5
  have hdiv := Nat.minFac_dvd X
  have hn2 : X.minFac ≠ 2 := fun he => h2 (he ▸ hdiv)
  change X.minFac = _
  split_ifs with h
  · have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (h3.mpr h)
    omega
  · have hn3 : ¬ 3 ∣ X := fun hd => h (h3.mp hd)
    have hn3' : X.minFac ≠ 3 := fun he => hn3 (he ▸ hdiv)
    have hn4 : X.minFac ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
    omega

/-- For exponent bits in the even positions, the low output bit modulo seven detects MOD₃. -/
theorem mod7_base_two_lsb_mod3 {m : ℕ} (b : Fin m → Bool) :
    let x := ∑ j : Fin m, if b j then 2 ^ (2 * j.val) else 0
    (2 ^ x % 7) % 2 = if 3 ∣ hammingWeight b then 1 else 0 := by
  let x := ∑ j : Fin m, if b j then 2 ^ (2 * j.val) else 0
  have hx : x ≡ hammingWeight b [MOD 3] := selected_sum_mod_three b _ fun j => by
    rw [pow_mul]
    simpa using (show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow j.val
  have hr := pow_eq_pow_of_modEq (hx.trans (Nat.mod_modEq _ _).symm)
    (by decide : (2 : ZMod 7) ^ 3 = 1)
  change (2 ^ x % 7) % 2 = _
  rw [← ZMod.val_natCast 7, Nat.cast_pow, Nat.cast_ofNat, hr]
  have hcases := Nat.mod_lt (hammingWeight b) (by decide : 0 < 3)
  interval_cases h : hammingWeight b % 3 <;> simp [Nat.dvd_iff_mod_eq_zero, h] <;> decide

/-- Both order queries are principal units at seven, with successive weight residues at three. -/
theorem order_finding_base_residues {m : ℕ} (b : Fin m → Bool) :
    let S := hexBitSum b
    (7 * S + 22 ≡ 1 [MOD 7]) ∧ (7 * S + 8 ≡ 1 [MOD 7]) ∧
      (7 * S + 22 ≡ hammingWeight b + 1 [MOD 3]) ∧
      (7 * S + 8 ≡ hammingWeight b + 2 [MOD 3]) := by
  have h := hex_weight b
  dsimp [Nat.ModEq] at h ⊢
  omega

private theorem seven_lift {a : ℕ} (ha : a ≡ 1 [MOD 7]) (n : ℕ) :
    a ^ (7 ^ n) ≡ 1 [MOD 7 ^ (n + 1)] := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    let x := a ^ (7 ^ n)
    have h1 : 1 ≤ a := by unfold Nat.ModEq at ha; omega
    have hx : 1 ≤ x := Nat.one_le_pow _ _ h1
    have hx7 : (x : ZMod 7) = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha
      simp [x, h]
    have hsum : 7 ∣ ∑ i ∈ range 7, x ^ i := by
      rw [← ZMod.natCast_eq_zero_iff]
      simp [Nat.cast_sum, Nat.cast_pow, hx7]
      decide
    have hd := Nat.mul_dvd_mul hsum ih.symm.dvd'
    rw [geom_sum_mul_of_one_le hx] at hd
    rw [pow_succ 7 n, pow_mul]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mpr
    simpa only [pow_succ' 7 (n + 1)] using hd

/-- Principal units modulo a power of seven have order dividing the indicated odd power. -/
theorem order_dvd_seven_pow {a K : ℕ} (hK : 1 ≤ K) (ha : a ≡ 1 [MOD 7]) :
    orderOf (a : ZMod (7 ^ K)) ∣ 7 ^ (K - 1) ∧ Odd (orderOf (a : ZMod (7 ^ K))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
  have hd : orderOf (a : ZMod (7 ^ (n + 1))) ∣ 7 ^ n := by
    rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (seven_lift ha n)
  exact ⟨hd, Odd.of_dvd_nat ((by decide : Odd 7).pow) hd⟩

/-- For either valid query base, its global order is even exactly on residue two modulo three. -/
theorem order_finding_mod3_parity {a K : ℕ} (hK : 1 ≤ K) (ha : a ≡ 1 [MOD 7])
    (hvalid : ¬ 3 ∣ a) : Even (orderOf (a : ZMod (3 * 7 ^ K))) ↔ a ≡ 2 [MOD 3] := by
  let e := ZMod.chineseRemainder ((by decide : Nat.Coprime 3 7).pow_right K)
  have hord := e.toMulEquiv.orderOf_eq (a : ZMod (3 * 7 ^ K))
  change orderOf (e (a : ZMod (3 * 7 ^ K))) = _ at hord
  rw [map_natCast, Prod.orderOf] at hord
  have hood := (order_dvd_seven_pow hK ha).2
  have hd (u v : ℕ) : 2 ∣ u.lcm v ↔ 2 ∣ u ∨ 2 ∣ v :=
    ⟨fun h => Nat.Prime.dvd_mul Nat.prime_two |>.mp (h.trans (Nat.lcm_dvd_mul u v)),
      fun h => h.elim (fun h => h.trans (Nat.dvd_lcm_left ..)) (fun h => h.trans (Nat.dvd_lcm_right ..))⟩
  rw [← hord, even_iff_two_dvd, hd]
  change 2 ∣ orderOf (a : ZMod 3) ∨ 2 ∣ orderOf (a : ZMod (7 ^ K)) ↔ _
  rw [or_iff_left (fun h => (Nat.not_even_iff_odd.mpr hood) (even_iff_two_dvd.mpr h))]
  have hc : a ≡ 1 [MOD 3] ∨ a ≡ 2 [MOD 3] := by unfold Nat.ModEq; omega
  rcases hc with h | h
  · rw [show (a : ZMod 3) = 1 by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h, orderOf_one]
    unfold Nat.ModEq at h ⊢
    omega
  · have he : (a : ZMod 3) = -1 :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h).trans (by decide)
    rw [he, orderOf_neg_one, ringChar.eq (ZMod 3) 3]
    exact iff_of_true (by decide) h

/-- Testing the pair of returned order parities computes MOD₃ even with arbitrary answers
on calls outside the coprimality promise. -/
theorem order_finding_two_call_mod3 {m K : ℕ} (hK : 1 ≤ K) (b : Fin m → Bool) (E₁ E₂ : Prop) :
    let a₁ := 7 * hexBitSum b + 22
    let a₂ := 7 * hexBitSum b + 8
    (¬ 3 ∣ a₁ → (E₁ ↔ Even (orderOf (a₁ : ZMod (3 * 7 ^ K))))) →
    (¬ 3 ∣ a₂ → (E₂ ↔ Even (orderOf (a₂ : ZMod (3 * 7 ^ K))))) →
    ((¬ E₁ ∧ E₂) ↔ 3 ∣ hammingWeight b) := by
  intro a₁ a₂ H₁ H₂
  obtain ⟨h₁, h₂, r₁, r₂⟩ := order_finding_base_residues b
  change a₁ ≡ _ [MOD 3] at r₁
  change a₂ ≡ _ [MOD 3] at r₂
  have p₁ (h : ¬ 3 ∣ a₁) := (H₁ h).trans (order_finding_mod3_parity hK h₁ h)
  have p₂ (h : ¬ 3 ∣ a₂) := (H₂ h).trans (order_finding_mod3_parity hK h₂ h)
  unfold Nat.ModEq at p₁ p₂ r₁ r₂
  by_cases h : 3 ∣ hammingWeight b
  · have h₁' := p₁ (by omega)
    have h₂' := p₂ (by omega)
    exact iff_of_true ⟨fun he => by have := h₁'.mp he; omega, h₂'.mpr (by omega)⟩ h
  · refine iff_of_false (fun ⟨n₁, e₂⟩ => ?_) h
    by_cases h' : hammingWeight b % 3 = 1
    · exact n₁ ((p₁ (by omega)).mpr (by omega))
    · have := (p₂ (by omega)).mp e₂
      omega

/-! ## Coherent Fourier negation -/

private noncomputable def fourierChar (Q : ℕ) [NeZero Q] : AddChar (ZMod Q) ℂ :=
  AddChar.zmodChar Q (Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)).pow_eq_one

/-- The positive-phase Fourier matrix, normalized by the positive real square root of its size. -/
noncomputable def qftMat (Q : ℕ) [NeZero Q] : Matrix (ZMod Q) (ZMod Q) ℂ :=
  fun x y => fourierChar Q (x * y) / (Real.sqrt Q : ℂ)

/-- Exponential formula for a Fourier matrix entry in the canonical residue representatives. -/
theorem qftMat_apply (Q : ℕ) [NeZero Q] (x y : ZMod Q) :
    qftMat Q x y = Complex.exp (2 * Real.pi * Complex.I * ((x.val * y.val : ℕ) : ℂ) / Q) /
      (Real.sqrt Q : ℂ) := by
  have hxy : ((x.val * y.val : ℕ) : ZMod Q) = x * y := by simp
  simp only [qftMat, ← hxy, fourierChar, AddChar.zmodChar_apply', ← Complex.exp_nat_mul]
  congr 2
  ring

/-- Squaring the normalized Fourier matrix gives the permutation matrix of negation. -/
theorem qft_sq_eq_negation (Q : ℕ) [NeZero Q] (x z : ZMod Q) :
    (qftMat Q * qftMat Q) x z = if z = -x then 1 else 0 := by
  have hroot : (Real.sqrt Q : ℂ) * Real.sqrt Q = Q := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg Q)
  have ortho := AddChar.sum_mulShift (z + x)
    (AddChar.zmodChar_primitive_of_primitive_root Q (Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)))
  change ∑ y : ZMod Q, fourierChar Q (y * (z + x)) = _ at ortho
  rw [Matrix.mul_apply]
  calc
    _ = ∑ y : ZMod Q, fourierChar Q (y * (z + x)) / (Q : ℂ) := by
      apply sum_congr rfl
      intro y _
      simp only [qftMat, div_mul_div_comm, hroot, mul_add, mul_comm x y,
        AddChar.map_add_eq_mul, mul_comm (fourierChar Q (y * x))]
    _ = _ := by
      rw [← sum_div, ortho, ZMod.card]
      by_cases h : z = -x <;> simp [add_eq_zero_iff_eq_neg, h, NeZero.ne (Q : ℂ)]

/-- Squared dyadic QFT takes the normalized two-point input to the all-zero/all-one cat state. -/
theorem qft_sq_cat_state (n : ℕ) (hn : 1 ≤ n) :
    let Q := 2 ^ n
    let ket := fun (a x : ZMod Q) => if x = a then (1 : ℂ) else 0
    (qftMat Q ^ 2).mulVec (fun x => (ket 0 x + ket 1 x) / (Real.sqrt 2 : ℂ)) =
      fun x => (ket 0 x + ket ((Q - 1 : ℕ) : ZMod Q) x) / (Real.sqrt 2 : ℂ) := by
  let Q := 2 ^ n
  have hQ : 2 ≤ Q := by exact Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hlast : ((Q - 1 : ℕ) : ZMod Q) = -1 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show Q ≠ 0 by omega)
    generalize Q = q at hr ⊢
    subst q
    simpa [ZMod.val_neg_one] using (ZMod.natCast_zmod_val (-1 : ZMod (r + 1)))
  funext x
  dsimp only
  rw [pow_two, Matrix.mulVec, dotProduct]
  simp only [qft_sq_eq_negation, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  simp only [neg_eq_iff_eq_neg, neg_zero, ← hlast]
  rfl

/-! ## McCormick relaxation and the continuous hyperbola hull -/

section BinaryRelaxation

variable {R : Type*} [Field R]

/-- Binary place-value sum, viewed as a linear functional on relaxed bits. -/
noncomputable def binaryValue {m : ℕ} : (Fin m → R) →ₗ[R] R :=
  ∑ i : Fin m, (2 : R) ^ i.val • LinearMap.proj i

/-- Schoolbook product sum, giving weight `2^(i+j)` to the lifted product at `(i,j)`. -/
noncomputable def productValue {m : ℕ} : (Fin m × Fin m → R) →ₗ[R] R :=
  ∑ ij : Fin m × Fin m, (2 : R) ^ (ij.1.val + ij.2.val) • LinearMap.proj ij

/-- The two endpoint positions of a binary operand. -/
def pinnedBit {m : ℕ} (i : Fin m) : Prop := i.val = 0 ∨ i.val + 1 = m

/-- Endpoint membership is decidable from the bit index and operand width. -/
instance decidablePinnedBit {m : ℕ} (i : Fin m) : Decidable (pinnedBit i) :=
  inferInstanceAs (Decidable (i.val = 0 ∨ i.val + 1 = m))

/-- Bit assignment for the smallest odd operand with its top bit set. -/
def lowerBits {m : ℕ} (i : Fin m) : R := if pinnedBit i then 1 else 0

private def outerBits {m : ℕ} (a b : Fin m → R) (ij : Fin m × Fin m) := a ij.1 * b ij.2

private theorem value_bits {m : ℕ} (a : Fin m → R) :
    binaryValue a = ∑ i, 2 ^ i.val * a i := by simp [binaryValue]

private theorem value_products {m : ℕ} (z : Fin m × Fin m → R) :
    productValue z = ∑ i, ∑ j, 2 ^ (i.val + j.val) * z (i, j) := by
  simp [productValue, Fintype.sum_prod_type]

private theorem value_outer {m : ℕ} (a b : Fin m → R) :
    productValue (outerBits a b) = binaryValue a * binaryValue b := by
  rw [value_products, value_bits, value_bits, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [outerBits, pow_add]
  ring

private theorem value_ones (m : ℕ) : binaryValue (1 : Fin m → R) = 2 ^ m - 1 := by
  rw [value_bits]
  simp only [Pi.one_apply, mul_one, Fin.sum_univ_eq_sum_range]
  simpa only [show (2 : R) - 1 = 1 by ring, mul_one] using (geom_sum_mul (2 : R) m)

private theorem value_lower {m : ℕ} (hm : 3 ≤ m) :
    binaryValue (lowerBits : Fin m → R) = 2 ^ (m - 1) + 1 := by
  let lo : Fin m := ⟨0, by omega⟩
  let hi : Fin m := ⟨m - 1, by omega⟩
  have hh : hi ≠ lo := by intro h; have := congrArg Fin.val h; dsimp [hi, lo] at this; omega
  have hpin (i : Fin m) : pinnedBit i ↔ i = lo ∨ i = hi := by
    simp only [pinnedBit, Fin.ext_iff, lo, hi]
    omega
  rw [value_bits]
  calc
    _ = ∑ i : Fin m, ((if i = hi then (2 : R) ^ hi.val else 0) + (if i = lo then 1 else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases hl : i = lo
      · subst i; simp [lowerBits, hpin, hh.symm, lo]
      · by_cases ht : i = hi <;> simp [lowerBits, hpin, hl, ht, hh]
    _ = _ := by simp [sum_add_distrib, hi]

variable [LinearOrder R] [IsStrictOrderedRing R]

private theorem binary_endpoints {m : ℕ} (hm : 3 ≤ m) :
    0 < (2 : R) ^ (m - 1) + 1 ∧ (2 : R) ^ (m - 1) + 1 < 2 ^ m - 1 := by
  have h : (2 : R) ^ 2 ≤ 2 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  nth_rw 3 [show m = (m - 1) + 1 by omega]
  rw [pow_succ]
  constructor <;> linarith

/-- Sharp lower bound for the binary LP. The two McCormick upper bounds control pinned products. -/
theorem mccormick_binary_lp_lower {m : ℕ} (hm : 3 ≤ m) (a b : Fin m → R)
    (z : Fin m × Fin m → R) (N : R)
    (hp : ∀ i, pinnedBit i → a i = 1 ∧ b i = 1)
    (hz : ∀ i j, z (i,j) ≤ if pinnedBit i ∨ pinnedBit j then min (a i) (b j)
      else (a i + b j) / 2) (hN : productValue z = N) :
    let l := (2 : R) ^ (m - 1) + 1
    let u := (2 : R) ^ m - 1
    2 * (N + l * u) / (l + u) ≤ binaryValue a + binaryValue b := by
  let f : Fin m → R := lowerBits
  let e : Fin m → R := 1
  let bound := outerBits a (e + f) + outerBits (e + f) b - outerBits f e - outerBits e f
  have hpoint (i j : Fin m) : (2 : R) * z (i,j) ≤ bound (i,j) := by
    have hij := hz i j
    by_cases h : pinnedBit i <;> by_cases h' : pinnedBit j <;>
      simp [bound, outerBits, f, e, lowerBits, h, h', hp] at hij ⊢ <;> linarith
  have hsum : productValue ((2 : R) • z) ≤ productValue bound := by
    rw [value_products, value_products]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hpoint i j) (by positivity)
  simp only [map_smul, smul_eq_mul, hN, bound, map_sub, map_add, value_outer,
    f, e, value_ones, value_lower hm] at hsum
  obtain ⟨hl, hlu⟩ := binary_endpoints (R := R) hm
  apply (div_le_iff₀ (by linarith)).mpr
  linarith only [hsum]

/-- Explicit mixture of the two integral endpoint assignments. All constraints and both objective
values hold over any ordered field, including the rationals and the reals. -/
theorem mccormick_binary_lp_tight {m : ℕ} (hm : 3 ≤ m) (N : R) :
    let l := (2 : R) ^ (m - 1) + 1
    let u := (2 : R) ^ m - 1
    let t := (N - l ^ 2) / (u ^ 2 - l ^ 2)
    let f : Fin m → R := lowerBits
    let a := (1 - t) • f + t • (1 : Fin m → R)
    let b := a
    let z : Fin m × Fin m → R := (1 - t) • (fun ij => f ij.1 * f ij.2) + t • 1
    l ^ 2 ≤ N → N ≤ u ^ 2 →
    t ∈ Set.Icc 0 1 ∧
    (∀ i, a i ∈ Set.Icc 0 1 ∧ b i ∈ Set.Icc 0 1 ∧ (pinnedBit i → a i = 1 ∧ b i = 1)) ∧
    (∀ i j, max 0 (a i + b j - 1) ≤ z (i,j) ∧ z (i,j) ≤ min (a i) (b j)) ∧
    productValue z = N ∧ binaryValue a + binaryValue b = 2 * (N + l * u) / (l + u) ∧
    (binaryValue a - binaryValue b) ^ 2 = 0 := by
  intro l u t f a b z hlo hhi
  obtain ⟨hl, hlu⟩ := binary_endpoints (R := R) hm
  change 0 < l at hl
  change l < u at hlu
  have hden : 0 < u ^ 2 - l ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hlu) (show 0 < u+l by linarith)]
  have ht : t ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le, (div_le_one hden).mpr (by linarith)⟩
  have htN : t * (u ^ 2 - l ^ 2) = N - l ^ 2 := div_mul_cancel₀ _ hden.ne'
  have hv : binaryValue a = (1 - t) * l + t * u := by
    simp [a, f, l, u, value_lower hm, value_ones]
  have hone : (1 : Fin m × Fin m → R) = outerBits 1 1 := by ext; simp [outerBits]
  have hvz : productValue z = (1-t) * l ^ 2 + t * u ^ 2 := by
    change productValue ((1-t) • outerBits f f + t • 1) = _
    rw [map_add, map_smul, map_smul, hone, value_outer, value_outer, value_ones, value_lower hm]
    simp only [smul_eq_mul, l, u, sq]
  refine ⟨ht, ?_, ?_, by rw [hvz]; linarith only [htN], ?_, by simp [b]⟩
  · intro i
    by_cases hi : pinnedBit i <;> simp [a, b, f, lowerBits, hi, ht.1, ht.2]
  · intro i j
    by_cases hi : pinnedBit i <;> by_cases hj : pinnedBit j <;>
      simp [a, b, z, f, lowerBits, hi, hj, ht.1, ht.2]
  · rw [show b = a from rfl, hv, eq_div_iff (show l + u ≠ 0 by linarith)]
    linarith only [htN]

/-- At three bits the averaged upper bounds alone allow value 35 with operand sum 10. -/
theorem mccormick_averaged_bound_counterexample :
    let a : Fin 3 → ℚ := ![1, 0, 1]
    let z : Fin 3 × Fin 3 → ℚ := fun ij => (a ij.1 + a ij.2) / 2
    (∀ i, a i ∈ Set.Icc 0 1 ∧ (pinnedBit i → a i = 1)) ∧
    (∀ i j, z (i,j) ≤ (a i + a j) / 2) ∧
    productValue z = 35 ∧ binaryValue a + binaryValue a < 2 * (35 + 5 * 7) / (5 + 7) := by
  intro a z
  refine ⟨?_, fun _ _ => le_rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · norm_num [value_products, Fin.sum_univ_three, a, z, Fin.val_zero, Fin.val_one]
  · norm_num [value_bits, Fin.sum_univ_three, a, Fin.val_zero, Fin.val_one]

end BinaryRelaxation

/-- Positive operands above the hyperbola satisfy AM–GM, with the exact positive gap for
two distinct primes. -/
theorem hyperbola_am_gm_gap {x y N : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : N ≤ x * y)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    2 * Real.sqrt N ≤ x + y ∧
    (p : ℝ) + q - 2 * Real.sqrt ((p : ℝ) * q) = (Real.sqrt q - Real.sqrt p) ^ 2 ∧
    0 < (Real.sqrt q - Real.sqrt p) ^ 2 := by
  have h := Real.sqrt_le_sqrt hxy
  rw [Real.sqrt_mul hx.le] at h
  have hne' : Real.sqrt (q : ℝ) ≠ Real.sqrt (p : ℝ) := by
    intro he
    have h := congrArg (· ^ 2) he
    rw [Real.sq_sqrt (show 0 ≤ (q : ℝ) by exact_mod_cast hq.pos.le), Real.sq_sqrt (show 0 ≤ (p : ℝ) by exact_mod_cast hp.pos.le)] at h
    exact hne (by exact_mod_cast h.symm)
  rw [Real.sqrt_mul (by positivity)]
  exact ⟨by nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, sq_nonneg (Real.sqrt x - Real.sqrt y)],
    by nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sq_sqrt (Nat.cast_nonneg q)],
    sq_pos_of_ne_zero (sub_ne_zero.mpr hne')⟩

private theorem hull_halfplane {S : Set (ℝ × ℝ)} (A B C : ℝ)
    (h : ∀ p ∈ S, C ≤ A * p.1 + B * p.2) {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ S) :
    C ≤ A * p.1 + B * p.2 := by
  apply convexHull_min (t := {v : ℝ × ℝ | C ≤ A * v.1 + B * v.2}) (fun q hq => h q hq) _ hp
  rintro ⟨x, y⟩ hx ⟨z, w⟩ hz a b ha hb hab
  change C ≤ A * x + B * y at hx
  change C ≤ A * z + B * w at hz
  change C ≤ A * (a*x + b*z) + B * (a*y + b*w)
  calc
    C = a*C + b*C := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hz hb)
    _ = _ := by ring

/-- Exact convex hull of the positive hyperbola arc from `(2,N/2)` to `(N/2,2)`,
including the degenerate arc at `N = 4`. -/
theorem hyperbola_convex_hull {N : ℝ} (hN : 4 ≤ N) :
    let U := N / 2
    convexHull ℝ {p : ℝ × ℝ | p.1 ∈ Set.Icc 2 U ∧ p.1 * p.2 = N} =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 2 U ∧ p.2 ∈ Set.Icc 2 U ∧
        N ≤ p.1 * p.2 ∧ p.1 + p.2 ≤ U + 2} := by
  intro U
  let S := {p : ℝ × ℝ | p.1 ∈ Set.Icc 2 U ∧ p.1 * p.2 = N}
  have hu : 2 ≤ U := by dsimp [U]; linarith
  have hN' : 2 * U = N := by dsimp [U]; ring
  have bounds {p : ℝ × ℝ} (hp : p ∈ S) :
      p.2 ∈ Set.Icc 2 U ∧ p.1 + p.2 ≤ U + 2 := by
    obtain ⟨⟨hx, hx'⟩, hprod⟩ := hp
    have hpos : 0 < p.1 := by linarith
    refine ⟨⟨(mul_le_mul_iff_right₀ hpos).mp ?_, (mul_le_mul_iff_right₀ hpos).mp ?_⟩,
      (mul_le_mul_iff_right₀ hpos).mp ?_⟩
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ U by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')]
  ext ⟨x, y⟩
  constructor
  · intro hp
    have line := fun A B C h => hull_halfplane (S := S) A B C h hp
    have hx : x ∈ Set.Icc 2 U := ⟨by simpa using line 1 0 2 (fun p h => by simpa using h.1.1),
      by simpa using line (-1) 0 (-U) (fun p h => by simpa using h.1.2)⟩
    have hy : y ∈ Set.Icc 2 U := ⟨by simpa using line 0 1 2 (fun p h => by simpa using (bounds h).1.1),
      by simpa using line 0 (-1) (-U) (fun p h => by simpa using (bounds h).1.2)⟩
    have chord := line (-1) (-1) (-(U+2)) fun p h => by linarith [(bounds h).2]
    have tangent := line N (x^2) (2*N*x) fun p h => by
      have hprod := h.2
      have hpos := (bounds h).1.1
      rw [← hprod]
      nlinarith only [mul_nonneg (show 0 ≤ p.2 by linarith) (sq_nonneg (p.1 - x))]
    dsimp only at chord tangent
    refine ⟨hx, hy, (mul_le_mul_iff_right₀ (show 0 < x by linarith [hx.1])).mp ?_, by linarith⟩
    linarith only [tangent]
  · rintro ⟨hx, _, hprod, hchord⟩
    have hc := convex_convexHull ℝ S
    have hends : (2, U) ∈ convexHull ℝ S ∧ (U, 2) ∈ convexHull ℝ S :=
      ⟨subset_convexHull ℝ S ⟨⟨le_rfl, hu⟩, hN'⟩,
       subset_convexHull ℝ S ⟨⟨hu, le_rfl⟩, by linarith⟩⟩
    have xseg : x ∈ segment ℝ 2 U := by rwa [segment_eq_Icc hu]
    obtain ⟨a, b, ha, hb, hab, habx⟩ := xseg
    change a*2 + b*U = x at habx
    have top : (x, U+2-x) ∈ convexHull ℝ S := by
      apply hc.segment_subset hends.1 hends.2
      refine ⟨a, b, ha, hb, hab, Prod.ext habx ?_⟩
      change a*U + b*2 = U+2-x
      nlinarith only [habx, congrArg (· * (U+2)) hab]
    have hxpos : 0 < x := by linarith [hx.1]
    have bot : (x, N/x) ∈ convexHull ℝ S :=
      subset_convexHull ℝ S ⟨hx, by change x * (N/x) = N; field_simp⟩
    have hlo : N/x ≤ y := (div_le_iff₀ hxpos).mpr (by linarith)
    have hhi : y ≤ U+2-x := by linarith
    have yseg : y ∈ segment ℝ (N/x) (U+2-x) := by
      rw [segment_eq_Icc (hlo.trans hhi)]
      exact ⟨hlo, hhi⟩
    obtain ⟨c, e, hc', he, hce, hcey⟩ := yseg
    apply hc.segment_subset bot top
    refine ⟨c, e, hc', he, hce, Prod.ext ?_ hcey⟩
    change c*x + e*x = x
    rw [← add_mul, hce, one_mul]

/-! ## Sparse cost crossover and single-fold roots -/

/-- Positive sparse and dense cost models cross at total weight `d^(5/4)`. -/
theorem sparse_wiedemann_beats_omega94 {c₀ d : ℝ} (hc : 0 < c₀) (hd : 0 < d) (w : ℝ) :
    2 * c₀ < (9 / 4) * c₀ ∧ (d * w < d ^ (9 / 4 : ℝ) ↔ w < d ^ (5 / 4 : ℝ)) := by
  refine ⟨by linarith, ?_⟩
  rw [show (9 / 4 : ℝ) = 1 + 5 / 4 by norm_num, Real.rpow_add hd, Real.rpow_one,
    mul_lt_mul_iff_right₀ hd]

open Polynomial in
/-- A squared integer linear factor multiplied by the first `d` odd half-integer factors. -/
noncomputable def singlefoldPolynomial (R : Type*) [CommRing R] (H : ℤ) (d : ℕ) : R[X] :=
  (X - C (H : R)) ^ 2 * ∏ j ∈ range d, (C 2 * X - C (2 * (j : R) + 1))

/-- The polynomial has precisely one integer root and exactly `d+1` distinct real roots. -/
theorem singlefold_unique_int_unbounded_real_roots (H : ℤ) (d : ℕ) :
    (∀ z : ℤ, (singlefoldPolynomial ℤ H d).eval z = 0 ↔ z = H) ∧
    ∃ roots : Finset ℝ, roots.card = d + 1 ∧
      ∀ z : ℝ, (singlefoldPolynomial ℝ H d).eval z = 0 ↔ z ∈ roots := by
  classical
  have evalRoots (R : Type) [CommRing R] [IsDomain R] (z : R) :
      (singlefoldPolynomial R H d).eval z = 0 ↔
        z = H ∨ ∃ j ∈ range d, 2 * z = 2 * (j : R) + 1 := by
    simp [singlefoldPolynomial, Polynomial.eval_prod, prod_eq_zero_iff, sub_eq_zero]
  constructor
  · intro z
    rw [evalRoots]
    push_cast
    constructor
    · rintro (h | ⟨j, _, hj⟩) <;> omega
    · exact Or.inl
  · let half := fun j : ℕ => (j : ℝ) + 1 / 2
    have inj : Function.Injective half := by
      intro i j h
      exact_mod_cast add_right_cancel h
    have disj : (H : ℝ) ∉ (range d).image half := by
      rintro h
      obtain ⟨j, _, hj⟩ := mem_image.mp h
      have h : 2 * (H : ℝ) = 2 * (j : ℝ) + 1 := by dsimp [half] at hj; linarith
      have : 2 * H = 2 * (j : ℤ) + 1 := by exact_mod_cast h
      omega
    refine ⟨insert (H : ℝ) ((range d).image half), by simp [disj, card_image_of_injective _ inj], ?_⟩
    intro z
    rw [evalRoots, mem_insert, mem_image]
    apply or_congr_right
    exact exists_congr fun j => and_congr_right fun _ => by dsimp [half]; constructor <;> intro h <;> linarith

#print axioms pow_two_mul_idempotent_mod
#print axioms two_pow_parity_exponent_mod
#print axioms two_pow_parity_exponent_residue
#print axioms lsb_binary_modexp_eq_parity
#print axioms parity_exponent_width_le
#print axioms canonical_minFac_mod3
#print axioms mod7_base_two_lsb_mod3
#print axioms order_finding_base_residues
#print axioms order_dvd_seven_pow
#print axioms order_finding_mod3_parity
#print axioms order_finding_two_call_mod3
#print axioms qftMat_apply
#print axioms qft_sq_eq_negation
#print axioms qft_sq_cat_state
#print axioms mccormick_binary_lp_lower
#print axioms mccormick_binary_lp_tight
#print axioms mccormick_averaged_bound_counterexample
#print axioms hyperbola_am_gm_gap
#print axioms hyperbola_convex_hull
#print axioms sparse_wiedemann_beats_omega94
#print axioms singlefold_unique_int_unbounded_real_roots

end ShorResearch.QuantumDepthAndLpBarriers
