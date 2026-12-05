import ShorResearch.WhiteBoxAlgebraBarriers
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Doubling the readout grid

Splitting the time exponent by parity turns a hybrid sum into two quadratic
Fourier transforms. Fourier inversion composes successive splits and computes
the overlaps of their rows. The counting results use CRT coordinates.
-/

namespace ShorResearch.DoublingRenormalization

open Finset Matrix ShorResearch.WhiteBoxAlgebraBarriers
open private residueChar residueChar_nat residueChar_val residueChar_scaled residueChar_conj
  residueChar_primitive sum_residues normSq_sum from ShorResearch.WhiteBoxAlgebraBarriers

/-- One doubling step with an arbitrary complex weight on the odd exponents. -/
noncomputable def doublingOp (N : ℕ) (a : (ZMod N)ˣ) (w : ℂ) (c t : ZMod N) : ℂ :=
  (quadPhaseFourier N c (-t) + w * quadPhaseFourier N (c * ↑a) (-t)) / 2

/-- The entry at row `c` and column `t` for readout bin `y` on the grid of size `Q`. -/
noncomputable def doublingEntry (N Q : ℕ) (a : (ZMod N)ˣ) (y : ℕ) (c t : ZMod N) : ℂ :=
  doublingOp N a (addChar Q (-(y : ℤ))) c t

private theorem orthogonal {N : ℕ} [NeZero N] (z : ZMod N) :
    ∑ t, residueChar N (t * z) = if z = 0 then (N : ℂ) else 0 := by
  simpa [ZMod.card] using AddChar.sum_mulShift z (residueChar_primitive N)

private theorem quad_kernel {N : ℕ} [NeZero N] (c t : ZMod N) :
    quadPhaseFourier N c (-t) = (N : ℂ)⁻¹ * ∑ z, residueChar N (c*z^2) *
      residueChar N (-(t*z)) := by
  simp only [quadPhaseFourier, residueChar_val, neg_mul, AddChar.map_add_eq_mul]
  rw [sum_residues (fun z => residueChar N (c*z^2) * residueChar N (-(t*z)))]

private theorem quad_inversion {N : ℕ} [NeZero N] (c x : ZMod N) :
    ∑ t, quadPhaseFourier N c (-t) * residueChar N (t*x) = residueChar N (c*x^2) := by
  simp_rw [quad_kernel, mul_assoc, sum_mul, mul_assoc]
  have join (t z : ZMod N) : residueChar N (-(t*z)) * residueChar N (t*x) =
      residueChar N (t*(x-z)) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [join]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, orthogonal]
  simp [sub_eq_zero, mul_ite, sum_ite_eq]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]

private theorem doubling_eval {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) (w : ℂ) (c x : ZMod N) :
    ∑ t, doublingOp N a w c t * residueChar N (t*x) =
      (residueChar N (c*x^2) + w * residueChar N (c*↑a*x^2)) / 2 := by
  simp only [doublingOp, div_mul_eq_mul_div, ← sum_div, add_mul, mul_assoc, sum_add_distrib,
    ← mul_sum, quad_inversion]

private theorem phase_pow (Q x y : ℕ) :
    addChar Q (-(y : ℤ)) ^ x = addChar Q (-((x*y : ℕ) : ℤ)) := by
  rw [addChar, ← Complex.exp_nat_mul, addChar]
  congr 1
  push_cast
  ring

private theorem phase_half {L : ℕ} (hL : 0 < L) (y : ℕ) :
    addChar (2*L) (-(y : ℤ)) ^ 2 = addChar L (-((y % L : ℕ) : ℤ)) := by
  let : NeZero L := ⟨hL.ne'⟩
  have hn (n : ℕ) : addChar L (-(n : ℤ)) = starRingEnd ℂ (residueChar L n) := by
    rw [residueChar_nat, addChar, addChar, ← Complex.exp_conj]
    congr 1
    simp [map_ofNat]
  calc
    _ = addChar L (-(y : ℤ)) := by
      rw [phase_pow]
      unfold addChar
      congr 1
      push_cast
      ring
    _ = _ := by rw [hn, hn]; simp

private theorem korobov_phase {N : ℕ} [NeZero N] (Q : ℕ) (a : (ZMod N)ˣ) (c y : ℕ) :
    korobovSum N Q a c y = (Q : ℂ)⁻¹ * ∑ x ∈ range Q,
      residueChar N ((c : ZMod N) * (a : ZMod N)^x) * addChar Q (-(y : ℤ))^x := by
  unfold korobovSum
  simp_rw [residueChar_scaled, Units.val_pow_eq_pow_val, phase_pow]
  unfold addChar
  congr 1
  apply sum_congr rfl
  intro x _
  congr 2
  push_cast
  ring

private theorem sum_parity (L : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ range (2*L), f x = ∑ u ∈ range L, (f (2*u) + f (2*u+1)) := by
  induction L with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

/-- Splitting the hybrid sum into even and odd exponents gives the exact doubling matrix. -/
theorem korobov_double {N L : ℕ} [NeZero N] (hL : 0 < L) (a : (ZMod N)ˣ) (c y : ℕ) :
    korobovSum N (2*L) a c y = ∑ t : ZMod N, doublingEntry N (2*L) a y c t *
      korobovSum N L a t.val (y % L) := by
  let w := addChar (2*L) (-(y : ℤ))
  rw [korobov_phase, sum_parity]
  simp only [korobov_phase, doublingEntry, ZMod.natCast_zmod_val, ← phase_half hL,
    mul_sum, ← mul_assoc]
  rw [sum_comm]
  change _ = ∑ u ∈ range L, ∑ t, doublingOp N a w c t *
    (L : ℂ)⁻¹ * residueChar N (t * (a : ZMod N)^u) * (w^2)^u
  have regroup (u : ℕ) (t : ZMod N) :
      doublingOp N a w c t * (L : ℂ)⁻¹ * residueChar N (t * (a : ZMod N)^u) * (w^2)^u =
      (L : ℂ)⁻¹ * ((w^2)^u * (doublingOp N a w c t * residueChar N (t * (a : ZMod N)^u))) := by ring
  simp_rw [regroup, ← mul_sum, doubling_eval]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro u _
  simp only [Nat.cast_mul, Nat.cast_ofNat, _root_.mul_inv_rev, pow_succ, ← pow_mul,
    show (c : ZMod N)*((a : ZMod N)^(2*u)*↑a) =
      c*↑a*(a : ZMod N)^(2*u) by ring]
  dsimp [w]
  ring_nf

private theorem doubling_mul_chirp {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) (w : ℂ)
    (c d s : ZMod N) :
    ∑ t, doublingOp N a w c t * quadPhaseFourier N (t*d) (-s) =
      (N : ℂ)⁻¹ * ∑ z, ((residueChar N (c*(d*z^2)^2) +
        w * residueChar N (c*↑a*(d*z^2)^2)) / 2) * residueChar N (-(s*z)) := by
  simp_rw [quad_kernel, mul_assoc, mul_left_comm (doublingOp ..) (N : ℂ)⁻¹, mul_sum,
    ← mul_assoc (doublingOp ..), ← mul_sum]
  rw [sum_comm]
  simp_rw [← sum_mul, doubling_eval]
  simp only [mul_assoc]

/-- Two successive doubling steps have an entry given by four complete quartic sums. -/
theorem doubling_two_step_quartic {N L : ℕ} [NeZero N] (hL : 0 < L)
    (a : (ZMod N)ˣ) (y : ℕ) (c s : ZMod N) :
    ∑ t, doublingEntry N (4*L) a y c t * doublingEntry N (2*L) a (y % (2*L)) t s =
      (4 * N : ℂ)⁻¹ * ∑ j ∈ range 4, addChar (4*L) (-((j*y : ℕ) : ℤ)) *
        ∑ z : ZMod N, addChar N ((c * (a : ZMod N)^j * z^4 - s*z).val : ℤ) := by
  let w := addChar (4*L) (-(y : ℤ))
  have hw : w^2 = addChar (2*L) (-((y % (2*L) : ℕ) : ℤ)) := by
    simpa only [w, show 2*(2*L) = 4*L by omega] using phase_half (L := 2*L) (by omega) y
  change (∑ t, doublingOp N a w c t * ((quadPhaseFourier N t (-s) +
    addChar (2*L) _ * quadPhaseFourier N (t*↑a) (-s)) / 2)) = _
  rw [← hw]
  simp only [mul_div_assoc', mul_add, mul_left_comm (doublingOp ..) (w^2),
    ← sum_div, sum_add_distrib, ← mul_sum]
  rw [show (∑ t, doublingOp N a w c t * quadPhaseFourier N t (-s)) = _ from
    (by simpa only [mul_one] using doubling_mul_chirp a w c 1 s), doubling_mul_chirp]
  simp_rw [← phase_pow, residueChar_val, sub_eq_add_neg, AddChar.map_add_eq_mul]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, mul_one, pow_one,
    _root_.mul_inv_rev]
  simp only [← pow_mul, mul_pow, mul_assoc]
  simp only [mul_sum, ← sum_add_distrib]
  dsimp [w]
  rw [sum_div]
  apply sum_congr rfl
  intro z _
  ring_nf

/-- A weighted map on a finite set, with its weight in the column of its image. -/
def fiberMat {ι : Type*} [DecidableEq ι] (φ : ι → ι) (b : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => if φ i = j then b i else 0

/-- The diagonal Gram entry is the total squared weight of the corresponding fiber. -/
theorem fiberMat_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ι) (b : ι → ℂ) :
    (fiberMat φ b).conjTranspose * fiberMat φ b =
      diagonal (fun j => ∑ i, if φ i = j then ((‖b i‖ ^ 2 : ℝ) : ℂ) else 0) := by
  ext j k
  by_cases h : j = k
  · subst k
    rw [diagonal_apply_eq, Matrix.mul_apply]
    apply sum_congr rfl
    intro i _
    by_cases hi : φ i = j <;> simp [fiberMat, hi, mul_comm, Complex.sq_norm, Complex.mul_conj]
  · rw [diagonal_apply_ne _ h, Matrix.mul_apply]
    apply sum_eq_zero
    intro i _
    by_cases hi : φ i = j <;> simp [fiberMat, hi, h]

private theorem fiber_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ι) (k : ℕ) :
    (fiberMat T (fun _ => 1))^k = fiberMat T^[k] (fun _ => 1) := by
  induction k with
  | zero => apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [fiberMat, h]
  | succ k ih =>
    rw [pow_succ', ih]
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, fiberMat, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
      ite_true, Function.iterate_succ_apply]
    split <;> simp_all

/-- The trace of the unweighted pullback counts the fixed points of the iterate. -/
theorem fiberMat_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ι) (k : ℕ) :
    trace ((fiberMat T (fun _ => 1))^k) = ((univ.filter (fun i : ι => T^[k] i = i)).card : ℂ) := by
  simp [fiber_pow, Matrix.trace, fiberMat, sum_boole]

/-- The squared Gram trace counts ordered pairs with equal image. -/
theorem fiberMat_mixed_trace_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ι) :
    trace (((fiberMat T (fun _ => 1)).conjTranspose * fiberMat T (fun _ => 1))^2) =
      ∑ j : ι, ((univ.filter (fun i : ι => T i = j)).card : ℂ)^2 := by
  simp [fiberMat_gram, diagonal_pow, Matrix.trace, sum_boole]

/-- An additive exponent supplied to a multiplicative homomorphism evaluates by powering. -/
theorem hom_nat_eval {M : Type*} [Monoid M] (f : ℕ → M)
    (h0 : f 0 = 1) (hadd : ∀ i j, f (i+j) = f i * f j) (e : ℕ) : f e = f 1 ^ e := by
  induction e with
  | zero => simpa using h0
  | succ e ih => rw [hadd, ih, pow_succ]

/-- Composition of affine maps represented by their linear and constant coefficients. -/
def geomPairMul {R : Type*} [Ring R] (u v : R × R) : R × R :=
  (u.1 * v.1, u.2 + u.1 * v.2)

/-- The affine power of the pair consisting of the base and unit translation. -/
def geomPairPow {R : Type*} [Ring R] (b : R) : ℕ → R × R
  | 0 => (1, 0)
  | k+1 => geomPairMul (geomPairPow b k) (b, 1)

/-- The translation component telescopes in any ring, including at a nonunit denominator. -/
theorem geomPair_pow {R : Type*} [Ring R] (b : R) (Q : ℕ) :
    (1-b) * (geomPairPow b Q).2 = 1-b^Q := by
  suffices (geomPairPow b Q).1 = b^Q ∧ (1-b) * (geomPairPow b Q).2 = 1-b^Q from this.2
  induction Q with
  | zero => simp [geomPairPow]
  | succ k ih =>
    simp only [geomPairPow, geomPairMul, ih.1, mul_one, mul_add, ih.2, sub_mul, one_mul,
      ← pow_succ', ← pow_succ, true_and]
    abel

private theorem crt_sum {p q : ℕ} [NeZero p] [NeZero q] (h : p.Coprime q)
    (f : ZMod (p*q) → ℕ) (g : ZMod p → ℕ) (v : ZMod q → ℕ)
    (hf : ∀ x, f x = g ((ZMod.chineseRemainder h x).1) * v ((ZMod.chineseRemainder h x).2)) :
    ∑ x, f x = (∑ x, g x) * ∑ y, v y := by
  rw [Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv f (fun x => g x.1 * v x.2) hf,
    Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul]

private theorem crt_count {p q : ℕ} [NeZero p] [NeZero q] (h : p.Coprime q)
    (P : ZMod (p*q) → Prop) (G : ZMod p → Prop) (V : ZMod q → Prop)
    [DecidablePred P] [DecidablePred G] [DecidablePred V]
    (hf : ∀ x, P x ↔ G ((ZMod.chineseRemainder h x).1) ∧ V ((ZMod.chineseRemainder h x).2)) :
    (univ.filter P).card = (univ.filter G).card * (univ.filter V).card := by
  simp only [card_filter]
  apply crt_sum h
  intro x
  have hx := hf x
  split_ifs <;> simp_all

private theorem prime_square_fiber {p : ℕ} [Fact p.Prime] (hp : Odd p) (x : ZMod p) :
    (univ.filter (fun z : ZMod p => z^2 = x^2)).card = if x = 0 then 1 else 2 := by
  have hf : univ.filter (fun z : ZMod p => z^2 = x^2) = {x, -x} := by
    ext z
    simp [sq_eq_sq_iff_eq_or_eq_neg]
  rw [hf]
  split_ifs with hx
  · simp [hx]
  · have htwo : IsUnit (2 : ZMod p) := by
      simpa using (ZMod.isUnit_iff_coprime 2 p).2 hp.coprime_two_left
    have hne : x ≠ -x := by
      intro he
      apply hx
      apply htwo.mul_right_inj.mp
      simpa [two_mul, ← eq_neg_iff_add_eq_zero] using (eq_neg_iff_add_eq_zero.mp he)
    simp [hne]

private theorem prime_square_image {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    2 * (univ.image (fun z : ZMod p => z^2)).card = p+1 := by
  let S := univ.image (fun z : ZMod p => z^2)
  have hz : 0 ∈ S := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have hf (x) (hx : x ∈ S) : (univ.filter (fun z : ZMod p => z^2 = x)).card +
      (if x = 0 then 1 else 0) = 2 := by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    rw [prime_square_fiber hp]
    by_cases hu : u = 0 <;> simp [hu]
  have total := sum_congr (s₁ := S) rfl hf
  rw [sum_add_distrib, ← card_eq_sum_card_image, card_univ, ZMod.card, sum_ite_eq',
    ite_eq_left hz, sum_const, nsmul_eq_mul] at total
  simpa [S, mul_comm] using total.symm

private theorem prime_square_collisions {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    ∑ x : ZMod p, (univ.filter (fun z : ZMod p => z^2 = x)).card ^ 2 = 2*p-1 := by
  let n (x : ZMod p) := (univ.filter (fun z : ZMod p => z^2 = x)).card
  have h (x : ZMod p) : n x ^ 2 = ∑ z ∈ univ.filter (fun z : ZMod p => z^2 = x), n (z^2) := by
    rw [sum_eq_card_nsmul (b := n x) (fun z hz => congrArg n (mem_filter.mp hz).2)]
    simp [n, sq]
  change ∑ x, n x ^ 2 = _
  simp_rw [h]
  rw [sum_fiberwise]
  simp only [n, prime_square_fiber hp]
  rw [sum_ite]
  simp [ZMod.card, filter_ne', filter_eq', Nat.sub_mul]
  have := (Fact.out : p.Prime).pos
  omega

section Semiprime

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- CRT gives the exact number of squares modulo the product of distinct odd primes. -/
theorem semiprime_squares_card (hp : Odd p) (hq : Odd q) (hne : p ≠ q) :
    4 * (univ.image (fun z : ZMod (p*q) => z^2)).card = (p+1)*(q+1) := by
  let h := (Nat.coprime_primes Fact.out Fact.out).2 hne
  let e := ZMod.chineseRemainder h
  let S (n : ℕ) [NeZero n] := univ.image (fun z : ZMod n => z^2)
  have H := crt_count h (· ∈ S (p*q)) (· ∈ S p) (· ∈ S q) (fun x => by
    change x ∈ S (p*q) ↔ (e x).1 ∈ S p ∧ (e x).2 ∈ S q
    simp only [S, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨(e z).1, by simp⟩, ⟨(e z).2, by simp⟩⟩
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      exact ⟨e.symm (u,v), e.injective (by simp [hu, hv])⟩)
  simp only [filter_mem_eq_inter, univ_inter] at H
  change 4 * (S (p*q)).card = _
  rw [H, ← prime_square_image hp, ← prime_square_image hq]
  dsimp [S]
  ring

/-- The square-image count determines the sum of the two prime factors. -/
theorem semiprime_factor_sum_from_squares (hp : Odd p) (hq : Odd q) (hne : p ≠ q) :
    4 * (univ.image (fun z : ZMod (p*q) => z^2)).card = p*q+p+q+1 := by
  rw [semiprime_squares_card hp hq hne]
  ring

/-- The collision count for squaring is the product of the two local mixed traces. -/
theorem semiprime_squaring_mixed_trace (hp : Odd p) (hq : Odd q) (hne : p ≠ q) :
    ∑ x : ZMod (p*q), (univ.filter (fun z : ZMod (p*q) => z^2 = x)).card^2 =
      (2*p-1)*(2*q-1) := by
  let h := (Nat.coprime_primes Fact.out Fact.out).2 hne
  let e := ZMod.chineseRemainder h
  rw [← prime_square_collisions hp, ← prime_square_collisions hq]
  apply crt_sum h
  intro x
  rw [← mul_pow]
  congr 1
  apply crt_count h
  intro z
  rw [← e.injective.eq_iff, map_pow, Prod.ext_iff]
  rfl

/-- The mixed trace and the modulus determine the sum of the factors. -/
theorem semiprime_mixed_trace_recovers_sum :
    (2*p-1)*(2*q-1) + 2*(p+q) = 4*(p*q)+1 := by
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  zify [show 1 ≤ 2*p by omega, show 1 ≤ 2*q by omega]
  ring

end Semiprime

private theorem prime_dvd_small_choose {p n k : ℕ} [Fact p.Prime] (hn : p ∣ n)
    (hk : 0 < k) (hlt : k < p) : p ∣ n.choose k := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  rw [Nat.mod_eq_zero_of_dvd hn, Nat.mod_eq_of_lt hlt, Nat.choose_eq_zero_of_lt hk, zero_mul] at h
  exact Nat.modEq_zero_iff_dvd.mp h

/-- The first binomial coefficient that survives modulo the semiprime reveals its larger factor. -/
theorem frobenius_binomial_witness {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p < q) :
    Nat.gcd (p*q) ((p*q).choose p) = q ∧ ∀ k, 1 ≤ k → k < p → p*q ∣ (p*q).choose k := by
  have hcop := (Nat.coprime_primes Fact.out Fact.out).2 hpq.ne
  have hl : (p*q).choose p ≡ q [MOD p] := by
    simpa using Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := q) (b := 1)
  constructor
  · apply Nat.gcd_mul_of_coprime_of_dvd
    · exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2
        (fun h => ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hcop) ((hl.dvd_iff dvd_rfl).1 h))
    · exact prime_dvd_small_choose (dvd_mul_left q p) (Fact.out : p.Prime).pos hpq
  · intro k hk hlt
    exact hcop.mul_dvd_of_dvd_of_dvd (prime_dvd_small_choose (dvd_mul_right p q) hk hlt)
      (prime_dvd_small_choose (dvd_mul_left q p) hk (hlt.trans hpq))

private theorem cyclic_root_count {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsCyclic G]
    (n : ℕ) : (univ.filter (fun x : G => x^n = 1)).card = n.gcd (Fintype.card G) := by
  let d := n.gcd (Fintype.card G)
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_right n Fintype.card_pos).ne'
  have hf : ∀ x : G, x^n = 1 ↔ x^d = 1 := fun x => by
    simp only [← orderOf_dvd_iff_pow_eq_one, d, Nat.dvd_gcd_iff, orderOf_dvd_card, and_true]
  simp_rw [hf]
  rw [← sum_card_orderOf_eq_card_pow_eq_one hd]
  apply Eq.trans _ (Nat.sum_totient d)
  apply sum_congr rfl
  intro m hm
  exact IsCyclic.card_orderOf_eq_totient ((Nat.dvd_of_mem_divisors hm).trans (Nat.gcd_dvd_right ..))

private theorem prime_fixed_count {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (univ.filter (fun z : ZMod p => z^(n+1) = z)).card = 1+n.gcd (p-1) := by
  let U := univ.filter (fun u : (ZMod p)ˣ => u^n = 1)
  let S := U.image Units.val
  have hs : 0 ∉ S := by simp [S]
  have hf : univ.filter (fun z : ZMod p => z^(n+1) = z) = insert 0 S := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert, S, U, mem_image, pow_succ]
    constructor
    · intro he
      by_cases hz : z = 0
      · exact Or.inl hz
      · right
        refine ⟨Units.mk0 z hz, Units.ext ?_, rfl⟩
        simpa using (mul_right_cancel₀ hz (he.trans (one_mul z).symm))
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · simp
      · rw [← Units.val_pow_eq_pow_val, hu, Units.val_one, one_mul]
  rw [hf, card_insert_of_notMem hs, card_image_of_injective _ Units.val_injective,
    cyclic_root_count, Fintype.card_units, ZMod.card, add_comm]

/-- Every positive squaring iterate fixes zero and a cyclic group of roots at each prime. -/
theorem semiprime_squaring_fixed_points {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (k : ℕ) (_hk : 1 ≤ k) :
    (univ.filter (fun z : ZMod (p*q) => z^(2^k) = z)).card =
      (1+Nat.gcd (2^k-1) (p-1))*(1+Nat.gcd (2^k-1) (q-1)) := by
  let h := (Nat.coprime_primes Fact.out Fact.out).2 hne
  let e := ZMod.chineseRemainder h
  rw [← prime_fixed_count, ← prime_fixed_count, Nat.sub_add_cancel (Nat.one_le_two_pow)]
  apply crt_count h
  intro z
  rw [← e.injective.eq_iff, map_pow, Prod.ext_iff]
  rfl

/-- The squaring fixed-point counts at 77 and 143 agree for every positive iterate. -/
theorem squaring_zeta_blind_77_143 (k : ℕ) (hk : 1 ≤ k) :
    (univ.filter (fun z : ZMod 77 => z^(2^k) = z)).card =
      (univ.filter (fun z : ZMod 143 => z^(2^k) = z)).card := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [semiprime_squaring_fixed_points (p := 7) (q := 11) (by decide) k hk,
    semiprime_squaring_fixed_points (p := 11) (q := 13) (by decide) k hk]
  have he : Even (2^k) := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
  have ho : Odd (2^k-1) := (Nat.odd_sub Nat.one_le_two_pow).2 (by simpa using he)
  rw [show 13-1 = (7-1)*2 by decide, ho.coprime_two_left.gcd_mul_right_cancel_right]
  exact mul_comm ..

private theorem quad_zero_col {N : ℕ} [NeZero N] (c : ZMod N) :
    quadPhaseFourier N c 0 = (N : ℂ)⁻¹ * ∑ z, residueChar N (c*z^2) := by
  simpa using quad_kernel c 0

private theorem chirp_overlap {N : ℕ} [NeZero N] (d c : ZMod N) :
    ∑ t, quadPhaseFourier N d (-t) * starRingEnd ℂ (quadPhaseFourier N c (-t)) =
      quadPhaseFourier N (d-c) 0 := by
  have hc (t : ZMod N) : starRingEnd ℂ (quadPhaseFourier N c (-t)) =
      (N : ℂ)⁻¹ * ∑ z, residueChar N (-(c*z^2)) * residueChar N (t*z) := by
    rw [quad_kernel]
    simp only [map_mul, map_inv₀, map_natCast, map_sum, residueChar_conj, neg_neg]
  simp_rw [hc, mul_left_comm (quadPhaseFourier N d _) (N : ℂ)⁻¹, mul_sum,
    mul_left_comm (quadPhaseFourier N d _) (residueChar N _), ← mul_sum]
  rw [sum_comm]
  simp_rw [← mul_sum, quad_inversion]
  rw [quad_zero_col]
  simp only [← AddChar.map_add_eq_mul]
  congr 1
  apply sum_congr rfl
  intro z _
  congr 1
  ring

private theorem chirp_energy {N : ℕ} [NeZero N] (c : ZMod N) :
    ∑ t, ‖quadPhaseFourier N c (-t)‖^2 = 1 := by
  have h := chirp_overlap c c
  simp only [sub_self, Complex.mul_conj] at h
  have hz : quadPhaseFourier N 0 0 = 1 := by
    rw [quad_zero_col]
    simp [ZMod.card, Nat.cast_ne_zero.mpr (NeZero.ne N)]
  rw [hz] at h
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re, Complex.sq_norm]
    using congrArg Complex.re h

private theorem row_energy {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) (w : ℂ) (hw : ‖w‖ = 1)
    (c : ZMod N) : ∑ t, ‖doublingOp N a w c t‖^2 =
      (1 + (w * quadPhaseFourier N (c*(↑a-1)) 0).re) / 2 := by
  have term (t : ZMod N) : ‖doublingOp N a w c t‖^2 =
      (‖quadPhaseFourier N c (-t)‖^2 + ‖quadPhaseFourier N (c*↑a) (-t)‖^2 +
        2 * (w * (quadPhaseFourier N (c*↑a) (-t) *
          starRingEnd ℂ (quadPhaseFourier N c (-t)))).re) / 4 := by
    unfold doublingOp
    rw [add_comm, Complex.norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm,
      Complex.normSq_add, Complex.normSq_eq_norm_sq, norm_mul, hw, one_mul,
      Complex.normSq_eq_norm_sq, add_comm (‖_‖^2), mul_assoc]
    norm_num
  simp_rw [term]
  rw [← sum_div, sum_add_distrib, sum_add_distrib, chirp_energy, chirp_energy, ← mul_sum,
    ← Complex.re_sum, ← mul_sum, chirp_overlap, mul_sub, mul_one]
  ring

/-- The squared Frobenius norm counts collisions between the even and odd destinations. -/
theorem doubling_frobenius_normSq {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) (w : ℂ) (hw : ‖w‖ = 1) :
    ∑ c : ZMod N, ∑ t : ZMod N, ‖doublingOp N a w c t‖^2 =
      ((N : ℝ) + ((univ.filter (fun z : ZMod N => (↑a-1)*z^2 = 0)).card : ℝ)*w.re) / 2 := by
  have total : ∑ c : ZMod N, quadPhaseFourier N (c*(↑a-1)) 0 =
      ((univ.filter (fun z : ZMod N => (↑a-1)*z^2 = 0)).card : ℂ) := by
    simp_rw [quad_zero_col, ← mul_sum, mul_assoc]
    rw [sum_comm]
    simp_rw [orthogonal]
    simp [sum_ite, Nat.cast_ne_zero.mpr (NeZero.ne N), mul_comm]
  simp_rw [row_energy a w hw]
  rw [← sum_div, sum_add_distrib, ← Complex.re_sum, ← mul_sum, total]
  simp [ZMod.card, mul_comm]

/-- On a semiprime the two branch destinations coincide at exactly gcd(a − 1, pq) residues. -/
theorem semiprime_doubling_frobenius_normSq {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (a : (ZMod (p*q))ˣ) (w : ℂ) (hw : ‖w‖ = 1) :
    ∑ c, ∑ t, ‖doublingOp (p*q) a w c t‖^2 =
      (((p*q : ℕ) : ℝ) + (Nat.gcd ((a : ZMod (p*q)).val-1) (p*q) : ℝ)*w.re)/2 := by
  let : Fact (1 < p*q) := ⟨(Fact.out : p.Prime).one_lt.trans_le
    (Nat.le_mul_of_pos_right p (Fact.out : q.Prime).pos)⟩
  let n := (a : ZMod (p*q)).val-1
  have hn : (n : ZMod (p*q)) = (a : ZMod (p*q))-1 := by
    simp [n, Nat.cast_sub (ZMod.val_pos.mpr a.ne_zero)]
  let e := ZMod.chineseRemainder ((Nat.coprime_primes Fact.out Fact.out).2 hpq)
  have hker (z : ZMod (p*q)) : (↑a-1)*z^2 = 0 ↔ z ∈ (nsmulAddMonoidHom n).ker := by
    change _ ↔ n • z = 0
    rw [nsmul_eq_mul, hn]
    simp only [← e.injective.eq_iff, map_mul, map_zero, Prod.ext_iff,
      Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero, sq, mul_eq_zero, or_self]
  have count : (univ.filter (fun z : ZMod (p*q) => (↑a-1)*z^2 = 0)).card = n.gcd (p*q) := by
    classical
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have hc := Nat.card_congr (Equiv.subtypeEquivRight hker)
    exact hc.trans ((IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod (p*q)) n).trans
      (by rw [Nat.card_eq_fintype_card, ZMod.card, Nat.gcd_comm]))
  rw [doubling_frobenius_normSq a w hw, count]

private theorem card_unit_residues (N : ℕ) [NeZero N] :
    (univ.filter (fun t : ZMod N => IsUnit t)).card = N.totient := by
  classical
  rw [← ZMod.card_units_eq_totient, ← Fintype.card_subtype]
  exact Fintype.card_congr ⟨fun x => x.2.unit, fun u => ⟨↑u, u.isUnit⟩,
    fun x => Subtype.ext x.2.unit_spec, fun u => Units.ext u.isUnit.unit_spec⟩

/-- A unit row retains this much absolute weight on unit columns after combining both chirps. -/
theorem doubling_unit_row_l1_lower {N : ℕ} [NeZero N] (hodd : Odd N) (a : (ZMod N)ˣ)
    (w : ℂ) (hw : ‖w‖ = 1) (c : ZMod N) (hc : IsUnit c) (ha : IsUnit ((a : ZMod N)-1)) :
    (N.totient : ℝ) / Real.sqrt N - (Real.sqrt N + 1)/2 ≤
      ∑ t ∈ univ.filter (fun t : ZMod N => IsUnit t), ‖doublingOp N a w c t‖ := by
  let m := Real.sqrt N
  have hm : 0 < m := Real.sqrt_pos.2 (Nat.cast_pos.mpr (NeZero.pos N))
  have hm2 : m^2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have flat (d t : ZMod N) (hd : IsUnit d) : ‖quadPhaseFourier N d t‖ = m⁻¹ := by
    have eq := quadPhase_fourier_flat_spectrum (NeZero.pos N) hodd d t hd
    rw [← hm2, ← inv_pow] at eq
    exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hm.le)).1 eq
  have bound (t : ZMod N) : ‖doublingOp N a w c t‖ ≤ m⁻¹ := by
    rw [doublingOp, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (norm_add_le ..).trans
    rw [flat _ _ hc, norm_mul, hw, one_mul, flat _ _ (hc.mul a.isUnit)]
    linarith
  have cross := Complex.abs_re_le_norm (w * quadPhaseFourier N (c*(↑a-1)) 0)
  rw [norm_mul, hw, one_mul, flat _ _ (hc.mul ha)] at cross
  have energy := row_energy a w hw c
  have mass : ∑ t, ‖doublingOp N a w c t‖^2 ≤ (∑ t, ‖doublingOp N a w c t‖) * m⁻¹ := by
    rw [sum_mul]
    exact sum_le_sum fun t _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (bound t) (norm_nonneg _)
  rw [energy] at mass
  have htotal : (m-1)/2 ≤ ∑ t, ‖doublingOp N a w c t‖ := by
    have h := (le_div_iff₀ hm).1 (show ((1-m⁻¹)/2) ≤ (∑ t, ‖doublingOp N a w c t‖)/m by
      rw [div_eq_mul_inv _ m]; linarith [(abs_le.mp cross).1])
    field_simp [hm.ne'] at h
    nlinarith
  have hcnt := card_filter_add_card_filter_not (s := univ) (fun t : ZMod N => IsUnit t)
  rw [card_unit_residues, card_univ, ZMod.card] at hcnt
  have hbad := sum_le_sum (s := univ.filter (fun t : ZMod N => ¬IsUnit t))
    (fun t _ => bound t)
  rw [sum_const, nsmul_eq_mul] at hbad
  have hsplit := sum_filter_add_sum_filter_not univ (fun t : ZMod N => IsUnit t)
    (fun t => ‖doublingOp N a w c t‖)
  have hcR : (N.totient : ℝ) + ((univ.filter (fun t : ZMod N => ¬IsUnit t)).card : ℝ) = N := by
    exact_mod_cast hcnt
  have hh := congrArg (fun x : ℝ => x*m⁻¹) hcR
  change (N.totient : ℝ)/m - (m+1)/2 ≤ _
  rw [← hm2] at hh
  simp only [add_mul, sq, mul_assoc, mul_inv_cancel₀ hm.ne', mul_one] at hh
  rw [div_eq_mul_inv]
  linarith

private noncomputable def synth {N : ℕ} [NeZero N] (v : ZMod N → ℂ) (z : ZMod N) : ℂ :=
  ∑ c, v c * residueChar N (c*z)

/-- Parseval for synthesis with the unnormalized positive character matrix. -/
private theorem synth_energy {N : ℕ} [NeZero N] (v : ZMod N → ℂ) :
    ∑ z, ‖synth v z‖^2 = (N : ℝ)*∑ c, ‖v c‖^2 := by
  have join (i j z : ZMod N) : v i * residueChar N (i*z) *
      starRingEnd ℂ (v j * residueChar N (j*z)) =
      (v i * starRingEnd ℂ (v j)) * residueChar N (z*(i-j)) := by
    rw [map_mul (starRingEnd ℂ), residueChar_conj, show z*(i-j) = i*z + -(j*z) by ring, AddChar.map_add_eq_mul]
    ring
  have he : ∑ z, ((‖synth v z‖^2 : ℝ) : ℂ) = (N : ℂ) * ∑ c, ((‖v c‖^2 : ℝ) : ℂ) := by
    simp_rw [synth, normSq_sum, join]
    rw [sum_comm]
    simp_rw [sum_comm (f := fun z j => _ * residueChar N (z*(_-j))), ← mul_sum, orthogonal]
    simp only [sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, Complex.mul_conj,
      Complex.sq_norm, ← sum_mul]
    rw [mul_comm]
  exact_mod_cast he

private theorem square_fiber_le {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : Odd p) (hq : Odd q) (hpq : p ≠ q) (x : ZMod (p*q)) :
    (univ.filter (fun z : ZMod (p*q) => z^2 = x)).card ≤ 4 := by
  let e := ZMod.chineseRemainder ((Nat.coprime_primes Fact.out Fact.out).2 hpq)
  suffices localBound : ∀ {n : ℕ} [Fact n.Prime], Odd n → ∀ y : ZMod n,
      (univ.filter (fun z : ZMod n => z^2 = y)).card ≤ 2 by
    rw [crt_count _ _ (fun z => z^2 = (e x).1) (fun z => z^2 = (e x).2) (fun z => by
      rw [← e.injective.eq_iff, map_pow, Prod.ext_iff]; rfl)]
    exact Nat.mul_le_mul (localBound hp _) (localBound hq _)
  intro n _ hn y
  by_cases h : ∃ u, u^2 = y
  · obtain ⟨u, rfl⟩ := h
    rw [prime_square_fiber hn]
    split <;> decide
  · rw [filter_eq_empty_iff.mpr (fun z _ he => h ⟨z, he⟩)]
    simp

private theorem square_energy_le {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (h : ∀ x : ZMod N, (univ.filter (fun z : ZMod N => z^2 = x)).card ≤ 4) :
    ∑ z, ‖f (z^2)‖^2 ≤ 4 * ∑ z, ‖f z‖^2 := by
  rw [← sum_fiberwise univ (fun z : ZMod N => z^2) (fun z => ‖f (z^2)‖^2), mul_sum]
  apply sum_le_sum
  intro x _
  rw [sum_eq_card_nsmul (b := ‖f x‖^2) (fun z hz => by rw [(mem_filter.mp hz).2]), nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h x) (sq_nonneg _)

private theorem doubling_energy_le {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) (w : ℂ) (hw : ‖w‖ = 1)
    (h : ∀ x : ZMod N, (univ.filter (fun z : ZMod N => z^2 = x)).card ≤ 4) (v : ZMod N → ℂ) :
    ∑ t, ‖∑ c, v c * doublingOp N a w c t‖^2 ≤ 4 * ∑ c, ‖v c‖^2 := by
  let u (t : ZMod N) := ∑ c, v c * doublingOp N a w c t
  have hu (z : ZMod N) : synth u z =
      (synth v (z^2) + w * synth v (↑a*z^2)) / 2 := by
    simp only [synth, u, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, doubling_eval]
    simp only [mul_div_assoc', mul_add, ← sum_div, sum_add_distrib, mul_assoc,
      mul_left_comm _ w, ← mul_sum]
  have point (z : ZMod N) : ‖synth u z‖^2 ≤ (‖synth v (z^2)‖^2 + ‖synth v (↑a*z^2)‖^2)/2 := by
    rw [hu, norm_div, Complex.norm_ofNat, div_pow]
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (synth v (z^2)) (w*synth v (↑a*z^2))) 2
    rw [norm_mul, hw, one_mul] at hh
    linarith [add_sq_le (a := ‖synth v (z^2)‖) (b := ‖synth v (↑a*z^2)‖)]
  have perm := Equiv.sum_comp (a.mulLeft) (fun z : ZMod N => ‖synth v z‖^2)
  have h₁ := square_energy_le (synth v) h
  have h₂ := square_energy_le (fun z : ZMod N => synth v ((a : ZMod N)*z)) h
  change ∑ z, ‖synth v (↑a*z)‖^2 = _ at perm
  rw [perm] at h₂
  have htot := sum_le_sum (s := univ) (fun z _ => point z)
  rw [← sum_div, sum_add_distrib, synth_energy] at htot
  rw [synth_energy] at h₁ h₂
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (NeZero.pos N) : (0:ℝ) < N)).mp
    (show (N:ℝ) * ∑ t, ‖u t‖^2 ≤ (N:ℝ) * (4 * ∑ c, ‖v c‖^2) by linarith)

/-- Project onto the column space of the approximation. Each orthonormal direction
captures at most four units of energy. -/
private theorem rank_energy_loss {ι : Type*} [Fintype ι] (R B : Matrix ι ι ℂ)
    (hR : ∀ v : ι → ℂ, ∑ t, ‖∑ c, v c * R c t‖^2 ≤ 4 * ∑ c, ‖v c‖^2) :
    (∑ c, ∑ t, ‖R c t‖^2) - 4*(B.rank : ℝ) ≤ ∑ c, ∑ t, ‖R c t - B c t‖^2 := by
  classical
  let e := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm
  let V := (Submodule.span ℂ (Set.range B.col)).map e.toLinearMap
  let b := stdOrthonormalBasis ℂ V
  let col (t : ι) := e (R.col t)
  have dim : Module.finrank ℂ V = B.rank :=
    (e.finrank_map_eq _).trans B.rank_eq_finrank_span_cols.symm
  have colB (t) : e (B.col t) ∈ V :=
    Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self t))
  have piece (t) : ‖col t‖^2 ≤ (∑ j, ‖inner ℂ ((b j : V) : EuclideanSpace ℂ ι) (col t)‖^2) +
      ‖col t - e (B.col t)‖^2 := by
    have dist : ‖col t - V.starProjection (col t)‖ ≤ ‖col t - e (B.col t)‖ := by
      rw [Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, fun _ ⟨_, hx⟩ => hx ▸ norm_nonneg _⟩ (⟨_, colB t⟩ : V)
    rw [Submodule.norm_sq_eq_add_norm_sq_projection (col t) V,
      Submodule.orthogonalProjectionOnto_orthogonal]
    simp_rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := V) (b _) (col t)]
    rw [b.sum_sq_norm_inner_right]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) dist _) _
  have direction (j) : ∑ t, ‖inner ℂ ((b j : V) : EuclideanSpace ℂ ι) (col t)‖^2 ≤ 4 := by
    let x : EuclideanSpace ℂ ι := (b j : V)
    change ∑ t, ‖inner ℂ x (col t)‖^2 ≤ 4
    simp only [PiLp.inner_apply, RCLike.inner_apply']
    change ∑ t, ‖∑ i, starRingEnd ℂ (x i) * R i t‖^2 ≤ 4
    have he := hR (fun i => starRingEnd ℂ (x i))
    have hx : ‖x‖ = 1 := b.norm_eq_one j
    simpa only [Complex.norm_conj, ← EuclideanSpace.norm_sq_eq, hx, one_pow, mul_one] using he
  have hcap := sum_le_sum (s := univ) (fun j _ => direction j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm] at hcap
  conv at hcap => rhs; rw [dim]
  have htot := sum_le_sum (s := univ) (fun t _ => piece t)
  rw [sum_add_distrib] at htot
  simp only [EuclideanSpace.norm_sq_eq] at htot
  rw [sum_comm, sum_comm (f := fun c t => ‖R c t-B c t‖^2)]
  change (∑ t, ∑ c, ‖(col t).ofLp c‖^2) - 4*(B.rank : ℝ) ≤
    ∑ t, ∑ c, ‖(col t - e (B.col t)).ofLp c‖^2
  linarith

/-- For a semiprime, a rank-s approximation captures at most 4s of the squared
Frobenius energy of the combined step. -/
theorem doubling_low_rank_error {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : Odd p)
    (hq : Odd q) (hpq : p ≠ q) (a : (ZMod (p*q))ˣ) (w : ℂ) (hw : ‖w‖ = 1)
    (B : Matrix (ZMod (p*q)) (ZMod (p*q)) ℂ) :
    (((p*q : ℕ) : ℝ) + ((univ.filter (fun z : ZMod (p*q) => (↑a-1)*z^2 = 0)).card : ℝ)*w.re)/2 -
      4*(B.rank : ℝ) ≤ ∑ c, ∑ t, ‖doublingOp (p*q) a w c t - B c t‖^2 := by
  rw [← doubling_frobenius_normSq a w hw]
  exact rank_energy_loss _ B (doubling_energy_le a w hw (square_fiber_le hp hq hpq))

/-- Total absolute weight of the combined Fourier paths, with unit terminal weights. -/
noncomputable def doublingPathMass {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) (w : ℕ → ℂ) :
    ℕ → ZMod N → ℝ
  | 0, _ => 1
  | k+1, c => ∑ t, ‖doublingOp N a (w k) c t‖ * doublingPathMass a w k t

/-- Restricting every intermediate column to the units yields the iterated sign-cost bound. -/
theorem doubling_path_mass_lower {N : ℕ} [NeZero N] (hodd : Odd N) (a : (ZMod N)ˣ)
    (ha : IsUnit ((a : ZMod N)-1)) (w : ℕ → ℂ) (hw : ∀ k, ‖w k‖ = 1)
    (k : ℕ) (c : ZMod N) (hc : IsUnit c) :
    (max 0 ((N.totient : ℝ)/Real.sqrt N - (Real.sqrt N+1)/2))^k ≤
      doublingPathMass a w k c := by
  let b := max 0 ((N.totient : ℝ)/Real.sqrt N - (Real.sqrt N+1)/2)
  have nonneg (n : ℕ) (t : ZMod N) : 0 ≤ doublingPathMass a w n t := by
    induction n generalizing t with
    | zero => simp [doublingPathMass]
    | succ n ih => exact sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (ih j)
  change b^k ≤ _
  induction k generalizing c with
  | zero => simp [doublingPathMass]
  | succ k ih =>
    let U := univ.filter (fun t : ZMod N => IsUnit t)
    have hrow : b ≤ ∑ t ∈ U, ‖doublingOp N a (w k) c t‖ :=
      max_le (sum_nonneg fun _ _ => norm_nonneg _) (doubling_unit_row_l1_lower hodd a _ (hw k) c hc ha)
    calc
      b^(k+1) = b*b^k := pow_succ' ..
      _ ≤ (∑ t ∈ U, ‖doublingOp N a (w k) c t‖)*b^k :=
        mul_le_mul_of_nonneg_right hrow (pow_nonneg (le_max_left ..) k)
      _ ≤ ∑ t ∈ U, ‖doublingOp N a (w k) c t‖ * doublingPathMass a w k t := by
        rw [sum_mul]
        exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (ih t (mem_filter.mp ht).2) (norm_nonneg _)
      _ ≤ doublingPathMass a w (k+1) c := sum_le_sum_of_subset_of_nonneg (subset_univ U)
        (fun t _ _ => mul_nonneg (norm_nonneg _) (nonneg k t))

/-- The unnormalized cyclic Fourier coefficient with negative exponential phase. -/
noncomputable def cyclicFourierCoeff {r : ℕ} (s : ℕ → ℂ) (k : Fin r) : ℂ :=
  ∑ x : Fin r, s x.val * addChar r (-((k.val*x.val : ℕ) : ℤ))

/-- The square Hankel matrix formed from the first twice-period window of a sequence. -/
def cyclicHankel (r : ℕ) (s : ℕ → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => s (i.val+j.val)

private theorem negative_phase {r : ℕ} [NeZero r] (n : ℕ) :
    addChar r (-(n : ℤ)) = residueChar r (-(n : ZMod r)) := by
  rw [← residueChar_conj, residueChar_nat, addChar, addChar, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

private theorem periodic_sum {r : ℕ} {s : ℕ → ℂ} (hs : Function.Periodic s r)
    (i j : Fin r) : s (i.val+j.val) = s (i+j).val := by
  rw [Fin.val_add]
  let n := i.val+j.val
  have h := hs.nat_mul (n/r) (n%r)
  simpa only [Nat.cast_id, mul_comm (n/r) r, Nat.mod_add_div] using h

private theorem fourier_factors {r : ℕ} [NeZero r] (s : ℕ → ℂ) (hs : Function.Periodic s r)
    (hh : ∀ k : Fin r, cyclicFourierCoeff s k ≠ 0) : IsUnit (cyclicHankel r s).det := by
  let e (x : Fin r) : ZMod r := x.val
  let P : Matrix (Fin r) (Fin r) ℂ := fun i j => residueChar r (e i * e j)
  let M : Matrix (Fin r) (Fin r) ℂ := fun i j => residueChar r (-(e i * e j))
  have orth (x : ZMod r) : ∑ t : Fin r, residueChar r (e t*x) =
      if x = 0 then (r : ℂ) else 0 := by
    rw [← orthogonal, ← sum_residues (fun t => residueChar r (t*x))]
    exact Fin.sum_univ_eq_sum_range (fun t : ℕ => residueChar r (t*x)) r
  have ei : Function.Injective e := fun i j h => Fin.ext
    (((ZMod.natCast_eq_natCast_iff ..).1 h).eq_of_lt_of_lt i.isLt j.isLt)
  have pm : P * M = diagonal (fun _ => (r : ℂ)) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp only [P, M, ← AddChar.map_add_eq_mul,
      show ∀ t : Fin r, e i * e t + -(e t * e j) = e t * (e i-e j) by intros; ring,
      orth, sub_eq_zero, ei.eq_iff, diagonal_apply]
  have up : IsUnit P.det := by
    have h := congrArg Matrix.det pm
    rw [det_mul, det_diagonal] at h
    apply isUnit_of_mul_isUnit_left (y := M.det)
    rw [h]
    exact (prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (NeZero.ne r)).isUnit
  have ee (i j : Fin r) : e (i+j) = e i + e j := by
    simp [e, Fin.val_add]
  have shifted (i j k : Fin r) : s (i.val+j.val) * M j k =
      P i k * (s (i+j).val * M (i+j) k) := by
    rw [periodic_sum hs]
    dsimp [P,M]
    rw [mul_left_comm, ← AddChar.map_add_eq_mul, ee]
    congr 2
    ring
  have hm : cyclicHankel r s * M = P * diagonal (cyclicFourierCoeff s) := by
    apply Matrix.ext
    intro i k
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [cyclicHankel, shifted, ← mul_sum]
    congr 1
    apply (Equiv.sum_comp (Equiv.addLeft i) (fun j => s j.val * M j k)).trans
    unfold cyclicFourierCoeff
    simp_rw [negative_phase]
    simp only [Nat.cast_mul, M, e, mul_comm (k.val : ZMod r)]
  have detH := congrArg Matrix.det hm
  rw [det_mul, det_mul, det_diagonal] at detH
  apply isUnit_of_mul_isUnit_left (y := M.det)
  rw [detH]
  exact up.mul (prod_ne_zero_iff.mpr fun k _ => hh k).isUnit

/-- Full cyclic Fourier support makes the period-sized Hankel determinant a unit. -/
theorem cyclic_fourier_nonzero_hankel_invertible {r : ℕ} (hr : 0 < r) (s : ℕ → ℂ)
    (hs : Function.Periodic s r) (hh : ∀ k : Fin r, cyclicFourierCoeff s k ≠ 0) :
    IsUnit (cyclicHankel r s).det := by
  let : NeZero r := ⟨hr.ne'⟩
  exact fourier_factors s hs hh

/-- A nonzero recurrence with coefficients indexed from zero through d − 1 needs d > r. -/
theorem cyclic_fourier_nonzero_recurrence_lower {r d : ℕ} (hr : 0 < r) (s : ℕ → ℂ)
    (hs : Function.Periodic s r) (hh : ∀ k : Fin r, cyclicFourierCoeff s k ≠ 0)
    (c : Fin d → ℂ) (hc : c ≠ 0) (hrec : ∀ x : ℕ, ∑ j : Fin d, c j * s (x+j.val) = 0) :
    r < d := by
  by_contra! h
  let v (j : Fin r) : ℂ := if hj : j.val < d then c ⟨j.val, hj⟩ else 0
  have hv (j : Fin d) : v (j.castLE h) = c j := by simp [v, j.isLt]
  have zeroVec : (cyclicHankel r s) *ᵥ v = 0 := by
    funext i
    change ∑ j : Fin r, s (i.val+j.val) * v j = 0
    rw [← hrec i.val]
    let f (j : ℕ) := if hj : j < d then s (i.val+j) * c ⟨j,hj⟩ else 0
    calc
      _ = ∑ j ∈ range r, f j := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl
        intro j _
        by_cases hj : j.val < d <;> simp [f, v, hj]
      _ = ∑ j ∈ range d, f j := (sum_subset (range_mono h) fun j _ hj => by
        simp [f, show ¬j < d from fun he => hj (mem_range.mpr he)]).symm
      _ = _ := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl
        intro j _
        simp [f, j.isLt, mul_comm]
  have hu := (Matrix.isUnit_iff_isUnit_det _).2 (cyclic_fourier_nonzero_hankel_invertible hr s hs hh)
  have he := Matrix.mulVec_injective_of_isUnit hu (zeroVec.trans (Matrix.mulVec_zero _).symm)
  exact hc (funext fun j => (hv j).symm.trans (congrFun he (j.castLE h)))

/-- Factoring the Hankel matrix through the state space bounds every exact matrix realization. -/
theorem cyclic_fourier_nonzero_matrix_dim_lower {r d : ℕ} (hr : 0 < r) (s : ℕ → ℂ)
    (hs : Function.Periodic s r) (hh : ∀ k : Fin r, cyclicFourierCoeff s k ≠ 0)
    (B : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ)
    (hrep : ∀ x, s x = ∑ i, ∑ j, u i * (B^x) i j * v j) : r ≤ d := by
  let A : Matrix (Fin r) (Fin d) ℂ := fun i => u ᵥ* B^i.val
  let C : Matrix (Fin d) (Fin r) ℂ := fun t j => (B^j.val *ᵥ v) t
  have hB (x : ℕ) : s x = u ⬝ᵥ (B^x *ᵥ v) := by
    simp only [hrep, dotProduct, Matrix.mulVec, mul_sum, mul_assoc]
  have hf : cyclicHankel r s = A*C := by
    apply Matrix.ext
    intro i j
    change s (i.val+j.val) = (u ᵥ* B^i.val) ⬝ᵥ (B^j.val *ᵥ v)
    rw [hB, pow_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hu := (Matrix.isUnit_iff_isUnit_det _).2 (cyclic_fourier_nonzero_hankel_invertible hr s hs hh)
  have rankH := Matrix.rank_of_isUnit _ hu
  rw [Fintype.card_fin, hf] at rankH
  exact rankH ▸ (Matrix.rank_mul_le_left A C).trans A.rank_le_width

open Polynomial in
private theorem conjugate_root_sum {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m] (e : ι → ℕ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ m) (h : ∑ x, ζ^(e x) = 0)
    (v : ℕ) (hv : v.Coprime m) : ∑ x, (ζ^v)^(e x) = 0 := by
  let P : Polynomial ℚ := ∑ x, X^(e x)
  have ev (t : ℂ) : aeval t P = ∑ x, t^(e x) := by simp [P]
  have hd := minpoly.dvd ℚ ζ ((ev ζ).trans h)
  have irr := cyclotomic.irreducible_rat (NeZero.pos m)
  rw [← hz.minpoly_eq_cyclotomic_of_irreducible irr,
    (hz.pow_of_coprime v hv).minpoly_eq_cyclotomic_of_irreducible irr] at hd
  exact (ev _).symm.trans (minpoly.dvd_iff.mp hd)

private noncomputable def phaseRoot (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

private theorem root_nat {m : ℕ} [NeZero m] (x : ℕ) :
    phaseRoot m ^ x = residueChar m (x : ZMod m) := by
  rw [phaseRoot, ← Complex.exp_nat_mul, residueChar_nat, addChar]
  congr 1
  push_cast
  ring

private theorem scale_root {m n : ℕ} [NeZero n] : phaseRoot (m*n)^n = phaseRoot m := by
  rw [phaseRoot, ← Complex.exp_nat_mul, phaseRoot]
  congr 1
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]

private theorem lift_root {m n : ℕ} [NeZero m] [NeZero n] (v : ℕ) (x : ZMod m) :
    (phaseRoot (m*n)^v)^(n*x.val) = residueChar m ((v : ZMod m)*x) := by
  rw [← pow_mul, show v*(n*x.val) = n*(v*x.val) by ring, pow_mul, scale_root, root_nat]
  simp

/-- A rational polynomial relation can be conjugated while fixing the second root of unity. -/
private theorem twist_relation {ι : Type*} [Fintype ι] {N r : ℕ} [NeZero N] [NeZero r]
    (hcop : N.Coprime r) (A : ι → ZMod N) (B : ι → ZMod r)
    (hz : ∑ x, residueChar N (A x) * residueChar r (B x) = 0)
    (u : ZMod N) (hu : IsUnit u) :
    ∑ x, residueChar N (u*A x) * residueChar r (B x) = 0 := by
  let E (x : ι) := r*(A x).val + N*(B x).val
  have ev (v : ℕ) (x : ι) : (phaseRoot (N*r)^v)^(E x) =
      residueChar N ((v : ZMod N)*A x) * residueChar r ((v : ZMod r)*B x) := by
    dsimp only [E]
    rw [pow_add, lift_root, Nat.mul_comm N r, lift_root]
  have hzero : ∑ x, phaseRoot (N*r)^(E x) = 0 := by
    simpa only [pow_one, Nat.cast_one, one_mul] using
      (calc ∑ x, (phaseRoot (N*r)^1)^(E x) = _ := sum_congr rfl (fun x _ => ev 1 x)
            _ = 0 := by simpa using hz)
  let v := Nat.chineseRemainder hcop u.val 1
  have hvN : (v.val : ZMod N) = u := ((ZMod.natCast_eq_natCast_iff ..).2 v.property.1).trans
    (ZMod.natCast_zmod_val _)
  have hvr : (v.val : ZMod r) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).2 v.property.2
  have hunit : v.val.Coprime (N*r) := Nat.Coprime.mul_right
    ((ZMod.isUnit_iff_coprime v.val N).1 (hvN.symm ▸ hu))
    ((ZMod.isUnit_iff_coprime v.val r).1 (by rw [hvr]; exact isUnit_one))
  have he := conjugate_root_sum E (Complex.isPrimitiveRoot_exp (N*r) (NeZero.ne _)) hzero v.val hunit
  change (∑ x, (phaseRoot (N*r)^v.val)^(E x)) = 0 at he
  simpa only [ev, hvN, hvr, one_mul] using he

/-- Fourier inversion on the four corners of a CRT rectangle recovers the coefficient
at its unit corner from the transform on unit frequencies. -/
private theorem unit_fourier_recovery {ι : Type*} [Fintype ι] {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (A : ι → ZMod (p*q))
    (hA : Function.Injective A) (hU : ∀ x, IsUnit (A x)) (w : ι → ℂ)
    (hz : ∀ u, IsUnit u → ∑ x, residueChar (p*q) (u*A x) * w x = 0) (j : ι) : w j = 0 := by
  classical
  let N := p*q
  let e := ZMod.chineseRemainder ((Nat.coprime_primes Fact.out Fact.out).2 hpq)
  let b := A j
  let l := e.symm ((e b).1, 0)
  let t := e.symm (0, (e b).2)
  have hbt : b = l+t := by apply e.injective; simp [l,t]
  have hu (x : ι) := Prod.isUnit_iff.mp ((hU x).map e)
  have hA0 (x : ι) : A x ≠ 0 := fun h => (hu x).1.ne_zero (by rw [h]; simp)
  have hAl (x : ι) : A x ≠ l := by
    intro hx
    exact (hu x).2.ne_zero (by rw [hx]; simp [l])
  have hAt (x : ι) : A x ≠ t := by
    intro hx
    exact (hu x).1.ne_zero (by rw [hx]; simp [t])
  have hkill (u : ZMod N) (h : ¬IsUnit u) : u*l = 0 ∨ u*t = 0 := by
    have he : ¬IsUnit (e u) := fun he => h (by simpa using he.map e.symm)
    rw [Prod.isUnit_iff, not_and_or] at he
    rcases he with h₁ | h₂
    · left
      apply e.injective
      have h0 : (e u).1 = 0 := by simpa only [isUnit_iff_ne_zero, not_not] using h₁
      apply Prod.ext <;> simp [l, h0]
    · right
      apply e.injective
      have h0 : (e u).2 = 0 := by simpa only [isUnit_iff_ne_zero, not_not] using h₂
      apply Prod.ext <;> simp [t, h0]
  let F (u : ZMod N) := ∑ x, residueChar N (u*A x) * w x
  let term (v u : ZMod N) := F u * residueChar N (-(u*v))
  have inv (v : ZMod N) : ∑ u, term v u = ∑ x, if A x = v then (N : ℂ)*w x else 0 := by
    have join (u : ZMod N) (x : ι) : residueChar N (u*A x) * w x * residueChar N (-(u*v)) =
        residueChar N (u*(A x-v)) * w x := by
      rw [mul_right_comm, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
    simp only [term, F, sum_mul, join]
    rw [sum_comm]
    simp only [← sum_mul, orthogonal, sub_eq_zero, ite_mul, zero_mul]
  -- A nonunit frequency annihilates one coordinate, so its opposite corners cancel.
  have row (u : ZMod N) : term b u + term 0 u = term l u + term t u := by
    by_cases h : IsUnit u
    · have hf : F u = 0 := hz u h
      simp [term, hf]
    · rw [hbt]
      rcases hkill u h with hl | ht
      · simp only [term, mul_add, hl, zero_add, mul_zero]
        exact add_comm ..
      · simp only [term, mul_add, ht, add_zero, mul_zero]
  have hh := sum_congr (s₁ := univ) rfl (fun u _ => row u)
  simp only [sum_add_distrib, inv, hAl, hAt, hA0, ite_false, sum_const_zero,
    b, hA.eq_iff, sum_ite_eq', mem_univ, ite_true, add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-- The exponential observable along the orbit of a unit, twisted by a unit residue. -/
noncomputable def orbitPhase {N : ℕ} (a c : (ZMod N)ˣ) (x : ℕ) : ℂ :=
  addChar N (((↑(c * a^x) : ZMod N).val : ℤ))

private theorem orbit_periodic {N : ℕ} [NeZero N] (a c : (ZMod N)ˣ) :
    Function.Periodic (orbitPhase a c) (orderOf a) := by
  intro x
  simp [orbitPhase, pow_add, pow_orderOf_eq_one]

/-- Every cyclic Fourier coefficient of the semiprime orbit is nonzero when its order
is coprime to the modulus. The two prime factors may have arbitrary relative sizes. -/
theorem balanced_semiprime_exp_fourier_nonzero {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (a c : (ZMod (p*q))ˣ) (hcop : (orderOf a).Coprime (p*q))
    (k : Fin (orderOf a)) : cyclicFourierCoeff (orbitPhase a c) k ≠ 0 := by
  let r := orderOf a
  let : NeZero r := ⟨(orderOf_pos a).ne'⟩
  let A (x : Fin r) : ZMod (p*q) := ↑(c * a^x.val)
  let B (x : Fin r) : ZMod r := -((k.val*x.val : ℕ) : ZMod r)
  intro hz
  have h : ∑ x, residueChar (p*q) (A x) * residueChar r (B x) = 0 := by
    unfold cyclicFourierCoeff orbitPhase at hz
    simpa only [residueChar_val, negative_phase] using hz
  have inj : Function.Injective A := by
    intro x y hxy
    exact Fin.ext (pow_injOn_Iio_orderOf x.isLt y.isLt (mul_left_cancel (Units.ext hxy)))
  have hzero := unit_fourier_recovery hpq A inj (fun x => (c*a^x.val).isUnit)
    (fun x => residueChar r (B x)) (twist_relation hcop.symm A B h) (⟨0, orderOf_pos a⟩ : Fin r)
  simp [B] at hzero

/-- A nonzero recurrence for the semiprime observable has order at least the orbit length. -/
theorem balanced_semiprime_recurrence_ge_order {p q d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (a c : (ZMod (p*q))ˣ) (hcop : (orderOf a).Coprime (p*q))
    (v : Fin d → ℂ) (hv : v ≠ 0)
    (hrec : ∀ x : ℕ, ∑ j : Fin d, v j * orbitPhase a c (x+j.val) = 0) : orderOf a < d :=
  cyclic_fourier_nonzero_recurrence_lower (orderOf_pos a) _ (orbit_periodic a c)
    (balanced_semiprime_exp_fourier_nonzero hpq a c hcop) v hv hrec

/-- The cyclic Hankel rank of the semiprime observable is exactly the multiplicative order. -/
theorem balanced_semiprime_hankel_rank_eq_order {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (a c : (ZMod (p*q))ˣ) (hcop : (orderOf a).Coprime (p*q)) :
    (cyclicHankel (orderOf a) (orbitPhase a c)).rank = orderOf a := by
  have hu := cyclic_fourier_nonzero_hankel_invertible (orderOf_pos a) _ (orbit_periodic a c)
    (balanced_semiprime_exp_fourier_nonzero hpq a c hcop)
  simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 hu)

/-- Any exact matrix-product representation of the semiprime observable needs order-many states. -/
theorem balanced_semiprime_matrix_dim_ge_order {p q d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (a c : (ZMod (p*q))ˣ) (hcop : (orderOf a).Coprime (p*q))
    (B : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ)
    (hrep : ∀ x, orbitPhase a c x = ∑ i, ∑ j, u i * (B^x) i j * v j) :
    orderOf a ≤ d :=
  cyclic_fourier_nonzero_matrix_dim_lower (orderOf_pos a) _ (orbit_periodic a c)
    (balanced_semiprime_exp_fourier_nonzero hpq a c hcop) B u v hrep

end ShorResearch.DoublingRenormalization

open ShorResearch.DoublingRenormalization

#print axioms korobov_double
#print axioms doubling_two_step_quartic
#print axioms fiberMat_gram
#print axioms fiberMat_trace_pow
#print axioms fiberMat_mixed_trace_sq
#print axioms hom_nat_eval
#print axioms geomPair_pow
#print axioms semiprime_squares_card
#print axioms semiprime_factor_sum_from_squares
#print axioms semiprime_squaring_mixed_trace
#print axioms semiprime_mixed_trace_recovers_sum
#print axioms frobenius_binomial_witness
#print axioms semiprime_squaring_fixed_points
#print axioms squaring_zeta_blind_77_143
#print axioms doubling_frobenius_normSq
#print axioms semiprime_doubling_frobenius_normSq
#print axioms doubling_unit_row_l1_lower
#print axioms doubling_low_rank_error
#print axioms doubling_path_mass_lower
#print axioms cyclic_fourier_nonzero_hankel_invertible
#print axioms cyclic_fourier_nonzero_recurrence_lower
#print axioms cyclic_fourier_nonzero_matrix_dim_lower
#print axioms balanced_semiprime_exp_fourier_nonzero
#print axioms balanced_semiprime_recurrence_ge_order
#print axioms balanced_semiprime_hankel_rank_eq_order
#print axioms balanced_semiprime_matrix_dim_ge_order
