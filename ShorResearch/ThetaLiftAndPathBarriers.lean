import ShorResearch.DoublingRenormalization
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Shifted formal logarithms, invariant Taylor quotients and finite theta lifts

The coefficient calculations use integral polynomials before reduction. The finite
Fourier sums use the positive additive character and count ordered paths.
-/

namespace ShorResearch.ThetaLiftAndPathBarriers

open Finset Polynomial
open ShorResearch.DoublingRenormalization ShorResearch.WhiteBoxAlgebraBarriers
open private residueChar residueChar_primitive from ShorResearch.WhiteBoxAlgebraBarriers
open private prime_square_fiber crt_count orthogonal from ShorResearch.DoublingRenormalization

/-- The integral weight of index `j` after shifting the formal parameter. -/
def weightedChoose (N : ℕ) (b : ℕ → ℤ) (j : ℕ) : ℤ := (N.choose j : ℤ) * b j

/-- The shifted logarithm polynomial, in descending powers of the shift. -/
noncomputable def shiftedLogPoly (N : ℕ) (b : ℕ → ℤ) : (ZMod N)[X] :=
  ∑ j ∈ Icc 1 N, monomial (N - j) (weightedChoose N b j : ZMod N)

private theorem dvd_abs {p : ℕ} {a : ℤ} : p ∣ a.natAbs ↔ (p : ℤ) ∣ a :=
  Int.natCast_dvd_natCast.symm.trans Int.dvd_natAbs

private theorem choose_off_multiple {p n j : ℕ} [Fact p.Prime] (hn : p ∣ n) (hj : ¬p ∣ j) :
    p ∣ n.choose j := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := j)
  rw [Nat.mod_eq_zero_of_dvd hn, Nat.choose_eq_zero_of_lt
    (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hj)), zero_mul] at h
  exact Nat.modEq_zero_iff_dvd.mp h

private theorem ordinary_weight {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (b : ℕ → ℤ) (hq : ¬(q : ℤ) ∣ b q) : ¬(q : ℤ) ∣ weightedChoose (p*q) b q := by
  have hc : (p*q).choose q ≡ p [MOD q] := by
    simpa [mul_comm] using Choose.choose_mul_mul_modEq_choose_nat (p := q) (a := p) (b := 1)
  have hn : ¬q ∣ (p*q).choose q := fun h => hpq.symm
    ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp ((hc.dvd_iff dvd_rfl).mp h))
  exact fun h => ((Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)).dvd_mul.mp h).elim
    (fun hd => hn (Int.natCast_dvd_natCast.mp hd)) hq

/-- All weights vanish at the inert prime. The first weight surviving at the
ordinary prime has index `q`, and its gcd with the modulus is `p`. -/
theorem cm_weighted_choose_first {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (b : ℕ → ℤ) (hm : ∀ i, (b (p*i) : ZMod p) = (b p : ZMod p) * (b i : ZMod p))
    (hp : (p : ℤ) ∣ b p) (hq : ¬(q : ℤ) ∣ b q) :
    (∀ j, 1 ≤ j → j ≤ p*q → (p : ℤ) ∣ weightedChoose (p*q) b j) ∧
    (∀ j, 1 ≤ j → j < q → ((p*q : ℕ) : ℤ) ∣ weightedChoose (p*q) b j) ∧
    Nat.gcd (p*q) (weightedChoose (p*q) b q).natAbs = p := by
  have allp (j : ℕ) : (p : ℤ) ∣ weightedChoose (p*q) b j := by
    by_cases hj : p ∣ j
    · obtain ⟨i, rfl⟩ := hj
      apply dvd_mul_of_dvd_right
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      rw [hm, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hp, zero_mul]
    · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
        (choose_off_multiple (dvd_mul_right p q) hj)) _
  have cop := (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  refine ⟨fun j _ _ => allp j, ?_, ?_⟩
  · intro j hj hlt
    apply dvd_abs.mp
    apply cop.mul_dvd_of_dvd_of_dvd (dvd_abs.mpr (allp j))
    exact dvd_abs.mpr (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
      (choose_off_multiple (dvd_mul_left q p) (fun h => hlt.not_ge (Nat.le_of_dvd hj h)))) _)
  · nth_rw 1 [mul_comm]
    apply Nat.gcd_mul_of_coprime_of_dvd
    · exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr (fun h =>
        ordinary_weight hpq b hq (dvd_abs.mp h))
    · exact dvd_abs.mpr (allp q)

private theorem shifted_coeff (N : ℕ) (b : ℕ → ℤ) (d : ℕ) :
    (shiftedLogPoly N b).coeff d = if d < N then (weightedChoose N b (N-d) : ZMod N) else 0 := by
  classical
  simp only [shiftedLogPoly, finsetSum_coeff, coeff_monomial]
  by_cases hd : d < N
  · rw [ite_eq_left hd, sum_eq_single (N-d), ite_eq_left (by omega)]
    · intro j hj hne
      have := (mem_Icc.mp hj).2
      exact ite_eq_right (by omega)
    · exact fun h => (h (mem_Icc.mpr ⟨by omega, Nat.sub_le ..⟩)).elim
  · rw [ite_eq_right hd]
    apply sum_eq_zero
    intro j hj
    have := mem_Icc.mp hj
    exact ite_eq_right (by omega)

/-- The degree locates the ordinary prime even if it is larger. Every coefficient
reduces to zero modulo `p`, and the leading coefficient has gcd exactly `p`. -/
theorem cm_shifted_log_degree_and_gcd {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (b : ℕ → ℤ) (hm : ∀ i, (b (p*i) : ZMod p) = (b p : ZMod p) * (b i : ZMod p))
    (hp : (p : ℤ) ∣ b p) (hq : ¬(q : ℤ) ∣ b q) :
    let B := shiftedLogPoly (p*q) b
    B.natDegree = p*q-q ∧ (∀ d, ZMod.castHom (dvd_mul_right p q) (ZMod p) (B.coeff d) = 0) ∧
      ZMod.castHom (dvd_mul_left q p) (ZMod q) B.leadingCoeff ≠ 0 ∧
      Nat.gcd (p*q) B.leadingCoeff.val = p := by
  dsimp only
  obtain ⟨h₁, h₂, _⟩ := cm_weighted_choose_first hpq b hm hp hq
  have hle : q ≤ p*q := Nat.le_of_dvd
    (Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos) (dvd_mul_left q p)
  have hpos := (Fact.out : q.Prime).pos
  have top := shifted_coeff (p*q) b (p*q-q)
  rw [ite_eq_left (by omega), Nat.sub_sub_self hle] at top
  have red : ZMod.castHom (dvd_mul_left q p) (ZMod q)
      ((shiftedLogPoly (p*q) b).coeff (p*q-q)) ≠ 0 := by
    rw [top, map_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ordinary_weight hpq b hq
  have deg := natDegree_eq_of_le_of_coeff_ne_zero (n := p*q-q)
    (p := shiftedLogPoly (p*q) b) (natDegree_le_iff_coeff_eq_zero.mpr (by
      intro d hd
      rw [shifted_coeff]
      split_ifs with h
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (h₂ _ (by omega) (by omega))
      · rfl)) (fun h => red (by rw [h, map_zero]))
  have allp (d) : ZMod.castHom (dvd_mul_right p q) (ZMod p)
      ((shiftedLogPoly (p*q) b).coeff d) = 0 := by
    rw [shifted_coeff]
    split_ifs with h
    · rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h₁ _ (by omega) (Nat.sub_le ..)
    · exact map_zero _
  refine ⟨deg, allp, ?_⟩
  rw [leadingCoeff, deg]
  refine ⟨red, ?_⟩
  let a := (shiftedLogPoly (p*q) b).coeff (p*q-q)
  have proj (s : ℕ) (hs : s ∣ p*q) :
      (a.val : ZMod s) = ZMod.castHom hs (ZMod s) a := by
    rw [← map_natCast (ZMod.castHom hs (ZMod s)), ZMod.natCast_zmod_val]
  nth_rw 1 [Nat.mul_comm p q] -- put the coprime factor first
  apply Nat.gcd_mul_of_coprime_of_dvd
  · apply (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr
    exact fun h => red ((proj q (dvd_mul_left q p)).symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr h))
  · exact (ZMod.natCast_eq_zero_iff ..).mp ((proj p (dvd_mul_right p q)).trans (allp _))

/-- Integral coefficients of the invariant differential of a short Weierstrass model. -/
noncomputable def weierstrassB (F : ℤ[X]) (j : ℕ) : ℤ :=
  if j % 2 = 1 then (F ^ ((j-1)/2)).coeff (j-1) else 0

/-- The Weierstrass differential has constant coefficient one. -/
theorem weierstrassB_one (F : ℤ[X]) : weierstrassB F 1 = 1 := by
  simp [weierstrassB]

private theorem coeff_frobenius_block {p : ℕ} [Fact p.Prime] (A B : (ZMod p)[X])
    (hd : A.natDegree < p-1+p) (n : ℕ) :
    (A * B^p).coeff (p-1+p*n) = A.coeff (p-1) * B.coeff n := by
  have hpos := (Fact.out : p.Prime).pos
  have hf := map_frobenius_expand p B
  rw [Subsingleton.elim (frobenius (ZMod p) p) (RingHom.id _), map_id] at hf
  rw [← hf, coeff_mul, sum_eq_single (p-1, p*n), coeff_expand_mul' hpos]
  · rintro ⟨i,j⟩ hij hne
    have hs : i+j = p-1+p*n := mem_antidiagonal.mp hij
    change A.coeff i * _ = 0
    rw [coeff_expand hpos]
    split_ifs with hj
    · obtain ⟨m, rfl⟩ := hj
      have hm : m ≠ n := by
        rintro rfl
        exact hne (Prod.ext (by dsimp; omega) rfl)
      rcases lt_or_gt_of_ne hm with hm | hm
      · have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hm)
        rw [Nat.mul_succ] at h
        rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      · have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hm)
        rw [Nat.mul_succ] at h
        omega
    · exact mul_zero _
  · simp

/-- Reduction at an odd prime factors each coefficient with index divisible by the prime. -/
theorem weierstrass_hasse_witt_congruence {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (F : ℤ[X]) (hF : F.natDegree ≤ 3) (i : ℕ) :
    (weierstrassB F (p*i) : ZMod p) = (weierstrassB F p : ZMod p) * (weierstrassB F i : ZMod p) := by
  have ho := (Fact.out : p.Prime).odd_iff.mpr hp
  have hpmod := Nat.odd_iff.mp ho
  by_cases hi : i % 2 = 1
  · let a := (p-1)/2
    let m := (i-1)/2
    have pa : p = 2*a+1 := by dsimp [a]; omega
    have im : i = 2*m+1 := by dsimp [m]; omega
    have hi' : (p*i) % 2 = 1 := by rw [Nat.mul_mod]; simp [hpmod, hi]
    have hsub : p*i-1 = p-1+p*(i-1) := by
      have hh : 1 ≤ i := by omega
      rw [Nat.mul_sub, mul_one]
      have hx : p ≤ p*i := by simpa using Nat.mul_le_mul_left p hh
      omega
    have hex : (p*i-1)/2 = a+m*p := by
      have hx : p*i = 2*(a+m*p)+1 := by calc
        p*i = p*(2*m+1) := congrArg (p*·) im
        _ = 2*(m*p)+p := by ring
        _ = _ := by omega
      omega
    let f := F.map (Int.castRingHom (ZMod p))
    have red (t d : ℕ) : ((F^t).coeff d : ZMod p) = (f^t).coeff d := by
      rw [← Polynomial.map_pow, coeff_map]; rfl
    simp only [weierstrassB, hi', hpmod, hi, ite_true, red]
    rw [hex, hsub, pow_add, pow_mul]
    apply coeff_frobenius_block
    have hd : f.natDegree ≤ 3 := (natDegree_map_le ..).trans hF
    have hd' := natDegree_pow_le_of_le a hd
    omega
  · have hi' : (p*i) % 2 ≠ 1 := by rw [Nat.mul_mod]; simp [hpmod, show i%2 = 0 by omega]
    simp [weierstrassB, hi, hi']

/-- For the curve with cubic `X³ − X`, seven is inert and five is ordinary. -/
theorem weierstrass_cm_witness :
    weierstrassB (X^3-X) 7 = 0 ∧ weierstrassB (X^3-X) 5 = -2 := by
  have h₃ : ((X:ℤ[X])^3-X)^3 = X^9 - C 3 * X^7 + C 3 * X^5 - X^3 := by
    simp only [map_ofNat]
    ring
  have h₂ : ((X:ℤ[X])^3-X)^2 = X^6 - C 2 * X^4 + X^2 := by
    simp only [map_ofNat]
    ring
  norm_num [weierstrassB, h₃, h₂, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow]

/-- The invariant derivation with velocity polynomial `v`. -/
noncomputable def invDeriv {N : ℕ} (v f : (ZMod N)[X]) := v * f.derivative

/-- Differentiation descends through the Taylor truncation exactly at lengths divisible by `N`. -/
theorem invariant_derivative_truncation {N L : ℕ} (hL : 0 < L) (v : (ZMod N)[X])
    (hv : IsUnit (v.coeff 0)) :
    (∀ f, X^L ∣ f → X^L ∣ invDeriv v f) ↔ N ∣ L := by
  constructor
  · intro h
    have hz := X_pow_dvd_iff.mp (h (X^L) dvd_rfl) (L-1) (by omega)
    rw [invDeriv, derivative_X_pow, ← mul_assoc] at hz
    have hc := coeff_mul_X_pow (v * C (L : ZMod N)) (L-1) 0
    rw [zero_add, coeff_mul_C] at hc
    apply (ZMod.natCast_eq_zero_iff ..).mp
    apply hv.mul_right_inj.mp
    simpa [← hc] using hz
  · rintro hd _ ⟨g, rfl⟩
    rw [invDeriv, derivative_mul, derivative_X_pow, (ZMod.natCast_eq_zero_iff ..).mpr hd]
    simp only [map_zero, zero_mul, zero_add]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

/-- The least positive stable Taylor length is exactly the modulus. -/
theorem invariant_derivative_min_rank {N : ℕ} (hN : 0 < N) (v : (ZMod N)[X])
    (hv : IsUnit (v.coeff 0)) :
    IsLeast {L : ℕ | 0 < L ∧ ∀ f, X^L ∣ f → X^L ∣ invDeriv v f} N := by
  refine ⟨⟨hN, (invariant_derivative_truncation hN v hv).mpr dvd_rfl⟩, ?_⟩
  intro L hL
  exact Nat.le_of_dvd hL.1 ((invariant_derivative_truncation hL.1 v hv).mp hL.2)

/-- The Taylor quotient has the power basis indexed by the degrees below its length. -/
theorem taylor_quotient_rank {N : ℕ} [Nontrivial (ZMod N)] (L : ℕ) :
    Module.finrank (ZMod N) (AdjoinRoot (X^L : (ZMod N)[X])) = L := by
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' (monic_X_pow L))]
  simp

/-- Rank-one isometries, represented by residues whose square is one. -/
def orthUnitGroup (N : ℕ) [NeZero N] : Finset (ZMod N) := univ.filter (fun u => u^2 = 1)

/-- Independent local signs give four isometries over a product of distinct odd primes. -/
theorem weil_orth_group_card {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : Odd p) (hq : Odd q) (hpq : p ≠ q) : (orthUnitGroup (p*q)).card = 4 := by
  let cop := (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  let e := ZMod.chineseRemainder cop
  have loc {s : ℕ} [Fact s.Prime] (hs : Odd s) : (orthUnitGroup s).card = 2 := by
    simpa [orthUnitGroup] using prime_square_fiber hs (1 : ZMod s)
  have h := crt_count cop (fun z => z^2 = 1) (fun z => z^2 = 1) (fun z => z^2 = 1)
    (fun z => by rw [← e.injective.eq_iff, map_pow, map_one, Prod.ext_iff]; rfl)
  change (orthUnitGroup (p*q)).card = (orthUnitGroup p).card * (orthUnitGroup q).card at h
  rw [h, loc hp, loc hq]

/-- A square root of unity other than either global sign gives a prime factor by gcd. -/
theorem weil_orth_factor {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {u : ZMod (p*q)} (hu : u ∈ orthUnitGroup (p*q)) (h₁ : u ≠ 1) (h₂ : u ≠ -1) :
    (u-1).val.gcd (p*q) = p ∨ (u-1).val.gcd (p*q) = q := by
  let a := (u-1).val
  have cop := (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  have ha : (a : ZMod (p*q)) = u-1 := ZMod.natCast_zmod_val _
  have hs := (mem_filter.mp hu).2
  change u^2 = 1 at hs
  rw [Nat.gcd_comm]
  by_cases hp : p ∣ a
  · have hq : ¬ q ∣ a := by
      intro h
      exact h₁ (sub_eq_zero.mp (ha.symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr
        (cop.mul_dvd_of_dvd_of_dvd hp h))))
    left
    nth_rw 1 [mul_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hq) hp
  · have cp := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hp
    by_cases hq : q ∣ a
    · exact Or.inr (Nat.gcd_mul_of_coprime_of_dvd cp hq)
    · have unit := (ZMod.isUnit_iff_coprime a (p*q)).mpr (cp.symm.mul_right
        ((Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mpr hq).symm)
      rw [ha] at unit
      have hz : (u-1)*(u+1) = (u-1)*0 := by linear_combination hs
      exact (h₂ (eq_neg_of_add_eq_zero_left (unit.mul_right_inj.mp hz))).elim

/-- Square fibers label the rank-one orbits. The orbit criterion identifies their multipliers. -/
def orthOrbitSetoid (N : ℕ) : Setoid (ZMod N) := Setoid.ker (fun x => x^2)

/-- Over a semiprime, two residues have equal squares exactly when a rank-one isometry
sends the first residue to the second. -/
theorem orth_orbit_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (x y : ZMod (p*q)) :
    (orthOrbitSetoid (p*q)).r x y ↔ ∃ u ∈ orthUnitGroup (p*q), u*x = y := by
  change x^2 = y^2 ↔ _
  constructor
  · intro h
    let e := ZMod.chineseRemainder ((Nat.coprime_primes Fact.out Fact.out).mpr hpq)
    have loc {s : ℕ} [Fact s.Prime] (a b : ZMod s) (he : a^2 = b^2) :
        ∃ t : ZMod s, t^2 = 1 ∧ t*a = b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hab | hab
      · exact ⟨1, by simp, by simpa using hab⟩
      · exact ⟨-1, by norm_num, by simp [hab]⟩
    have hh : (e x)^2 = (e y)^2 := by rw [← map_pow, h, map_pow]
    obtain ⟨a, ha, hax⟩ := loc _ _ (congrArg Prod.fst hh)
    obtain ⟨b, hb, hbx⟩ := loc _ _ (congrArg Prod.snd hh)
    refine ⟨e.symm (a,b), mem_filter.mpr ⟨mem_univ _, e.injective ?_⟩, e.injective ?_⟩
    · simp [ha, hb, Prod.ext_iff]
    · simpa [Prod.ext_iff] using And.intro hax hbx
  · rintro ⟨u, hu, rfl⟩
    rw [mul_pow, show u^2 = 1 from (mem_filter.mp hu).2, one_mul]

/-- Complex functions fixed by multiplication by every rank-one isometry. -/
def orthInvariantFunctions (N : ℕ) [NeZero N] : Submodule ℂ (ZMod N → ℂ) where
  carrier := {f | ∀ u ∈ orthUnitGroup N, ∀ x, f (u*x) = f x}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro f g hf hg u hu x
    exact congrArg₂ (·+·) (hf u hu x) (hg u hu x)
  smul_mem' := by
    intro c f hf u hu x
    exact congrArg (c * ·) (hf u hu x)

/-- Pullback from the orbit quotient identifies its functions with the trivial-type lift. -/
def orthInvariantEquiv {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    (Quotient (orthOrbitSetoid (p*q)) → ℂ) ≃ₗ[ℂ] orthInvariantFunctions (p*q) where
  toFun f := ⟨fun x => f (Quotient.mk _ x), fun u hu x => congrArg f (Quotient.sound
    ((orth_orbit_iff hpq x (u*x)).mpr ⟨u, hu, rfl⟩)).symm⟩
  invFun f := Quotient.lift f.val (by
    intro x y h
    obtain ⟨u, hu, rfl⟩ := (orth_orbit_iff hpq x y).mp h
    exact (f.property u hu x).symm)
  left_inv f := funext fun x => Quotient.inductionOn x (fun _ => rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The number of orbits and the dimension of the invariant subspace both recover
the sum of the prime factors. -/
theorem weil_rankOne_lift_dim {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : Odd p) (hq : Odd q) (hpq : p ≠ q) :
    let Ω := Quotient (orthOrbitSetoid (p*q))
    4 * Nat.card Ω = (p+1)*(q+1) ∧
      4 * Module.finrank ℂ (orthInvariantFunctions (p*q)) = p*q+p+q+1 := by
  classical
  dsimp only
  let f := fun x : ZMod (p*q) => x^2
  have hS : Set.range f = (univ.image f : Set (ZMod (p*q))) := by simp
  have hc := Nat.card_congr ((Setoid.quotientKerEquivRange f).trans (Set.equivOfEq hS))
  change Nat.card (Quotient (orthOrbitSetoid (p*q))) = Nat.card ↥(univ.image f) at hc
  rw [Nat.card_eq_fintype_card (α := ↥(univ.image f)), Fintype.card_coe] at hc
  let := Fintype.ofFinite (Quotient (orthOrbitSetoid (p*q)))
  rw [← (orthInvariantEquiv hpq).finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card, hc]
  exact ⟨semiprime_squares_card hp hq hpq, semiprime_factor_sum_from_squares hp hq hpq⟩

/-- Sum of all weighted continuations from a fixed initial group element. -/
def tailSum {G S : Type*} [Group G] [Fintype G] [CommSemiring S] (w : G → S) : ℕ → G → S
  | 0, _ => 1
  | k+1, x => ∑ y, w (x*y) * tailSum w k y

/-- Every starting vertex has the same total weight of continuations. -/
theorem tailSum_eq {G S : Type*} [Group G] [Fintype G] [CommSemiring S]
    (w : G → S) (k : ℕ) (x : G) : tailSum w k x = (∑ y, w y)^k := by
  induction k generalizing x with
  | zero => simp [tailSum]
  | succ k ih =>
    simp only [tailSum, ih, ← sum_mul, pow_succ']
    rw [← Equiv.sum_comp (Equiv.mulLeft x) w]
    rfl

/-- Adjacent products coordinatize paths once the starting vertex is specified. -/
def pathEdgeEquiv (G : Type*) [Group G] (k : ℕ) :
    (Fin (k+1) → G) ≃ G × (Fin k → G) where
  toFun x := (x 0, fun i => x i.castSucc * x i.succ)
  invFun z := Fin.induction (motive := fun _ => G) z.1 (fun i a => a⁻¹ * z.2 i)
  left_inv x := by
    funext j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => simp only [Fin.induction_succ, ih, inv_mul_cancel_left]
  right_inv z := by
    apply Prod.ext
    · rfl
    · funext i
      simp [Fin.induction_succ]

private theorem path_pushforward {G S : Type*} [Group G] [Fintype G] [AddCommMonoid S]
    (k : ℕ) (f : (Fin k → G) → S) :
    ∑ x : Fin (k+1) → G, f (fun i => x i.castSucc * x i.succ) =
      Fintype.card G • ∑ z, f z := by
  classical
  rw [← (pathEdgeEquiv G k).symm.sum_comp, Fintype.sum_prod_type]
  simp only [← show ∀ x : Fin (k+1) → G, (pathEdgeEquiv G k x).2 =
    fun i => x i.castSucc * x i.succ from fun _ => rfl, Equiv.apply_symm_apply, sum_const, card_univ]

/-- The weighted sum over all paths with `k+1` vertices is the group order times
the `k`-th power of the one-edge sum. -/
theorem orbit_path_sum {G S : Type*} [Group G] [Fintype G] [CommSemiring S]
    (w : G → S) (k : ℕ) :
    ∑ x : Fin (k+1) → G, ∏ i : Fin k, w (x i.castSucc * x i.succ) =
      (Fintype.card G : S) * (∑ y, w y)^k := by
  rw [path_pushforward k (fun z => ∏ i, w (z i)), nsmul_eq_mul]
  simp [sum_pow']

section Paths

variable {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ) [DecidablePred (· ∈ H)]

/-- The unnormalized Fourier coefficient of the indicator of a unit subgroup. -/
noncomputable def orbitFourier (h : ZMod N) : ℂ := ∑ z : H, residueChar N (h * (z.val : ZMod N))

/-- The quadratic form on an ordered path with `k` edges. -/
def pathQuadric {k : ℕ} (x : Fin (k+1) → H) : ZMod N :=
  ∑ i : Fin k, ((x i.castSucc).val : ZMod N) * ((x i.succ).val : ZMod N)

/-- Number of zero paths, indexed by the number of vertices, including the empty path. -/
noncomputable def pathQuadricCount : ℕ → ℕ
  | 0 => 1
  | k+1 => (univ.filter (fun x : Fin (k+1) → H => pathQuadric H x = 0)).card

/-- The character sum of the path form at one frequency, indexed by edge count. -/
noncomputable def pathCharacterSum (k : ℕ) (h : ZMod N) : ℂ :=
  ∑ x : Fin (k+1) → H, residueChar N (h * pathQuadric H x)

private theorem char_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    residueChar N (∑ i ∈ s, f i) = ∏ i ∈ s, residueChar N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

/-- Each frequency of the path form is a power of the one-edge orbit period. -/
theorem path_character_sum_eq (k : ℕ) (h : ZMod N) :
    pathCharacterSum H k h = Fintype.card H * (orbitFourier H h)^k := by
  simpa only [pathCharacterSum, pathQuadric, mul_sum, char_sum, orbitFourier, Subgroup.coe_mul,
    Units.val_mul] using orbit_path_sum (fun z : H => residueChar N (h * (z.val : ZMod N))) k

/-- Orthogonality separates the zero-frequency mass from the nonzero path moments. -/
theorem shor_orbit_path_quadric_identity (k : ℕ) :
    (N : ℂ) * pathQuadricCount H (k+1) = (Fintype.card H : ℂ)^(k+1) +
      ∑ h ∈ univ.erase (0 : ZMod N), Fintype.card H * (orbitFourier H h)^k := by
  have full : (∑ h, pathCharacterSum H k h) = (N : ℂ) * pathQuadricCount H (k+1) := by
    rw [pathQuadricCount, natCast_card_filter, mul_sum]
    unfold pathCharacterSum
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [orthogonal]
    split <;> simp
  rw [← full]
  simp_rw [path_character_sum_eq]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod N))]
  simp [orbitFourier, pow_succ', add_comm]

/-- After the initial vertex is chosen, the edge variables are independent subgroup elements. -/
theorem orbit_path_count_eq (k : ℕ) :
    pathQuadricCount H (k+1) = Fintype.card H *
      (univ.filter (fun z : Fin k → H => ∑ i, ((z i).val : ZMod N) = 0)).card := by
  rw [pathQuadricCount, card_filter, card_filter]
  unfold pathQuadric
  simpa only [Subgroup.coe_mul, Units.val_mul, nsmul_eq_mul, Nat.cast_id] using
    path_pushforward k (fun z : Fin k → H => if ∑ i, ((z i).val : ZMod N) = 0 then 1 else (0 : ℕ))

/-- A two-vertex path has a unit edge. It vanishes precisely over the ring of order one. -/
theorem orbit_path_two_count :
    pathQuadricCount H 2 = if N = 1 then 1 else 0 := by
  by_cases h : N = 1
  · subst N
    have hc : Fintype.card H = 1 := Fintype.card_eq_one_iff.mpr ⟨1, fun _ => Subsingleton.elim ..⟩
    simp [pathQuadricCount, Subsingleton.elim (pathQuadric H _) 0, hc]
  · have := ZMod.nontrivial_iff.mpr h
    rw [ite_eq_right h, orbit_path_count_eq H 1]
    simp

/-- The nonzero frequencies of the two-vertex form sum to minus the squared order. -/
theorem orbit_path_two_remainder (hN : 1 < N) :
    ∑ h ∈ univ.erase (0 : ZMod N), (Fintype.card H : ℂ) * orbitFourier H h =
      -(Fintype.card H : ℂ)^2 := by
  have he := shor_orbit_path_quadric_identity H 1
  rw [orbit_path_two_count, ite_eq_right (by omega)] at he
  simp only [Nat.cast_zero, mul_zero, pow_one] at he
  linear_combination he.symm

/-- The three-vertex count detects membership of minus one in the subgroup. -/
theorem orbit_path_three_count :
    pathQuadricCount H 3 = if (-1 : (ZMod N)ˣ) ∈ H then (Fintype.card H)^2 else 0 := by
  classical
  rw [orbit_path_count_eq H 2, card_filter]
  simp only [Fin.sum_univ_two]
  rw [← (finTwoArrowEquiv H).symm.sum_comp, Fintype.sum_prod_type]
  change Fintype.card H * (∑ a : H, ∑ b : H,
    if (a.val : ZMod N) + (b.val : ZMod N) = 0 then 1 else 0) = _
  split_ifs with hm
  · let m : H := ⟨-1, hm⟩
    have crit (a b : H) : (a.val : ZMod N) + (b.val : ZMod N) = 0 ↔ b = m*a := by
      rw [add_comm, ← eq_neg_iff_add_eq_zero]
      constructor
      · exact fun h => Subtype.ext (Units.ext (by simpa [m] using h))
      · rintro rfl
        simp [m]
    simp [crit, sq]
  · have never (a b : H) : (a.val : ZMod N) + (b.val : ZMod N) ≠ 0 := by
      intro h
      have he : (b : (ZMod N)ˣ) = -1 * (a : (ZMod N)ˣ) := Units.ext (by
        simpa using eq_neg_of_add_eq_zero_right h)
      have := H.mul_mem b.property (H.inv_mem a.property)
      rw [he, mul_inv_cancel_right] at this
      exact hm this
    simp [never]

/-- The unnormalized Weil kernel restricted to the subgroup. -/
noncomputable def pathKernel (h : ZMod N) : Matrix H H ℂ :=
  fun x y => residueChar N (h * (x.val : ZMod N) * (y.val : ZMod N))

/-- Every entry of the three-vertex remainder depends only on whether the endpoints sum to zero. -/
theorem orbit_path_three_remainder_entry (x z : H) :
    (∑ h ∈ univ.erase (0 : ZMod N), (pathKernel H h)^2) x z =
      Fintype.card H * (if (x.val : ZMod N) + (z.val : ZMod N) = 0 then (N : ℂ)-1 else -1) := by
  rw [Matrix.sum_apply]
  simp only [sq, Matrix.mul_apply, pathKernel, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  have he (y : H) : ∑ h ∈ univ.erase (0 : ZMod N),
      residueChar N (h*(x.val : ZMod N)*y.val.val + h*y.val.val*z.val.val) =
      if (x.val : ZMod N)+(z.val : ZMod N) = 0 then (N : ℂ)-1 else -1 := by
    have join (h : ZMod N) : h*x.val.val*y.val.val + h*y.val.val*z.val.val =
        h*(y.val.val*(x.val.val+z.val.val)) := by ring
    simp_rw [join]
    have ho := sum_erase_add univ
      (fun h => residueChar N (h*(y.val.val*(x.val.val+z.val.val)))) (mem_univ 0)
    rw [orthogonal, zero_mul, AddChar.map_zero_eq_one] at ho
    have hz : (y.val : ZMod N)*(x.val.val+z.val.val) = 0 ↔ (x.val : ZMod N)+z.val.val = 0 := by
      simp
    simp only [hz] at ho
    split_ifs at ho ⊢ <;> linear_combination ho
  simp only [he, sum_const, card_univ, nsmul_eq_mul]

end Paths

/-- The subgroup of squares in the unit group of the residue ring. -/
def squareUnitSubgroup (N : ℕ) : Subgroup (ZMod N)ˣ := (powMonoidHom 2).range

private noncomputable def squareTerm {R : Type*} [CommRing R] (ψ : AddChar R ℂ) (x : R) : ℂ := by
  classical
  exact if IsUnit x ∧ IsSquare x then ψ x else 0

private theorem square_period_sum (N : ℕ) [NeZero N] [DecidablePred (· ∈ squareUnitSubgroup N)] :
    orbitFourier (squareUnitSubgroup N) 1 = ∑ x, squareTerm (residueChar N) x := by
  classical
  unfold orbitFourier squareTerm
  simp only [one_mul]
  trans ∑ x ∈ univ.filter (fun x : ZMod N => IsUnit x ∧ IsSquare x), residueChar N x
  swap
  · rw [sum_filter]
    apply sum_congr rfl
    intro x _
    split_ifs <;> rfl
  apply sum_bij (fun (u : squareUnitSubgroup N) _ => u.val.val)
  · intro u _
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp u.property
    refine mem_filter.mpr ⟨mem_univ _, u.val.isUnit, ?_⟩
    exact (isSquare_iff_exists_sq _).mpr ⟨a.val, congrArg Units.val ha.symm⟩
  · exact fun _ _ _ _ h => Subtype.ext (Units.ext h)
  · intro x hx
    obtain ⟨hu, hs⟩ := (mem_filter.mp hx).2
    obtain ⟨a, rfl⟩ := (isSquare_iff_exists_sq x).mp hs
    let v := ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp hu).unit
    exact ⟨⟨v^2, ⟨v, rfl⟩⟩, mem_univ _, by simp [v]⟩
  · intros
    rfl

private theorem local_square_period {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) :
    4 * ‖∑ x, squareTerm ψ x‖^2 = (p : ℝ)+1 := by
  classical
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  let g := gaussSum χ ψ
  let η := ∑ x, squareTerm ψ x
  have hneg : χ (-1) = -1 := by
    have hc : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq (ZMod p) p]; omega
    change ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) = -1
    rw [quadraticChar_neg_one hc, ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hp, show p%2 ≠ 0 by omega]
  have hχ : χ ≠ 1 := by
    intro h
    rw [h, MulChar.one_apply (isUnit_one.neg)] at hneg
    norm_num at hneg
  have hg : g^2 = -(p : ℂ) := by
    simpa [g, hneg, ZMod.card] using gaussSum_sq hχ
      ((quadraticChar_isQuadratic (ZMod p)).comp _) (AddChar.IsPrimitive.of_ne_one hψ)
  have term (x : ZMod p) : χ x * ψ x + ψ x =
      2 * squareTerm ψ x + (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · simp [hx, χ, squareTerm]
    · by_cases hs : IsSquare x
      · simp [χ, squareTerm, hx, hs, (quadraticChar_one_iff_isSquare hx).mpr hs, two_mul]
      · simp [χ, squareTerm, hx, hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  have eqn : g = 2*η+1 := by
    have he := sum_congr (s₁ := univ) rfl (fun x _ => term x)
    simpa only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true,
      AddChar.sum_eq_zero_of_ne_one hψ, add_zero, g, gaussSum, η] using he
  have hn : ‖g‖^2 = (p : ℝ) := by rw [← norm_pow, hg, norm_neg, Complex.norm_natCast]
  have hr := congrArg Complex.re hg
  simp only [sq, Complex.mul_re, Complex.neg_re, Complex.natCast_re] at hr
  rw [Complex.sq_norm, Complex.normSq_apply] at hn
  have hgr : g.re = 0 := by nlinarith [sq_nonneg g.re]
  rw [eqn] at hn hgr
  change 4 * ‖η‖^2 = _
  rw [Complex.sq_norm, Complex.normSq_apply]
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at hn hgr
  nlinarith

private theorem crt_square_period {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q) :
    ∃ (ψ : AddChar (ZMod p) ℂ) (φ : AddChar (ZMod q) ℂ), ψ ≠ 1 ∧ φ ≠ 1 ∧
      ∑ x, squareTerm (residueChar (p*q)) x = (∑ x, squareTerm ψ x) * ∑ y, squareTerm φ y := by
  classical
  let e := ZMod.chineseRemainder cop
  let χcrt := (residueChar (p*q)).compAddMonoidHom e.symm.toAddMonoidHom
  let ψ := χcrt.compAddMonoidHom (AddMonoidHom.inl (ZMod p) (ZMod q))
  let φ := χcrt.compAddMonoidHom (AddMonoidHom.inr (ZMod p) (ZMod q))
  have faithful (z) : χcrt z = 1 ↔ z = 0 := by
    change residueChar (p*q) (e.symm z) = 1 ↔ _
    rw [(residueChar_primitive _).zmod_char_eq_one_iff, ← e.symm.map_zero, e.symm.injective.eq_iff]
  refine ⟨ψ, φ, ?_, ?_, ?_⟩
  · intro h
    have hz := (faithful (1,0)).mp (show ψ 1 = 1 by rw [h]; rfl)
    exact one_ne_zero (congrArg Prod.fst hz)
  · intro h
    have hz := (faithful (0,1)).mp (show φ 1 = 1 by rw [h]; rfl)
    exact one_ne_zero (congrArg Prod.snd hz)
  · rw [← e.symm.toEquiv.sum_comp, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    have hs : IsSquare (e.symm (a,b)) ↔ IsSquare a ∧ IsSquare b := by
      constructor
      · intro h
        obtain ⟨v, hv⟩ := (isSquare_iff_exists_sq _).mp (h.map e)
        rw [e.apply_symm_apply] at hv
        exact ⟨(isSquare_iff_exists_sq _).mpr ⟨v.1, congrArg Prod.fst hv⟩,
          (isSquare_iff_exists_sq _).mpr ⟨v.2, congrArg Prod.snd hv⟩⟩
      · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        exact (show IsSquare (a,b) from ⟨(u,v), Prod.ext hu hv⟩).map e.symm
    have hu : IsUnit (e.symm (a,b)) ↔ IsUnit a ∧ IsUnit b :=
      MulEquiv.isUnit_map e.symm |>.trans Prod.isUnit_iff
    have hab : residueChar (p*q) (e.symm (a,b)) = ψ a * φ b := by
      change χcrt (a,b) = χcrt (a,0) * χcrt (0,b)
      rw [← AddChar.map_add_eq_mul]
      simp
    change squareTerm _ (e.symm (a,b)) = _
    simp only [squareTerm, hs, hu, hab]
    split_ifs <;> simp_all

open scoped Classical in
/-- At frequency one, the squared magnitude of the square-unit period gives the
product of the two local factors `(p+1)(q+1)`, with normalization sixteen. -/
theorem square_subgroup_eta_normSq {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : p % 4 = 3) (hq : q % 4 = 3) :
    16 * ‖orbitFourier (squareUnitSubgroup (p*q)) 1‖^2 = ((p : ℝ)+1)*(q+1) := by
  obtain ⟨ψ, φ, hψ, hφ, he⟩ := crt_square_period ((Nat.coprime_primes Fact.out Fact.out).mpr hpq)
  rw [square_period_sum, he, norm_mul, mul_pow, ← local_square_period hp ψ hψ,
    ← local_square_period hq φ hφ]
  ring

end ShorResearch.ThetaLiftAndPathBarriers

open ShorResearch.ThetaLiftAndPathBarriers

#print axioms cm_weighted_choose_first
#print axioms cm_shifted_log_degree_and_gcd
#print axioms weierstrassB_one
#print axioms weierstrass_hasse_witt_congruence
#print axioms weierstrass_cm_witness
#print axioms invariant_derivative_truncation
#print axioms invariant_derivative_min_rank
#print axioms taylor_quotient_rank
#print axioms weil_orth_group_card
#print axioms weil_orth_factor
#print axioms orth_orbit_iff
#print axioms weil_rankOne_lift_dim
#print axioms tailSum_eq
#print axioms orbit_path_sum
#print axioms path_character_sum_eq
#print axioms shor_orbit_path_quadric_identity
#print axioms orbit_path_count_eq
#print axioms orbit_path_two_count
#print axioms orbit_path_two_remainder
#print axioms orbit_path_three_count
#print axioms orbit_path_three_remainder_entry
#print axioms square_subgroup_eta_normSq

