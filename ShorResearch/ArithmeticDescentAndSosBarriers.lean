import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Tactic

/-!
# Arithmetic descent and sum - of - squares barriers

Finite - field splitting and real fewnomials, arithmetic derivatives and lifted periods,
coefficient obstructions in the bivariate shift ideal, Dickson traces, bounded integer
representations, and bounds for binary ideal lattices and Fermat - ring networks.
-/

namespace ShorResearch.ArithmeticDescentAndSosBarriers

open Finset Polynomial

/-! ## 1. Finite-field splitting, real roots, and arithmetic descent -/

/-- The Frobenius polynomial splits into all the distinct monic linear factors over the field. -/
theorem finite_field_X_pow_card_sub_X_split (K : Type*) [Field K] [Fintype K] :
    (X ^ Fintype.card K - X : K[X]) = ∏ a : K, (X - C a) := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hm : (X ^ Fintype.card K - X : K[X]).Monic :=
    monic_X_pow_sub (by simpa using (WithBot.coe_lt_coe.mpr hq : (1 : WithBot ℕ) < ↑(Fintype.card K)))
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
    rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq K hq]
    rfl)
  rw [FiniteField.roots_X_pow_card_sub_X] at h
  exact h.symm

private theorem variations_bound (f : ℝ[X]) (hf : f ≠ 0) :
    f.signVariations ≤ f.support.card - 1 := by
  by_cases he : f.eraseLead = 0
  · have h := eraseLead_add_monomial_natDegree_leadingCoeff f
    rw [he, zero_add] at h
    rw [← h, signVariations_monomial]
    exact Nat.zero_le _
  · have hi := variations_bound f.eraseLead he
    have hc := card_support_eraseLead_add_one hf
    have hp := card_support_eraseLead_add_one he
    have hs := signVariations_le_eraseLead_succ f
    omega
termination_by f.support.card
decreasing_by have := card_support_eraseLead_add_one hf; omega

/-- A real polynomial with `t` nonzero coefficients has at most `2 * (t - 1)`
distinct nonzero real roots. -/
theorem fewnomial_nonzero_roots_le (f : ℝ[X]) (hf : f ≠ 0) :
    (f.roots.toFinset.erase 0).card ≤ 2 * (f.support.card - 1) := by
  classical
  have hs : (f.comp (-X)).support = f.support := by
    ext i
    rw [show (-X : ℝ[X]) = C (-1) * X by simp]
    simp only [mem_support_iff, comp_C_mul_X_coeff]
    simp
  have hp := (roots_countP_pos_le_signVariations f).trans (variations_bound f hf)
  have hn := (roots_countP_pos_le_signVariations (f.comp (-X))).trans
    (variations_bound _ (comp_neg_X_eq_zero_iff.not.mpr hf))
  rw [hs, roots_comp_neg_X, Multiset.countP_map] at hn
  simp only [neg_pos] at hn
  let s := f.roots.toFinset.erase 0
  have bound (P : ℝ → Prop) [DecidablePred P] :
      (s.filter P).card ≤ f.roots.countP P := by
    rw [Multiset.countP_eq_card_filter]
    apply le_trans _ (Multiset.toFinset_card_le _)
    apply card_le_card
    intro x hx
    obtain ⟨hx, hp'⟩ := mem_filter.mp hx
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mp (mem_erase.mp hx).2, hp'⟩)
  have pos := bound (0 < ·)
  have neg := bound (· < 0)
  rw [Multiset.countP_eq_card_filter] at neg
  have eqn : (s.filter fun x => ¬ 0 < x) = s.filter (· < 0) := by
    ext x
    simp only [mem_filter]
    have hx : x ∈ s → x ≠ 0 := fun h => (mem_erase.mp h).1
    grind
  have split := card_filter_add_card_filter_not (s := s) (0 < ·)
  rw [eqn] at split
  change s.card ≤ _
  omega

/-- The odd polynomial whose positive roots are the integers from one to `t - 1`. -/
noncomputable def sharpFewnomial (t : ℕ) : ℝ[X] :=
  X * ∏ j ∈ Icc 1 (t - 1), (X ^ 2 - C ((j : ℝ) ^ 2))

/-- The witness has exactly `t` terms and attains the real nonzero-root bound. -/
theorem fewnomial_sharp_witness {t : ℕ} (ht : 0 < t) :
    (sharpFewnomial t).support.card = t ∧
      ((sharpFewnomial t).roots.toFinset.erase 0).card = 2 * (t - 1) := by
  classical
  let s := Icc 1 (t - 1)
  let g : ℝ[X] := ∏ j ∈ s, (X - C ((j : ℝ) ^ 2))
  have hdeg : g.natDegree = t - 1 := by
    rw [show g.natDegree = s.card from natDegree_finsetProd_X_sub_C_eq_card _ _]
    simp [s]
  have hex : sharpFewnomial t = X * expand ℝ 2 g := by
    simp [g, s, sharpFewnomial]
  have hsup : (sharpFewnomial t).support ⊆ (range t).image (fun k => 2 * k + 1) := by
    intro i hi
    rw [mem_support_iff, hex] at hi
    cases i with
    | zero => simp at hi
    | succ i =>
      rw [coeff_X_mul, coeff_expand (by decide : 0 < 2)] at hi
      split_ifs at hi with hd
      · have hle := le_natDegree_of_ne_zero hi
        rw [hdeg] at hle
        exact mem_image.mpr ⟨i / 2, mem_range.mpr (by omega), by omega⟩
      · exact (hi rfl).elim
  have hu : (sharpFewnomial t).support.card ≤ t :=
    (card_le_card hsup).trans (card_image_le.trans (card_range t).le)
  have hf : sharpFewnomial t ≠ 0 := mul_ne_zero X_ne_zero
    (prod_ne_zero_iff.mpr fun j _ => (monic_X_pow_sub_C ((j : ℝ) ^ 2) (by decide : 2 ≠ 0)).ne_zero)
  let z := (Icc (-((t - 1 : ℕ) : ℤ)) ((t - 1 : ℕ) : ℤ)).erase 0
  have hc : z.card = 2 * (t - 1) := by
    dsimp [z]
    rw [card_erase_of_mem (by simp), Int.card_Icc]
    omega
  have hl : z.card ≤ ((sharpFewnomial t).roots.toFinset.erase 0).card := by
    apply card_le_card_of_injOn (fun i : ℤ => (i : ℝ))
    · intro i hi
      obtain ⟨hi0, hi'⟩ := mem_erase.mp hi
      obtain ⟨ha, hb⟩ := mem_Icc.mp hi'
      have hs' : i.natAbs ∈ s := mem_Icc.mpr ⟨by omega, by omega⟩
      refine mem_erase.mpr ⟨Int.cast_ne_zero.mpr hi0,
        Multiset.mem_toFinset.mpr ((mem_roots hf).mpr ?_)⟩
      simp only [IsRoot.def, sharpFewnomial, eval_mul, eval_X, eval_prod, eval_sub, eval_pow,
        eval_C]
      apply mul_eq_zero_of_right
      apply prod_eq_zero hs'
      rw [sub_eq_zero]
      cases i <;> simp
      ring
    · intro i _ j _ he
      exact Int.cast_injective (α := ℝ) he
  have hbound := fewnomial_nonzero_roots_le _ hf
  have hpos := card_support_eraseLead_add_one hf
  omega

/-- The integer Fermat quotient with the sign convention `x^l-x`. -/
def buiumDeriv (l : ℕ) (x : ℤ) : ℤ := (x ^ l - x) / l

/-- Multiplication by the prime recovers the undivided Fermat difference exactly. -/
theorem buium_deriv_clear_denominator {l : ℕ} (hl : l.Prime) (x : ℤ) :
    (l : ℤ) * buiumDeriv l x = x ^ l - x :=
  Int.mul_ediv_cancel_of_dvd (Int.prime_dvd_pow_self_sub hl x)

/-- The exact arithmetic product rule, in Frobenius coordinates. -/
theorem buium_deriv_mul_rule {l : ℕ} (hl : l.Prime) (x y : ℤ) :
    buiumDeriv l (x * y) = x ^ l * buiumDeriv l y + y ^ l * buiumDeriv l x -
      l * buiumDeriv l x * buiumDeriv l y := by
  apply mul_left_cancel₀ (show (l : ℤ) ≠ 0 by exact_mod_cast hl.ne_zero)
  rw [buium_deriv_clear_denominator hl, mul_pow]
  linear_combination (y ^ l - l * buiumDeriv l y) * (buium_deriv_clear_denominator hl x).symm +
    x * (buium_deriv_clear_denominator hl y).symm

/-- After removing `N` from each iterate, its normalized residue alternates in sign
when multiplied by the corresponding power of the differentiation prime. -/
theorem buium_iter_mod_N {l N : ℕ} (hl : l.Prime) (hN : 0 < N) (hc : l.Coprime N) (j : ℕ) :
    let v := (buiumDeriv l)^[j] (N : ℤ)
    (N : ℤ) ∣ v ∧ (l : ℤ) ^ j * (v / N) ≡ (-1 : ℤ) ^ j [ZMOD N] := by
  induction j with
  | zero => simp [Int.ediv_self (show (N : ℤ) ≠ 0 by exact_mod_cast hN.ne'), Int.ModEq.refl]
  | succ j ih =>
    let v := (buiumDeriv l)^[j] (N : ℤ)
    let w := buiumDeriv l v
    change (N : ℤ) ∣ v ∧ _ at ih
    rw [Function.iterate_succ_apply']
    change (N : ℤ) ∣ w ∧ (l : ℤ) ^ (j + 1) * (w / N) ≡ (-1 : ℤ) ^ (j + 1) [ZMOD N]
    let u := v / N
    have hv : (N : ℤ) * u = v := Int.mul_ediv_cancel_of_dvd ih.1
    obtain ⟨s, hs⟩ : ∃ s, l = s + 2 := ⟨l - 2, by have := hl.two_le; omega⟩
    have he : (l : ℤ) * w = N * (N * (u ^ 2 * v ^ s) - u) := by
      rw [show (l : ℤ) * w = v ^ l - v from buium_deriv_clear_denominator hl v, hs, pow_add]
      rw [← hv]
      ring
    have hw : (N : ℤ) ∣ w :=
      hc.symm.isCoprime.dvd_of_dvd_mul_left ⟨_, he⟩
    refine ⟨hw, ?_⟩
    have hq : (l : ℤ) * (w / N) = N * (u ^ 2 * v ^ s) - u := by
      apply mul_left_cancel₀ (show (N : ℤ) ≠ 0 by exact_mod_cast hN.ne')
      rw [mul_left_comm, Int.mul_ediv_cancel_of_dvd hw, he]
    have hr : (l : ℤ) * (w / N) ≡ -u [ZMOD N] := by
      rw [hq, Int.modEq_iff_dvd]
      exact ⟨-(u ^ 2 * v ^ s), by ring⟩
    rw [pow_succ, mul_assoc, pow_succ]
    exact (hr.mul_left _).trans (by simpa [u, v] using ih.2.neg)

private theorem principal_power (N h m : ℕ) :
    (1 + N * h) ^ m ≡ 1 + N * (h * m) [MOD N ^ 2] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [pow_succ]
    refine (ih.mul_right _).trans ?_
    rw [show (1 + N * (h * m)) * (1 + N * h) = 1 + N * (h * (m + 1)) + (h ^ 2 * m) * N ^ 2 by ring]
    simp [Nat.ModEq]

/-- A lifted return at exponent `rm` occurs precisely at multiples of the order
of the principal unit `1+Nh`. -/
theorem lift_return_iff {N a r h : ℕ} (hN : 0 < N)
    (hr : a ^ r ≡ 1 + N * h [MOD N ^ 2]) (m : ℕ) :
    a ^ (r * m) ≡ 1 [MOD N ^ 2] ↔ N / N.gcd h ∣ m := by
  have he := (hr.pow m).trans (principal_power N h m)
  rw [pow_mul]
  refine (show (a ^ r) ^ m ≡ 1 [MOD N ^ 2] ↔ 1 + N * (h * m) ≡ 1 [MOD N ^ 2] from
    ⟨he.symm.trans, he.trans⟩).trans ?_
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left N h) (Nat.gcd_pos_of_pos_left h hN),
    Nat.dvd_gcd_mul_iff_dvd_mul, ← Nat.modEq_zero_iff_dvd]
  simpa only [sq, mul_zero, add_zero] using
    (show 1 + N * (h * m) ≡ 1 + N * 0 [MOD N * N] ↔ h * m ≡ 0 [MOD N] from
      ⟨fun he => Nat.ModEq.mul_left_cancel' hN.ne' (he.add_left_cancel' 1),
        fun he => (he.mul_left' N).add_left 1⟩)

private theorem power_return (a N d : ℕ) :
    orderOf (a : ZMod N) ∣ d ↔ a ^ d ≡ 1 [MOD N] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]

/-- The order at the square modulus is the base order times the order of its principal-unit lift. -/
theorem ord_sq_modulus_eq {N a h : ℕ} (hN : 1 < N)
    (hr : a ^ (orderOf (a : ZMod N)) ≡ 1 + N * h [MOD N ^ 2]) :
    orderOf (a : ZMod (N ^ 2)) = orderOf (a : ZMod N) * (N / N.gcd h) := by
  let r := orderOf (a : ZMod N)
  let s := orderOf (a : ZMod (N ^ 2))
  have hs := (power_return a (N ^ 2) s).mp dvd_rfl
  have hd : r ∣ s := (power_return a N s).mpr
    (hs.of_dvd (by simp [sq]))
  obtain ⟨m, hm⟩ := hd
  apply Nat.dvd_antisymm
  · exact (power_return ..).mpr ((lift_return_iff (by omega) hr _).mpr dvd_rfl)
  · change r * _ ∣ s
    rw [hm] at hs ⊢
    exact Nat.mul_dvd_mul_left r ((lift_return_iff (by omega) hr m).mp hs)

/-- The base `N` carry produced by multiplying the least residue of `a^k` by `a`. -/
def residueCarry (a N k : ℕ) : ℕ := a * (a ^ k % N) / N

/-- All periods of the integer carry sequence are exactly the multiples of the modular order. -/
theorem carry_period_iff {a N : ℕ} (ha : 2 ≤ a) (hc : a.Coprime N) (d : ℕ) :
    (∀ k, residueCarry a N (k + d) = residueCarry a N k) ↔ orderOf (a : ZMod N) ∣ d := by
  rcases lt_or_ge N 2 with hsmall | hN
  · interval_cases N
    · simp at hc
      omega
    · have he : (a : ZMod 1) = 1 := Subsingleton.elim _ _
      simp [residueCarry, he, Nat.mod_one]
  rw [power_return]
  let R (k : ℕ) := a ^ k % N
  have h0 : R 0 = 1 := by simp [R, Nat.mod_eq_of_lt hN]
  have step (k : ℕ) : R (k + 1) + N * residueCarry a N k = a * R k := by
    simpa [R, residueCarry, pow_succ', Nat.mul_mod_mod] using Nat.mod_add_div (a * R k) N
  constructor
  · intro per
    have diff (k : ℕ) : R (k + d) + a ^ k * R 0 = R k + a ^ k * R d := by
      induction k with
      | zero => simp [add_comm]
      | succ k ih =>
        have hs := step (k + d)
        rw [per, show k + d + 1 = k + 1 + d by omega] at hs
        rw [pow_succ']
        nlinarith only [hs, step k, congrArg (a * ·) ih]
    have he := diff N
    rw [h0, mul_one] at he
    have hbig : N < a ^ N := N.lt_two_pow_self.trans_le (Nat.pow_le_pow_left ha N)
    have hb (k : ℕ) : R k < N := Nat.mod_lt _ (by omega)
    change R d = 1 % N
    rw [Nat.mod_eq_of_lt hN]
    rcases lt_trichotomy (R d) 1 with h | h | h
    · have : R d = 0 := by omega
      rw [this, mul_zero, add_zero] at he
      have := hb N
      omega
    · exact h
    · have := Nat.mul_le_mul_left (a ^ N) (show 2 ≤ R d by omega)
      have := hb (N + d)
      omega
  · intro he k
    have h := he.mul_left (a ^ k)
    rw [mul_one, ← pow_add] at h
    exact congrArg (fun x => a * x / N) h

/-! ## 2. Bivariate modular-shift ideals -/

/-- The product of the two coordinate indeterminates in the integer shift ideal. -/
noncomputable def xyTerm : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 * MvPolynomial.X 1

/-- Translating the second generator by the first preserves the ideal and all its powers. -/
theorem coppersmith_ideal_eq_monomial_ideal (N : ℤ) :
    let c : MvPolynomial (Fin 2) ℤ := MvPolynomial.C N
    Ideal.span {c, xyTerm - c} = Ideal.span {c, xyTerm} ∧
      ∀ m : ℕ, Ideal.span {c, xyTerm - c}^m = Ideal.span {c, xyTerm}^m := by
  intro c
  simp only [Ideal.span_pair_sub_left, and_self, forall_const]

/-- Each coefficient in the full shift ideal power retains the modulus factors
left after removing all possible copies of the diagonal monomial. -/
theorem coppersmith_coefficient_dvd (N : ℤ) (m : ℕ) {F : MvPolynomial (Fin 2) ℤ}
    (hF : F ∈ Ideal.span {MvPolynomial.C N, xyTerm - MvPolynomial.C N}^m)
    (d : Fin 2 →₀ ℕ) : N ^ (m - min (d 0) (d 1)) ∣ F.coeff d := by
  classical
  rw [(coppersmith_ideal_eq_monomial_ideal N).1] at hF
  induction m generalizing F d with
  | zero => simp
  | succ m ih =>
    let I := Ideal.span {MvPolynomial.C N, xyTerm}
    change F ∈ I ^ (m + 1) at hF
    have split : I * I ^ m = (Ideal.span {MvPolynomial.C N} * I ^ m) ⊔ (Ideal.span {xyTerm} * I ^ m) :=
      (congrArg (· * I ^ m) (Ideal.span_insert (MvPolynomial.C N) {xyTerm})).trans (Ideal.sup_mul ..)
    rw [pow_succ', split, Submodule.mem_sup] at hF
    obtain ⟨_, hA, _, hB, rfl⟩ := hF
    obtain ⟨A, ha, rfl⟩ := Ideal.mem_span_singleton_mul.mp hA
    obtain ⟨B, hb, rfl⟩ := Ideal.mem_span_singleton_mul.mp hB
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul]
    apply dvd_add
    · apply dvd_trans (pow_dvd_pow N (show m + 1 - min (d 0) (d 1) ≤ (m - min (d 0) (d 1)) + 1 by omega))
      rw [pow_succ']
      exact mul_dvd_mul_left N (ih ha d)
    · rw [xyTerm, mul_assoc, MvPolynomial.coeff_X_mul']
      split_ifs with h0
      · rw [MvPolynomial.coeff_X_mul']
        split_ifs with h1
        · let e := d - Finsupp.single 0 1 - Finsupp.single 1 1
          have h := ih hb e
          have he : m - min (e 0) (e 1) = m + 1 - min (d 0) (d 1) := by
            simp [e, Finsupp.mem_support_iff, Finsupp.tsub_apply] at h0 h1 ⊢
            omega
          rwa [he] at h
        · exact dvd_zero _
      · exact dvd_zero _

/-- Each supported coefficient has scaled absolute value at least `N^m` when both
box widths are at least one and their product is at least the modulus. -/
theorem coppersmith_scaled_coefficient_lower_bound (N m : ℕ) {F : MvPolynomial (Fin 2) ℤ}
    (hF : F ∈ Ideal.span {MvPolynomial.C (N : ℤ), xyTerm - MvPolynomial.C (N : ℤ)}^m)
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : N ≤ x * y) {d : Fin 2 →₀ ℕ} (hd : d ∈ F.support) :
    (N : ℝ) ^ m ≤ |(F.coeff d : ℝ)| * x ^ (d 0) * y ^ (d 1) := by
  let k := min m (min (d 0) (d 1))
  have hk : m - k = m - min (d 0) (d 1) := by dsimp [k]; omega
  have hc : (N : ℝ) ^ (m - k) ≤ |(F.coeff d : ℝ)| := by
    rw [hk]
    exact_mod_cast Int.le_abs_of_dvd (MvPolynomial.mem_support_iff.mp hd)
      (coppersmith_coefficient_dvd N m hF d)
  have hx' := pow_le_pow_right₀ hx (show k ≤ d 0 from (min_le_right ..).trans (min_le_left ..))
  have hy' := pow_le_pow_right₀ hy (show k ≤ d 1 from (min_le_right ..).trans (min_le_right ..))
  calc
    (N : ℝ) ^ m = (N : ℝ) ^ (m - k) * N ^ k := by rw [← pow_add, Nat.sub_add_cancel (min_le_left ..)]
    _ ≤ |(F.coeff d : ℝ)| * (x * y) ^ k :=
      mul_le_mul hc (pow_le_pow_left₀ (by positivity) hxy k) (by positivity) (abs_nonneg _)
    _ ≤ _ := by rw [mul_pow, ← mul_assoc]; gcongr

/-- At real box widths at least one and area at least `N`, the largest weighted
coefficient of a nonzero shift polynomial has absolute value at least `N^m`.
The individual width bounds matter. For `N = 2`, the ideal contains `2x`, whose
scaled norm is one at widths `1/2` and `4`. -/
theorem coppersmith_zero_info_norm_lower_bound (N m : ℕ) {F : MvPolynomial (Fin 2) ℤ}
    (hf : F ≠ 0) (hF : F ∈ Ideal.span {MvPolynomial.C (N : ℤ), xyTerm - MvPolynomial.C (N : ℤ)}^m)
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : N ≤ x * y) :
    (N : ℝ) ^ m ≤ F.support.sup' (MvPolynomial.support_nonempty.mpr hf)
      (fun d => |(F.coeff d : ℝ)| * x ^ (d 0) * y ^ (d 1)) := by
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hf
  exact le_sup'_of_le _ hd (coppersmith_scaled_coefficient_lower_bound N m hF hx hy hxy hd)

/-! ## 3. Harvey exponents and Dickson trace congruences -/

/-- Under the Harvey balance constraint the maximum exponent is at least one fifth,
with equality precisely at the balanced triple. -/
theorem harvey_one_fifth_balance_min {r m c : ℝ} (h : 1 ≤ r + 2 * m + 2 * c) :
    1 / 5 ≤ max r (max m c) ∧
      (max r (max m c) = 1 / 5 ↔ r = 1 / 5 ∧ m = 1 / 5 ∧ c = 1 / 5) := by
  have hr := le_max_left r (max m c)
  have hm := (le_max_left m c).trans (le_max_right r _)
  have hc := (le_max_right m c).trans (le_max_right r _)
  refine ⟨by linarith, fun he => ⟨by linarith, by linarith, by linarith⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  simp

/-- The first-kind Dickson polynomials with parameter one in trace normalization. -/
noncomputable def dicksonPoly (R : Type*) [CommRing R] (k : ℕ) : R[X] := dickson 1 1 k

/-- The initial values and recurrence of the trace polynomials over a commutative ring. -/
theorem dickson_initial_and_recurrence (R : Type*) [CommRing R] (k : ℕ) :
    dicksonPoly R 0 = 2 ∧ dicksonPoly R 1 = X ∧
      dicksonPoly R (k + 2) = X * dicksonPoly R (k + 1) - dicksonPoly R k := by
  norm_num [dicksonPoly, dickson_add_two]

/-- The Dickson polynomial evaluates the trace of the corresponding power of any unit. -/
theorem dickson_trace_eval {R : Type*} [CommRing R] (u : Rˣ) (k : ℕ) :
    (dicksonPoly R k).eval ((u : R) + ↑u⁻¹) = (u : R) ^ k + (↑u⁻¹ : R) ^ k :=
  dickson_one_one_eval_add_inv _ _ u.mul_inv k

/-- Both local torus cases give the same trace at indices `pq+1` and `p+q`.
In the nonsplit case the two unit powers are interchanged. -/
theorem dickson_recurrence_congruence {R : Type*} [CommRing R] (u : Rˣ)
    {p : ℕ} (hp : 0 < p) (q : ℕ) (hu : u ^ (p - 1) = 1 ∨ u ^ (p + 1) = 1) :
    (dicksonPoly R (p * q + 1)).eval ((u : R) + ↑u⁻¹) =
      (dicksonPoly R (p + q)).eval ((u : R) + ↑u⁻¹) := by
  rw [dickson_trace_eval, dickson_trace_eval]
  have step (v : Rˣ) : (v : R) ^ (p * q + 1) = ↑((v ^ p) ^ q * v) := by simp [pow_succ, pow_mul]
  have sumStep (v : Rˣ) : (v : R) ^ (p + q) = ↑(v ^ p * v ^ q) := by simp [pow_add]
  rw [step, step, sumStep, sumStep]
  rcases hu with hs | hn
  · have h : u ^ p = u := by rw [← Nat.sub_add_cancel hp, pow_succ, hs, one_mul]
    have hi : (u⁻¹) ^ p = u⁻¹ := by rw [inv_pow, h]
    rw [h, hi, mul_comm (u ^ q), mul_comm ((u⁻¹) ^ q)]
  · have h : u ^ p = u⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hn)
    have hi : (u⁻¹) ^ p = u := by rw [inv_pow, h, inv_inv]
    rw [h, hi, mul_comm ((u⁻¹) ^ q), mul_comm (u ^ q), add_comm]

private theorem dickson_stride (R : Type*) [CommRing R] (a b : ℕ) :
    dicksonPoly R (a + 2 * b) =
      dicksonPoly R (a + b) * dicksonPoly R b - dicksonPoly R a := by
  simp only [dicksonPoly, dickson_one_one_eq_chebyshev_C, Chebyshev.C_mul_C]
  push_cast
  rw [show (a : ℤ) + b + b = a + 2 * b by ring, add_sub_cancel_right, add_sub_cancel_right]

private theorem dickson_mod_prime {p : ℕ} [Fact p.Prime] (t : ZMod p) (q : ℕ) :
    (dicksonPoly (ZMod p) (p * q + 1)).eval t = (dicksonPoly (ZMod p) (p + q)).eval t := by
  have hp : (dicksonPoly (ZMod p) p).eval t = t := by
    simp [dicksonPoly, dickson_one_one_zmod_p]
  induction q using Nat.twoStepInduction with
  | zero => simp [dicksonPoly, dickson_one_one_zmod_p]
  | one => simp
  | more q h₀ h₁ =>
    have he := congrArg (fun f : (ZMod p)[X] => f.eval t) (dickson_stride (ZMod p) (p * q + 1) p)
    change (dicksonPoly (ZMod p) (p * q + 1 + 2 * p)).eval t = _ at he
    rw [eval_sub, eval_mul, hp, show p * q + 1 + p = p * (q + 1) + 1 by ring, h₁, h₀] at he
    rw [show p * (q + 2) + 1 = p * q + 1 + 2 * p by ring, he, ← Nat.add_assoc p q 2,
      (dickson_initial_and_recurrence (ZMod p) (p + q)).2.2, eval_sub, eval_mul, eval_X,
      ← Nat.add_assoc p q 1, mul_comm]

/-- At both prime factors, all inputs give equal Dickson values at the product-plus-one
and sum indices. This includes repeated roots of the trace quadratic. -/
theorem dickson_congruence_at_both_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (t : ℤ) :
    (dicksonPoly (ZMod p) (p * q + 1)).eval (t : ZMod p) =
      (dicksonPoly (ZMod p) (p + q)).eval (t : ZMod p) ∧
    (dicksonPoly (ZMod q) (p * q + 1)).eval (t : ZMod q) =
      (dicksonPoly (ZMod q) (p + q)).eval (t : ZMod q) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨dickson_mod_prime (t : ZMod p) q, ?_⟩
  simpa only [Nat.mul_comm q p, Nat.add_comm q p] using dickson_mod_prime (t : ZMod q) p

/-! ## 4. Bounded representations and quotient labels -/

/-- Ordered splits of an integer into two summands in the symmetric box of radius `r`. -/
def hgjPairs (r : ℕ) (e : ℤ) : Finset (ℤ × ℤ) :=
  let s := Icc (-(r : ℤ)) (r : ℤ)
  (s ×ˢ s).filter fun z => z.1 + z.2 = e

/-- A slice of the two-dimensional integer box has triangular cardinality. -/
theorem hgj_representation_count (r : ℕ) (e : ℤ) :
    (hgjPairs r e).card = if e.natAbs ≤ 2 * r then 2 * r + 1 - e.natAbs else 0 := by
  have h : (hgjPairs r e).card = (Icc (max (-(r : ℤ)) (e - r)) (min (r : ℤ) (e + r))).card := by
    apply card_nbij' Prod.fst (fun a => (a, e - a))
    · rintro ⟨a,b⟩ hab
      simp [hgjPairs] at hab
      simp
      omega
    · intro a ha
      simp at ha
      simp [hgjPairs]
      omega
    · rintro ⟨a,b⟩ hab
      simp [hgjPairs] at hab
      exact Prod.ext rfl (by dsimp; omega)
    · intro _ _
      rfl
  rw [h, Int.card_Icc]
  split_ifs <;> omega

/-- Independent coordinate splits across `d` coordinates multiply their counts. -/
theorem hgj_representation_count_product {d : ℕ} (r : ℕ) (e : Fin d → ℤ) :
    (Fintype.piFinset (fun i => hgjPairs r (e i))).card =
      ∏ i, (if (e i).natAbs ≤ 2 * r then 2 * r + 1 - (e i).natAbs else 0) := by
  simp [Fintype.card_piFinset, hgj_representation_count]

/-- Multiplication respects the label fibers precisely when they are the left cosets
of a normal subgroup, with no surjectivity assumption on the labels. -/
theorem hgj_quotient_merge_iff {G L : Type*} [Group G] (φ : G → L) :
    (∀ x₁ x₂ y₁ y₂, φ x₁ = φ x₂ → φ y₁ = φ y₂ → φ (x₁ * y₁) = φ (x₂ * y₂)) ↔
      ∃ K : Subgroup G, K.Normal ∧ ∀ x y, φ x = φ y ↔ x⁻¹ * y ∈ K := by
  constructor
  · intro h
    let c : Con G := { Setoid.ker φ with mul' := fun h₁ h₂ => h _ _ _ _ h₁ h₂ }
    refine ⟨c.subgroup, inferInstance, fun x y => ?_⟩
    rw [← QuotientGroup.leftRel_apply]
    change c x y ↔ QuotientGroup.con c.subgroup x y
    rw [QuotientGroup.con_subgroup]
  · rintro ⟨K, hK, hf⟩ x₁ x₂ y₁ y₂ hx hy
    apply (hf _ _).mpr
    apply QuotientGroup.leftRel_apply.mp
    exact (QuotientGroup.con K).mul (QuotientGroup.leftRel_apply.mpr ((hf _ _).mp hx))
      (QuotientGroup.leftRel_apply.mpr ((hf _ _).mp hy))

/-! ## 5. Binary ideal lattices and Fermat-ring wire counts -/

/-- Squared norm in the ideal basis `m,-r+√(-N)`. -/
def idealSq (N m r x y : ℤ) : ℤ := (m * x - r * y) ^ 2 + N * y ^ 2

/-- The determinant of the binary ideal Gram matrix is `m^2 N`. -/
theorem binary_ideal_det (N m r : ℤ) :
    (Matrix.det !![m ^ 2, -m * r; -m * r, r ^ 2 + N]) = m ^ 2 * N := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Every off-axis integer vector has squared norm at least `N`. -/
theorem binary_ideal_off_axis {N : ℤ} (hN : 0 ≤ N) (m r x : ℤ) {y : ℤ} (hy : y ≠ 0) :
    N ≤ idealSq N m r x y := by
  have h : 1 ≤ y ^ 2 := by have := sq_pos_of_ne_zero hy; omega
  unfold idealSq
  nlinarith only [sq_nonneg (m * x - r * y), mul_le_mul_of_nonneg_left h hN]

/-- When `m^2<N`, the minimum over nonzero integer vectors is attained on the public axis. -/
theorem binary_ideal_minimum {N m : ℤ} (hm : 0 < m) (hN : m ^ 2 < N) (r : ℤ) :
    IsLeast {v | ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ v = idealSq N m r x y} (m ^ 2) := by
  refine ⟨⟨1, 0, Or.inl one_ne_zero, by simp [idealSq]⟩, ?_⟩
  rintro _ ⟨x, y, hxy, rfl⟩
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := hxy.resolve_right (by simp)
    have h : 1 ≤ x ^ 2 := by have := sq_pos_of_ne_zero hx; omega
    simpa [idealSq, mul_pow] using mul_le_mul_of_nonneg_left h (sq_nonneg m)
  · exact hN.le.trans (binary_ideal_off_axis ((sq_pos_of_pos hm).le.trans hN.le) m r x hy)

/-- The two-stage Fermat-ring network uses fewer than `184m` wires at every width
at least sixteen. The least exponents specify both power-of-two roundings. -/
theorem fermat_network_wire_bound {m k : ℕ} (hm : 16 ≤ m)
    (hk : IsLeast {j : ℕ | 4 * m ≤ (2 ^ j) ^ 2} k) :
    let K := 2 ^ k
    let b := K / 4
    let h := (m + b - 1) / b
    ∀ ℓ : ℕ, IsLeast {j : ℕ | 2 * h ≤ 2 ^ j} ℓ →
      4 * m + (8 * 2 ^ ℓ - 1) * (K + 1) < 184 * m := by
  intro K b h ℓ hℓ
  have hlo : 4 * m ≤ K ^ 2 := hk.1
  have h8 : 8 ≤ K := by
    by_contra! hn
    have := Nat.pow_le_pow_left (show K ≤ 7 by omega) 2
    omega
  have hk2 : 2 ≤ k := by
    by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1 by omega)
    dsimp [K] at h8
    omega
  have hprev : (2 ^ (k - 1)) ^ 2 < 4 * m := by
    by_contra! hn
    have := hk.2 (show k - 1 ∈ {j : ℕ | 4 * m ≤ (2 ^ j) ^ 2} from hn)
    omega
  have hK : K = 2 ^ (k - 1) * 2 := by
    dsimp [K]
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hKm : K ≤ m := by
    have hs : K ^ 2 < 16 * m := by nlinarith only [hprev, congrArg (·^2) hK]
    by_contra! hn
    have := Nat.mul_le_mul (show 16 ≤ K by omega) hn.le
    nlinarith only [hs, this]
  have hb : 4 * b = K := by
    apply Nat.mul_div_cancel'
    exact pow_dvd_pow 2 hk2
  have hbp : 0 < b := by omega
  have hh : h * b < m + b := by
    have := Nat.div_mul_le_self (m + b - 1) b
    dsimp [h]
    omega
  have hhp : 0 < h := by
    apply Nat.div_pos (by omega) hbp
  let L := 2 ^ ℓ
  have hL : L < 4 * h := by
    cases ℓ with
    | zero => dsimp [L]; omega
    | succ j =>
      have hprev' : 2 ^ j < 2 * h := by
        by_contra! hn
        exact (Nat.not_succ_le_self j) (hℓ.2 hn)
      dsimp [L]
      rw [pow_succ]
      omega
  have hLK : L * K < 16 * m + 4 * K := by
    have := Nat.mul_lt_mul_of_pos_right hL hbp
    rw [← hb]
    nlinarith only [hh, this]
  have hscale := Nat.mul_le_mul_left L h8
  change 4 * m + (8 * L - 1) * (K + 1) < 184 * m
  have hcount := Nat.mul_le_mul_right (K + 1) (Nat.sub_le (8 * L) 1)
  nlinarith only [hLK, hKm, hscale, hcount]

end ShorResearch.ArithmeticDescentAndSosBarriers

open ShorResearch.ArithmeticDescentAndSosBarriers

#print axioms finite_field_X_pow_card_sub_X_split
#print axioms fewnomial_nonzero_roots_le
#print axioms fewnomial_sharp_witness
#print axioms buium_deriv_clear_denominator
#print axioms buium_deriv_mul_rule
#print axioms buium_iter_mod_N
#print axioms lift_return_iff
#print axioms ord_sq_modulus_eq
#print axioms carry_period_iff
#print axioms coppersmith_ideal_eq_monomial_ideal
#print axioms coppersmith_coefficient_dvd
#print axioms coppersmith_scaled_coefficient_lower_bound
#print axioms coppersmith_zero_info_norm_lower_bound
#print axioms harvey_one_fifth_balance_min
#print axioms dickson_initial_and_recurrence
#print axioms dickson_trace_eval
#print axioms dickson_recurrence_congruence
#print axioms dickson_congruence_at_both_primes
#print axioms hgj_representation_count
#print axioms hgj_representation_count_product
#print axioms hgj_quotient_merge_iff
#print axioms binary_ideal_det
#print axioms binary_ideal_off_axis
#print axioms binary_ideal_minimum
#print axioms fermat_network_wire_bound
