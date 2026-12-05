import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

/-!
# Class groups and Selmer barriers for semiprimes

The forms below use the discriminant convention `b² - 4ac`. The conductor-two
calculation takes place in the integral quadratic order itself. The two cube
maps use Pagano's coordinate order `(v,k,m,l,n,p)` in Part I, equation (3.1).
For congruent-number curves the arithmetic inputs are the root-sign formula
and Monsky's identification of the pure Selmer group with the matrix kernel.
-/

namespace ShorResearch.ClassGroupAndSelmerBarriers

/-- An element killed by both an odd power and squaring is the identity. -/
theorem odd_torsion_disjoint_two_torsion {G : Type*} [Monoid G] {x : G} {k : ℕ}
    (hk : Odd k) (hodd : x ^ k = 1) (htwo : x ^ 2 = 1) : x = 1 := by
  obtain ⟨j, rfl⟩ := hk
  simpa [pow_succ, pow_mul, htwo] using hodd

/-- The discriminant of the integral binary form with coefficients `(a,b,c)`. -/
def formDiscriminant (Q : ℤ × ℤ × ℤ) : ℤ :=
  Q.2.1 ^ 2 - 4 * Q.1 * Q.2.2

/-- Gauss reduction (including the sign convention at ties) and primitivity. -/
abbrev reducedPrimitive (a b c : ℤ) : Prop :=
  0 < a ∧ |b| ≤ a ∧ a ≤ c ∧ ((|b| = a ∨ a = c) → 0 ≤ b) ∧
    Int.gcd (Int.gcd a b) c = 1

private theorem gcd_semiprime_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x : ℤ) :
    Int.gcd x (↑(p * q)) = 1 ↔ ¬ (p : ℤ) ∣ x ∧ ¬ (q : ℤ) ∣ x := by
  change Nat.Coprime x.natAbs (↑(p * q) : ℤ).natAbs ↔ _
  rw [Int.natAbs_natCast, Nat.coprime_mul_iff_right, Nat.coprime_comm (m := p),
    Nat.coprime_comm (m := q), hp.coprime_iff_not_dvd, hq.coprime_iff_not_dvd,
    Int.natCast_dvd, Int.natCast_dvd]

/-- In the balanced range, reduction and a nonzero middle coefficient already
force each coefficient and their product to be coprime to the discriminant's odd part. -/
theorem balanced_reduced_odd_form_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hpq : p < q) (hbal : q < 3 * p) {a b c : ℤ}
    (hd : formDiscriminant (a, b, c) = -4 * ↑(p * q))
    (hb : b ≠ 0) (hba : |b| ≤ a) (hac : a ≤ c) :
    Int.gcd a ↑(p * q) = 1 ∧ Int.gcd b ↑(p * q) = 1 ∧
      Int.gcd c ↑(p * q) = 1 ∧ Int.gcd (a * b * c) ↑(p * q) = 1 := by
  have hdisc : b ^ 2 = 4 * (a * c - (p : ℤ) * q) := by
    dsimp [formDiscriminant] at hd
    linarith
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hqz : (q : ℤ) < 3 * p := by exact_mod_cast hbal
  have haz := (abs_nonneg b).trans hba
  have hbs := sq_le_sq₀ (abs_nonneg b) haz |>.mpr hba
  rw [sq_abs] at hbs
  have has : a ^ 2 < (2 * (p : ℤ)) ^ 2 := by
    nlinarith [mul_nonneg haz (sub_nonneg.mpr hac), mul_lt_mul_of_pos_left hqz hpz]
  have hlt : a < 2 * (p : ℤ) := (sq_lt_sq₀ haz (by positivity)).mp has
  have hev : (2 : ℤ) ∣ b := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow
    (show (2 : ℤ) ∣ b ^ 2 from ⟨2 * (a * c - (p : ℤ) * q), by linarith⟩)
  obtain ⟨t, ht⟩ := hev
  have ht0 : t ≠ 0 := by omega
  have htlt : (t.natAbs : ℤ) < p := by
    rw [Int.natCast_natAbs]
    rw [ht, abs_mul] at hba
    norm_num at hba
    omega
  have excludes (r : ℕ) (hr : r.Prime) (hpr : p ≤ r) (hrN : r ∣ p * q) :
      ¬ (r : ℤ) ∣ a ∧ ¬ (r : ℤ) ∣ b ∧ ¬ (r : ℤ) ∣ c := by
    have hr' := Nat.prime_iff_prime_int.mp hr
    have hr2 : ¬ (r : ℤ) ∣ 2 := by
      have hp2 := hp.two_le
      obtain ⟨j, hj⟩ := hop
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) (show r ∣ 2 by exact_mod_cast h)
      omega
    have hn : ¬ (r : ℤ) ∣ b := by
      rw [ht]
      intro h
      have hrt := Int.natCast_dvd.mp ((hr'.dvd_or_dvd h).resolve_left hr2)
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) hrt
      omega
    have hrpq : (r : ℤ) ∣ (p : ℤ) * q := by exact_mod_cast hrN
    have hnac : ¬ (r : ℤ) ∣ a * c := fun h => hn (hr'.dvd_of_dvd_pow
      (hdisc ▸ dvd_mul_of_dvd_right (dvd_sub h hrpq) 4))
    exact ⟨fun h => hnac (dvd_mul_of_dvd_left h c), hn,
      fun h => hnac (dvd_mul_of_dvd_right h a)⟩
  obtain ⟨hpa, hpb, hpc⟩ := excludes p hp le_rfl (dvd_mul_right p q)
  obtain ⟨hqa, hqb, hqc⟩ := excludes q hq hpq.le (dvd_mul_left q p)
  simp only [gcd_semiprime_iff hp hq]
  exact ⟨⟨hpa, hqa⟩, ⟨hpb, hqb⟩, ⟨hpc, hqc⟩,
    (Nat.prime_iff_prime_int.mp hp).not_dvd_mul ((Nat.prime_iff_prime_int.mp hp).not_dvd_mul hpa hpb) hpc,
    (Nat.prime_iff_prime_int.mp hq).not_dvd_mul ((Nat.prime_iff_prime_int.mp hq).not_dvd_mul hqa hqb) hqc⟩

/-- The leading coefficient of this skew semiprime's reduced form exposes three. -/
theorem skew_semiprime_leak_counterexample :
    Nat.Prime 3 ∧ Nat.Prime 10939 ∧ 32817 = 3 * 10939 ∧
      reducedPrimitive 138 (-42) 241 ∧ formDiscriminant (138, -42, 241) = -4 * 32817 ∧
      Int.gcd 138 32817 = 3 := by
  refine ⟨by decide, by norm_num1, ?_⟩
  decide

/-- Both balanced forms have coprime coefficient products, but subtracting
their trailing coefficients recovers the larger prime. -/
theorem pair_difference_leak_counterexample :
    Nat.Prime 181 ∧ Nat.Prime 191 ∧ 34571 = 181 * 191 ∧ 181 < 191 ∧ 191 < 3 * 181 ∧
      reducedPrimitive 67 (-2) 516 ∧ reducedPrimitive 108 (-46) 325 ∧
      formDiscriminant (67, -2, 516) = -4 * 34571 ∧
      formDiscriminant (108, -46, 325) = -4 * 34571 ∧
      Int.gcd (67 * (-2) * 516) 34571 = 1 ∧ Int.gcd (108 * (-46) * 325) 34571 = 1 ∧
      Int.gcd (516 - 325) 34571 = 191 := by
  refine ⟨by norm_num1, by norm_num1, ?_⟩
  decide

/-- The ideal attached to the conductor-two form, in the order with basis
`1, √(-N)`. -/
def conductorTwoIdeal (N : ℕ) : Ideal (Zsqrtd (-(N : ℤ))) :=
  Ideal.span {4, 1 + Zsqrtd.sqrtd}

/-- Write `N = 8m + 3`. Each of the four degree-three generator products
has an explicit quotient by eight in the quadratic order. -/
theorem conductor_two_cube_generators {N : ℕ} (hN : N % 8 = 3) :
    let m : ℤ := ↑(N / 8)
    let t : Zsqrtd (-(N : ℤ)) := 1 + Zsqrtd.sqrtd
    (4 : Zsqrtd (-(N : ℤ))) ^ 3 = 8 * 8 ∧
      4 ^ 2 * t = 8 * (2 + 2 * Zsqrtd.sqrtd) ∧
      4 * t ^ 2 = 8 * ⟨-4 * m - 1, 1⟩ ∧ t ^ 3 = 8 * ⟨-3 * m - 1, -m⟩ := by
  have h : (N : ℤ) = 8 * ((N : ℤ) / 8) + 3 := by omega
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> ext <;>
    simp [pow_succ] <;> linarith

private theorem span_pair_cube_le {R : Type*} [CommRing R] {a b d : R}
    (h₀ : d ∣ a ^ 3) (h₁ : d ∣ a ^ 2 * b) (h₂ : d ∣ a * b ^ 2) (h₃ : d ∣ b ^ 3) :
    Ideal.span {a, b} ^ 3 ≤ Ideal.span {d} := by
  rw [pow_succ, pow_two, Ideal.span_insert]
  simp only [Ideal.mul_sup, Ideal.sup_mul, Ideal.span_singleton_mul_span_singleton,
    sup_le_iff, Ideal.span_singleton_le_span_singleton]
  simp only [pow_succ, pow_zero, mul_one, mul_left_comm, mul_comm] at *
  tauto

private theorem conductor_two_cube {N : ℕ} (hN : N % 8 = 3) :
    conductorTwoIdeal N ^ 3 = Ideal.span {8} := by
  let m : ℤ := ↑(N / 8)
  let t : Zsqrtd (-(N : ℤ)) := 1 + Zsqrtd.sqrtd
  obtain ⟨h₀, h₁, h₂, h₃⟩ := conductor_two_cube_generators hN
  change 4 * t ^ 2 = 8 * ⟨-4 * m - 1, 1⟩ at h₂
  change t ^ 3 = 8 * ⟨-3 * m - 1, -m⟩ at h₃
  refine le_antisymm (span_pair_cube_le ⟨_, h₀⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ ⟨_, h₃⟩) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  let I := conductorTwoIdeal N
  have ha : (4 : Zsqrtd (-(N : ℤ))) ∈ I := Ideal.subset_span (Set.mem_insert ..)
  have hb : t ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hab : 4 * t ^ 2 ∈ I ^ 3 := by
    rw [pow_succ' I 2]
    exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow hb 2)
  -- Subtract the excess multiple of 64 using the evenness of m(m+1).
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self m
  have comb : (8 : Zsqrtd (-(N : ℤ))) =
      -(t ^ 3 + ↑m * (4 * t ^ 2)) - ↑j * 4 ^ 3 := by
    rw [h₂, h₃, h₀]
    ext <;> simp <;> nlinarith
  rw [comb]
  exact (I ^ 3).sub_mem ((I ^ 3).neg_mem ((I ^ 3).add_mem (Ideal.pow_mem_pow hb 3)
    ((I ^ 3).mul_mem_left _ hab))) ((I ^ 3).mul_mem_left _ (Ideal.pow_mem_pow ha 3))

private theorem conductor_two_nonprincipal {N : ℕ} (hN : N % 8 = 3) (hbig : 19 ≤ N) :
    ¬ (conductorTwoIdeal N).IsPrincipal := by
  intro h
  obtain ⟨g, hg⟩ := h.principal
  change conductorTwoIdeal N = Ideal.span {g} at hg
  have divides (x : Zsqrtd (-(N : ℤ))) (hx : x ∈ conductorTwoIdeal N) : g ∣ x :=
    Ideal.mem_span_singleton.mp (hg ▸ hx)
  have hg4 := divides 4 (Ideal.subset_span (Set.mem_insert ..))
  have hn : g.norm ∣ 16 := by
    obtain ⟨v, hv⟩ := hg4
    have h4 : (4 : Zsqrtd (-(N : ℤ))).norm = 16 := by norm_num [Zsqrtd.norm_def]
    exact ⟨v.norm, by simpa only [Zsqrtd.norm_mul, h4] using congrArg Zsqrtd.norm hv⟩
  have hsmall := Int.le_of_dvd (by decide : (0 : ℤ) < 16) hn
  have him : g.im = 0 := by
    by_contra him
    have hi : 1 ≤ g.im ^ 2 := by have := sq_pos_of_ne_zero him; omega
    rw [Zsqrtd.norm_def] at hsmall
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ N by positivity) (sub_nonneg.mpr hi), sq_nonneg g.re]
  obtain ⟨u, hu⟩ := divides (1 + Zsqrtd.sqrtd) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hre : g.re * u.im = 1 := by simpa [him] using (congrArg Zsqrtd.im hu).symm
  have hi := conductor_two_cube hN
  rw [hg, Ideal.span_singleton_pow] at hi
  have h8 := (Zsqrtd.intCast_dvd 8 (g ^ 3)).mp (Ideal.span_singleton_le_span_singleton.mp hi.le)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hre with hr | hr <;>
    norm_num [pow_succ, him, hr] at h8

/-- For every `N ≥ 19` congruent to three modulo eight, the public form is
primitive and reduced with discriminant `-4N`. Its ideal is nonprincipal
and has principal cube `(8)`, the ideal certificate for exact order three. -/
theorem conductor_two_order_three_form {N : ℕ} (hN : N % 8 = 3) (hbig : 19 ≤ N) :
    reducedPrimitive 4 2 ↑((N + 1) / 4) ∧
      formDiscriminant (4, 2, ↑((N + 1) / 4)) = -4 * (N : ℤ) ∧
      conductorTwoIdeal N ^ 3 = Ideal.span {8} ∧ ¬ (conductorTwoIdeal N).IsPrincipal := by
  refine ⟨⟨by decide, by decide, by omega, fun _ => by decide, ?_⟩,
    ?_, conductor_two_cube hN, conductor_two_nonprincipal hN hbig⟩
  · change Nat.gcd 2 ((N + 1) / 4) = 1
    rw [Nat.gcd_rec, show (N + 1) / 4 % 2 = 1 by omega]
    decide
  · dsimp [formDiscriminant]
    omega

/-- The two form triples in Pagano's partially symmetric cube map (3.1). -/
def cubeFormPair (v k m l n p : ℤ) : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  ((v * n + k * l, l * m - v * p, k * p + m * n),
   (v * m + k ^ 2, l * m + v * p - 2 * k * n, l * p + n ^ 2))

/-- The two slicings of every integral cube have the same discriminant. -/
theorem bhargava_cube_discriminant_eq (v k m l n p : ℤ) :
    formDiscriminant (cubeFormPair v k m l n p).1 =
      formDiscriminant (cubeFormPair v k m l n p).2 := by
  dsimp [cubeFormPair, formDiscriminant]
  ring

/-- A prescribed discriminant forces the fixed-target equation with
`u = bv + 2yk`, where `y,z` are the two leading coefficients. -/
theorem bhargava_cube_fixed_target {v k m l n p N : ℤ}
    (hd : formDiscriminant (cubeFormPair v k m l n p).1 = -4 * N) :
    let (Q, Q') := cubeFormPair v k m l n p
    4 * Q.1 ^ 2 * Q'.1 - (Q.2.1 * v + 2 * Q.1 * k) ^ 2 = 4 * N * v ^ 2 := by
  dsimp [cubeFormPair, formDiscriminant] at *
  linear_combination -(v ^ 2) * hd

/-- The two integral cubes glue as `(Q,Q')` and `(Q',conj Q)` at discriminant `-4·38009`. -/
theorem fixed_discriminant_five_torsion_cert_38009 :
    cubeFormPair 0 9 (-5) 2 (-5) 232 = ((18, -10, 2113), (81, 80, 489)) ∧
      cubeFormPair 1 3 9 16 33 64 = ((81, 80, 489), (18, 10, 2113)) ∧
      formDiscriminant (18, -10, 2113) = -4 * 38009 ∧
      formDiscriminant (81, 80, 489) = -4 * 38009 ∧
      formDiscriminant (18, 10, 2113) = -4 * 38009 := by
  decide

/-- The congruent-number root sign on odd inputs, read from their residue modulo eight. -/
def rootSignModEight (N : ℕ) : ℤ :=
  if N % 8 = 1 ∨ N % 8 = 3 then 1 else -1

/-- The second supplement expresses the public sign as the Jacobi symbol of `-2`. -/
theorem congruent_root_number_mod_eight {N : ℕ} (hN : Odd N) :
    rootSignModEight N = jacobiSym (-2) N := by
  rw [jacobiSym.at_neg_two hN, ZMod.χ₈'_nat_eq_if_mod_eight, Nat.odd_iff.mp hN]
  rfl

/-- Matching residues give equal signs, in particular for a prime and a semiprime. -/
theorem root_sign_eq_of_mod_eight {r N : ℕ} (h : r ≡ N [MOD 8]) :
    rootSignModEight r = rootSignModEight N := by
  unfold rootSignModEight
  rw [show r % 8 = N % 8 from h]

/-- Monsky's matrix for two prime factors both congruent to one modulo eight,
with mutual additive Legendre symbol `s`. -/
def monskyOneModEight (s : ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![s, s, 0, 0; s, s, 0, 0; 0, 0, s, s; 0, 0, s, s]

/-- The two kernel dimensions are four and two. Adding the two rational
two-torsion coordinates gives Selmer dimensions six and four, respectively. -/
theorem monsky_selmer_dim_one_mod_eight :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin (monskyOneModEight 0))) = 4 ∧
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin (monskyOneModEight 1))) = 2 := by
  constructor
  · have h : monskyOneModEight 0 = 0 := by decide
    rw [h, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  · let K := LinearMap.ker (Matrix.mulVecLin (monskyOneModEight 1))
    have mem (x : Fin 4 → ZMod 2) : x ∈ K ↔ x 0 = x 1 ∧ x 2 = x 3 := by
      change (monskyOneModEight 1).mulVec x = 0 ↔ _
      simp [monskyOneModEight, dotProduct, Fin.sum_univ_four, funext_iff,
        Fin.forall_fin_succ, CharTwo.add_eq_zero]
    let e : K ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
      { toFun := fun x => ![x.val 0, x.val 2]
        invFun := fun y => ⟨![y 0, y 0, y 1, y 1], (mem _).mpr ⟨rfl, rfl⟩⟩
        left_inv := by
          intro x
          obtain ⟨h₁, h₂⟩ := (mem x.val).mp x.property
          apply Subtype.ext
          funext i
          fin_cases i <;> first | rfl | exact h₁ | exact h₂
        right_inv := by intro y; funext i; fin_cases i <;> rfl
        map_add' := by intro x y; funext i; fin_cases i <;> rfl
        map_smul' := by intro c x; funext i; fin_cases i <;> rfl }
    exact e.finrank_eq.trans (Module.finrank_fin_fun ..)

private theorem no_two_multiples {r : ℕ} (hr : 3 ≤ r) {x y : ℤ}
    (hxy : x < y) (hd : y - x ≤ 2) (hx : (r : ℤ) ∣ x) (hy : (r : ℤ) ∣ y) : False := by
  have h := Int.le_of_dvd (show 0 < y - x by omega) (dvd_sub hy hx)
  omega

/-- Every length-three integer interval contains a unit modulo `pq`; the CRT
also exhibits a length-two interval in which both integers are nonunits.
Together these give the exact Jacobsthal value three. -/
theorem jacobsthal_odd_semiprime_windows {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 ≤ p) (hpq : p < q) :
    (∀ k : ℤ, Int.gcd k ↑(p * q) = 1 ∨ Int.gcd (k + 1) ↑(p * q) = 1 ∨
      Int.gcd (k + 2) ↑(p * q) = 1) ∧
    ∃ k : ℤ, Int.gcd k ↑(p * q) ≠ 1 ∧ Int.gcd (k + 1) ↑(p * q) ≠ 1 := by
  simp only [ne_eq, gcd_semiprime_iff hp hq]
  constructor
  · intro k
    by_contra! h
    have bad (x : ℤ) (hx : ¬ (p : ℤ) ∣ x → (q : ℤ) ∣ x) : (p : ℤ) ∣ x ∨ (q : ℤ) ∣ x :=
      or_iff_not_imp_left.mpr hx
    rcases bad _ h.1 with h₀ | h₀ <;> rcases bad _ h.2.1 with h₁ | h₁ <;>
      rcases bad _ h.2.2 with h₂ | h₂ <;>
      first
      | exact no_two_multiples (by omega) (by omega) (by omega) h₀ h₁
      | exact no_two_multiples (by omega) (by omega) (by omega) h₀ h₂
      | exact no_two_multiples (by omega) (by omega) (by omega) h₁ h₂
  · let z := Nat.chineseRemainder ((Nat.coprime_primes hp hq).mpr hpq.ne) 1 0
    have hz₁ : (z.val : ℤ) ≡ 1 [ZMOD ↑p] := Int.natCast_modEq_iff.mpr z.property.1
    have hz₂ : (q : ℤ) ∣ z.val := by exact_mod_cast Nat.modEq_zero_iff_dvd.mp z.property.2
    refine ⟨(z.val : ℤ) - 1, fun h => h.1 (Int.modEq_iff_dvd.mp hz₁.symm), ?_⟩
    rw [sub_add_cancel]
    exact fun h => h.2 hz₂

/-- The least length of an integer interval guaranteed to contain a number
coprime to `N`, with the natural infimum convention for the empty set. -/
noncomputable def jacobsthalNumber (N : ℕ) : ℕ :=
  sInf {L : ℕ | ∀ k : ℤ, ∃ i : ℕ, i < L ∧ Int.gcd (k + i) N = 1}

/-- The Jacobsthal number of a product of two distinct odd primes equals three. -/
theorem jacobsthal_odd_semiprime_eq_three {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 ≤ p) (hpq : p < q) : jacobsthalNumber (p * q) = 3 := by
  obtain ⟨cover, k, hk₀, hk₁⟩ := jacobsthal_odd_semiprime_windows hp hq h3 hpq
  apply IsLeast.csInf_eq
  constructor
  · intro x
    rcases cover x with h | h | h
    · exact ⟨0, by decide, by simpa using h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
  · intro L hL
    obtain ⟨i, hi, h⟩ := hL k
    by_contra! hsmall
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · exact hk₀ (by simpa using h)
    · exact hk₁ h

#print axioms odd_torsion_disjoint_two_torsion
#print axioms balanced_reduced_odd_form_coprime
#print axioms skew_semiprime_leak_counterexample
#print axioms pair_difference_leak_counterexample
#print axioms conductor_two_cube_generators
#print axioms conductor_two_order_three_form
#print axioms bhargava_cube_discriminant_eq
#print axioms bhargava_cube_fixed_target
#print axioms fixed_discriminant_five_torsion_cert_38009
#print axioms congruent_root_number_mod_eight
#print axioms root_sign_eq_of_mod_eight
#print axioms monsky_selmer_dim_one_mod_eight
#print axioms jacobsthal_odd_semiprime_windows
#print axioms jacobsthal_odd_semiprime_eq_three

end ShorResearch.ClassGroupAndSelmerBarriers
