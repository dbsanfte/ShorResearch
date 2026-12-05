import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Jacobi sums, Weil bounds, and phase-aware class group estimates

The trivial and quadratic characters contribute the two exceptional terms in the
Jacobi spectrum. The phase estimates split the energy between a retained set of
characters and its complement.
-/

namespace ShorResearch

open Finset

noncomputable section

section Jacobi

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic character modulo a prime, with its values cast to the complex numbers. -/
abbrev eta (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private theorem eta_properties (hp : 3 ≤ p) : eta p ≠ 1 ∧ (eta p)⁻¹ = eta p := by
  constructor
  · have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    obtain ⟨v, hv⟩ := quadraticChar_exists_neg_one' hchar
    intro h
    have h' := DFunLike.congr_fun h (v : ZMod p)
    simp [eta, MulChar.ringHomComp_apply, hv] at h'
    norm_num at h'
  · ext x
    rw [MulChar.inv_apply_eq_inv']
    rcases quadraticChar_dichotomy (Units.ne_zero x) with hx | hx <;>
      simp [eta, MulChar.ringHomComp_apply, hx]

/-- Every character other than the trivial and quadratic characters gives squared norm `p`. -/
theorem jacobi_sum_quadratic_norm_sq (hp : 3 ≤ p) (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) (hdiff : χ ≠ eta p) : ‖jacobiSum χ (eta p)‖ ^ 2 = (p : ℝ) := by
  obtain ⟨hη, hinv⟩ := eta_properties hp
  have hprod : χ * eta p ≠ 1 := fun h =>
    hdiff ((eq_inv_of_mul_eq_one_left h).trans hinv)
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  have hj := jacobiSum_mul_jacobiSum_inv hchar hχ hη hprod
  have hc : star (jacobiSum χ (eta p)) = jacobiSum χ⁻¹ (eta p)⁻¹ := by
    simp only [jacobiSum, star_sum, star_mul, MulChar.star_apply', mul_comm]
  rw [← hc] at hj
  change jacobiSum χ (eta p) * (starRingEnd ℂ) (jacobiSum χ (eta p)) = _ at hj
  rw [Complex.mul_conj, ZMod.card] at hj
  rw [Complex.sq_norm]
  exact_mod_cast hj

/-- Sum a function of the squared norm by separating the two exceptional characters. -/
private theorem jacobi_moment (hp : 3 ≤ p) (g : ℝ → ℝ) :
    (∑ χ : DirichletCharacter ℂ p, g (‖jacobiSum χ (eta p)‖ ^ 2)) =
      ((p : ℝ) - 3) * g p + g 1 + g 1 := by
  classical
  obtain ⟨hn, hinv⟩ := eta_properties hp
  let T := (univ.erase (1 : DirichletCharacter ℂ p)).erase (eta p)
  have hmem : eta p ∈ univ.erase 1 := by simp [hn]
  have hcard : T.card = p - 3 := by
    dsimp [T]
    rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ _), card_univ,
      ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.totient_prime (Fact.out : p.Prime)]
    omega
  have hflat (χ) (hχ : χ ∈ T) : ‖jacobiSum χ (eta p)‖ ^ 2 = (p : ℝ) :=
    jacobi_sum_quadratic_norm_sq hp χ (mem_erase.mp (mem_erase.mp hχ).2).1 (mem_erase.mp hχ).1
  have hself := jacobiSum_nontrivial_inv hn
  rw [hinv] at hself
  have hunit := (eta p).unit_norm_eq_one (-1 : (ZMod p)ˣ)
  change ‖(eta p) (-1 : ZMod p)‖ = 1 at hunit
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ p)),
    ← sum_erase_add _ _ hmem, jacobiSum_one_nontrivial hn, hself, norm_neg, hunit]
  simp only [norm_neg, norm_one, one_pow]
  change (∑ χ ∈ T, g (‖jacobiSum χ (eta p)‖ ^ 2)) + g 1 + g 1 = _
  rw [sum_congr rfl (fun χ hχ => congrArg g (hflat χ hχ)), sum_const, nsmul_eq_mul, hcard,
    Nat.cast_sub hp, Nat.cast_ofNat]

/-- Effective sparsity over all characters, including both exceptional characters. -/
theorem shifted_jacobi_effective_sparsity (hp : 3 ≤ p) :
    (∑ χ : DirichletCharacter ℂ p, ‖jacobiSum χ (eta p)‖ ^ 2) ^ 2 /
      (∑ χ : DirichletCharacter ℂ p, (‖jacobiSum χ (eta p)‖ ^ 2) ^ 2) =
      ((p : ℝ) - 1) ^ 2 * ((p : ℝ) - 2) ^ 2 / (2 + ((p : ℝ) - 3) * (p : ℝ) ^ 2) := by
  have h₁ := jacobi_moment hp id
  simp only [id_eq] at h₁
  rw [h₁, jacobi_moment hp (fun x => x ^ 2)]
  ring

end Jacobi

/-- Strict bounds for the real-valued Jacobi sparsity formula. -/
theorem shifted_jacobi_effective_sparsity_bounds {z : ℝ} (hz : 5 ≤ z) :
    z - 3 < (z - 1) ^ 2 * (z - 2) ^ 2 / (2 + (z - 3) * z ^ 2) ∧
      (z - 1) ^ 2 * (z - 2) ^ 2 / (2 + (z - 3) * z ^ 2) < z := by
  have hz₃ : 0 < z - 3 := by linarith
  have hden : 0 < 2 + (z - 3) * z ^ 2 := by positivity
  constructor
  · apply (lt_div_iff₀ hden).2
    nlinarith only [mul_pos (show 0 < z - 1 by linarith) (show 0 < 4 * z - 10 by linarith)]
  · apply (div_lt_iff₀ hden).2
    nlinarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 3 * z - 13 by linarith), hz]

/-- A Weil amplitude cap gives a sparsity floor when the nonzero mass is at least one half. -/
theorem weil_curve_effective_sparsity_floor {E0 M D N r : ℝ} (hD : 0 < D)
    (hN : 0 < N) (hr : 0 < r) (hM : 0 < M) (hE : 1 / 2 ≤ E0)
    (hcap : M ≤ D ^ 2 * Real.sqrt N / r) :
    r ^ 2 / (2 * D ^ 4 * N) ≤ E0 / M ^ 2 := by
  have hs := pow_le_pow_left₀ (mul_nonneg hM.le hr.le) ((le_div_iff₀ hr).mp hcap) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hN.le] at hs
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hs, mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ 2 * D ^ 4 * N)]

/-- Squaring the strict remainder test bounds the total energy product. -/
theorem phase_aware_remainder_necessary {U V u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huU : u ≤ U) (hvV : v ≤ V)
    (h : Real.sqrt ((U - u) * (V - v)) < 1 + Real.sqrt (u * v)) :
    U * V < 1 + U * v + V * u + 2 * Real.sqrt (u * v) := by
  have h₁ := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr huU) (sub_nonneg.mpr hvV))
  have h₂ := Real.sq_sqrt (mul_nonneg hu hv)
  nlinarith only [h₁, h₂, mul_pos (sub_pos.mpr h)
    (show 0 < 1 + Real.sqrt (u * v) + Real.sqrt ((U - u) * (V - v)) by positivity)]

/-- Per-character amplitude caps bound the number of retained characters from below. -/
theorem phase_aware_character_count_lb {U V u v L d : ℝ} (j : ℕ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huU : u ≤ U) (hvV : v ≤ V)
    (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hx : u ≤ (j : ℝ) * L ^ 2) (hy : v ≤ (j : ℝ) * d ^ 2)
    (h : Real.sqrt ((U - u) * (V - v)) < 1 + Real.sqrt (u * v))
    (hden : 0 < U * d ^ 2 + V * L ^ 2 + 2 * L * d) :
    (U * V - 1) / (U * d ^ 2 + V * L ^ 2 + 2 * L * d) < (j : ℝ) := by
  have hprod := mul_le_mul hx hy hv (by positivity)
  have hs : Real.sqrt (u * v) ≤ (j : ℝ) * L * d := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith only [hprod]⟩
  apply (div_lt_iff₀ hden).2
  nlinarith only [phase_aware_remainder_necessary hu hv huU hvV h, hs,
    mul_le_mul_of_nonneg_left hy (hu.trans huU), mul_le_mul_of_nonneg_left hx (hv.trans hvV)]

/-- The normalized remainder obstruction forces at least one captured energy fraction
above `(1 - ε) / 2`. -/
theorem phase_aware_energy_fraction_lb {A0 B0 ε : ℝ} (hA : 0 ≤ A0) (hB : 0 ≤ B0)
    (hε : 0 ≤ ε) (h : 1 < ε ^ 2 + A0 + B0 + 2 * ε * Real.sqrt (A0 * B0)) :
    (1 - ε) / 2 < max A0 B0 := by
  have ha := le_max_left A0 B0
  have hb := le_max_right A0 B0
  have hm := hA.trans ha
  have hs : Real.sqrt (A0 * B0) ≤ max A0 B0 :=
    Real.sqrt_le_iff.mpr ⟨hm, by simpa only [sq] using mul_le_mul ha hb hB hm⟩
  by_contra! hsmall
  nlinarith only [h, ha, hb, mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * ε),
    mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2 * (1 + ε))]

/-- Cauchy–Schwarz on the retained characters and on their complement bounds the full
sum of amplitudes by the two corresponding energies. -/
theorem phase_aware_l1_tail_energy_lb {I : Type*} [DecidableEq I] (s J : Finset I)
    (hJ : J ⊆ s) (y : I → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, y i) ≤ Real.sqrt ((J.card : ℝ) * ∑ i ∈ J, y i ^ 2) +
      Real.sqrt (((s \ J).card : ℝ) * ∑ i ∈ s \ J, y i ^ 2) := by
  have bound (T : Finset I) (hT : T ⊆ s) :
      (∑ i ∈ T, y i) ≤ Real.sqrt ((T.card : ℝ) * ∑ i ∈ T, y i ^ 2) := by
    have hsum := sum_nonneg (s := T) fun i hi => hy i (hT hi)
    simpa only [Real.sqrt_sq hsum] using
      Real.sqrt_le_sqrt (sq_sum_le_card_mul_sum_sq (s := T) (f := y))
  calc
    _ = (∑ i ∈ J, y i) + ∑ i ∈ s \ J, y i := by rw [add_comm, sum_sdiff hJ]
    _ ≤ _ := add_le_add (bound J hJ) (bound (s \ J) sdiff_subset)

section Orbit

variable {N r : ℕ} [NeZero N] [NeZero r]

/-- The normalized Fourier coefficient at frequency `k` of the orbit phase indexed by `h`. -/
def stdAddCharOrbitKernel (b : ZMod r → ZMod N) (k : ZMod r) (h : ZMod N) : ℂ :=
  (∑ t, ZMod.stdAddChar (h * b t) * ZMod.stdAddChar (-(k * t))) / (r : ℂ)

private theorem stdAddChar_sum_mul {n : ℕ} [NeZero n] (x : ZMod n) :
    (∑ h : ZMod n, ZMod.stdAddChar (x * h)) = if x = 0 then (n : ℂ) else 0 := by
  split_ifs with hx
  · simp [hx, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hx)

private theorem star_stdAddChar {n : ℕ} [NeZero n] (x : ZMod n) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) :=
  (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm

/-- Distinct rows of the orbit kernel are orthogonal. Each row has squared norm `N / r`. -/
theorem stdAddChar_orbit_row_orthogonality (b : ZMod r → ZMod N) (hb : Function.Injective b)
    (k l : ZMod r) :
    (∑ h, stdAddCharOrbitKernel b k h * star (stdAddCharOrbitKernel b l h)) =
      if k = l then (N : ℂ) / r else 0 := by
  classical
  let A (t : ZMod r) := ZMod.stdAddChar (-(k * t))
  let B (u : ZMod r) := ZMod.stdAddChar (l * u)
  have core (t u : ZMod r) :
      (∑ h : ZMod N, (ZMod.stdAddChar (h * b t) * A t) * (ZMod.stdAddChar (-(h * b u)) * B u)) =
        if t = u then (N : ℂ) * (A t * B u) else 0 := by
    calc
      _ = ∑ h : ZMod N, ZMod.stdAddChar ((b t - b u) * h) * (A t * B u) := by
        apply sum_congr rfl
        intro h _
        rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
        simp only [mul_comm (b _) h]
        ring
      _ = _ := by
        rw [← sum_mul, stdAddChar_sum_mul]
        simp [sub_eq_zero, hb.eq_iff, ite_mul]
  have hh (h : ZMod N) : stdAddCharOrbitKernel b k h * star (stdAddCharOrbitKernel b l h) =
      (∑ t : ZMod r, ∑ u : ZMod r, (ZMod.stdAddChar (h * b t) * A t) *
        (ZMod.stdAddChar (-(h * b u)) * B u)) / ((r : ℂ) * r) := by
    simp [stdAddCharOrbitKernel, A, B, star_div₀, star_mul, star_stdAddChar,
      Finset.mul_sum, div_mul_div_comm, mul_comm]
    rw [sum_comm]
  simp_rw [hh]
  rw [← sum_div, sum_comm]
  conv_lhs => enter [1, 2, t]; rw [sum_comm]
  simp_rw [core]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true]
  rw [← mul_sum]
  have hab (t : ZMod r) : A t * B t = ZMod.stdAddChar ((l - k) * t) := by
    rw [show (l - k) * t = -(k * t) + l * t by ring, AddChar.map_add_eq_mul]
  simp_rw [hab]
  rw [stdAddChar_sum_mul]
  by_cases heq : k = l
  · simp [heq]
    have hr : (r : ℂ) ≠ 0 := NeZero.ne _
    field_simp
  · simp [heq, sub_ne_zero.mpr (Ne.symm heq)]

/-- The powers of a primitive root of order `r` form an injective orbit. -/
theorem stdAddChar_primRoot_row_orthogonality (a : ZMod N) (ha : IsPrimitiveRoot a r)
    (k l : ZMod r) :
    (∑ h, stdAddCharOrbitKernel (fun t : ZMod r => a ^ t.val) k h *
      star (stdAddCharOrbitKernel (fun t : ZMod r => a ^ t.val) l h)) =
        if k = l then (N : ℂ) / r else 0 := by
  apply stdAddChar_orbit_row_orthogonality
  intro i j h
  exact ZMod.val_injective r (ha.pow_inj i.val_lt j.val_lt h)

end Orbit

/-- A probe splits when exactly one local outcome occurs. For local probabilities
in the unit interval, the resulting probability lies in the unit interval. -/
theorem division_probe_split_probability (α β : ℝ) :
    α * (1 - β) + (1 - α) * β = α + β - 2 * α * β ∧
      (0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
        0 ≤ α + β - 2 * α * β ∧ α + β - 2 * α * β ≤ 1) := by
  constructor
  · ring
  · intro hα hα₁ hβ hβ₁
    constructor
    · nlinarith only [mul_nonneg hα (sub_nonneg.mpr hβ₁), mul_nonneg (sub_nonneg.mpr hα₁) hβ]
    · nlinarith only [mul_nonneg hα hβ, mul_nonneg (sub_nonneg.mpr hα₁) (sub_nonneg.mpr hβ₁)]

end

end ShorResearch
