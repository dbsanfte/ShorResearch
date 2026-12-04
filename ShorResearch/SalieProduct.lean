import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import ShorResearch.SalieSignal

namespace ShorResearch.SalieProduct

open Finset

/-!
Formalization of the Salié root-trace CRT cosine product, log-magnitude product
identity, piecewise-linear dyadic log amplifier, target-frequency gcd recovery,
and end-to-end Fourier signal lower bound matching `salie_factoring.py` and
connecting into `ShorResearch.SalieSignal`.

Main results:
1. `addPhase` and `salieRootTrace`: additive character `e_N(a) = exp(2πi a / N)`
   with periodicity mod `N`, and complete Salié root trace
   `R_N(t) = ∑_{z ∈ ℤ/Nℤ, z² = 1} e_N(t z)`.
2. `salieRootTrace_odd_prime_pow`: for odd prime `p` and `v ≥ 1`,
   `R_{p^v}(t) = 2 cos(2π t / p^v)`.
3. `salieRootTrace_mul_coprime` & `salieRootTrace_crt_amplification`:
   CRT multiplicativity `R_{mn}(t) = R_m(u_m t) R_n(u_n t)` for coprime `m, n`.
4. `salieRootTrace_eq_prod_cos`: for any odd `N`,
   `R_N(t) = ∏_{p ∣ N} 2 cos(2π u_p t / p^{v_p(N)})`.
5. `prod_abs_two_cos_eq_two` & `sum_logb_abs_two_cos_nonneg`: for odd `m`,
   `∏_{k < m} |2 cos(2π k / m)| = 2` and `∑_{k < m} log₂ |2 cos(2π k / m)| = 1 ≥ 0`,
   lifting to `0 ≤ ∑_{t < N} log₂ ‖R_N(t)‖` for every odd `N`.
6. `salie_target_freq_gcd`: for odd `N`, `p ∣ N`, `m = p^{v_p(N)}`, and
   `(N / m) u ≡ 1 (mod m)`, `gcd(2 u (N / m), N) = N / m`.
7. `piecewiseLog`, `log_sub_le_piecewiseLog_sub`, `piecewiseLog_sub_le`,
   `piecewiseLog_salie_slope_ge`, and `salie_fourier_coeff_lower_bound`:
   slope `≥ 1/8` and full Fourier coefficient lower bound `≥ 1 / (16 ω(N))`
   via `ShorResearch.salie_conditional_coefficient` and
   `ShorResearch.salie_average_coefficient`.
-/

/-! ### 1. Additive Character `e_N` and Complete Salié Root Trace -/

/-- Additive character `e_N(a) = exp(2πi a / N)` on integers modulo `N`. -/
noncomputable def addPhase (N : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ))

/-- Complete Salié root trace `R_N(t) = ∑_{z ∈ ℤ/Nℤ, z² = 1} e_N(t z)`,
defined as `0` at `N = 0`. -/
noncomputable def salieRootTrace (N : ℕ) (t : ℕ) : ℂ :=
  match N with
  | 0 => 0
  | n + 1 =>
    ∑ z : ZMod (n + 1), if z ^ 2 = 1 then addPhase (n + 1) ((t : ℤ) * (z.val : ℤ)) else 0

/-- Periodicity of `addPhase` modulo `N`. -/
theorem addPhase_add_mul {N : ℕ} (hN : N ≠ 0) (a k : ℤ) :
    addPhase N (a + k * (N : ℤ)) = addPhase N a := by
  unfold addPhase
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hsplit :
      2 * Real.pi * Complex.I * ((a + k * (N : ℤ) : ℤ) : ℂ) / (N : ℂ) =
      2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hNc]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `addPhase` depends only on the residue class of the integer argument modulo `N`. -/
theorem addPhase_eq_of_modEq {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a ≡ b [ZMOD (N : ℤ)]) :
    addPhase N a = addPhase N b := by
  have hdvd : (N : ℤ) ∣ a - b := (Int.modEq_iff_dvd.mp h.symm)
  obtain ⟨k, hk⟩ := hdvd
  have hab : a = b + k * (N : ℤ) := by linarith
  rw [hab, addPhase_add_mul hN]

/-- `addPhase` on natural arguments depends only on the residue class modulo `N`. -/
theorem addPhase_nat_eq_of_modEq {N : ℕ} (hN : N ≠ 0) {a b : ℕ} (h : a ≡ b [MOD N]) :
    addPhase N (a : ℤ) = addPhase N (b : ℤ) :=
  addPhase_eq_of_modEq hN (Int.natCast_modEq_iff.mpr h)

/-- Multiplicativity of `addPhase` in its integer argument. -/
theorem addPhase_add (N : ℕ) (a b : ℤ) :
    addPhase N (a + b) = addPhase N a * addPhase N b := by
  unfold addPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Cancellation of a common nonzero factor in `addPhase`. -/
theorem addPhase_mul_cancel_right {m n : ℕ} (hn : n ≠ 0) (a : ℤ) :
    addPhase (m * n) (a * (n : ℤ)) = addPhase m a := by
  unfold addPhase
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  congr 1
  push_cast
  field_simp [hnc]

/-- Cancellation of a common nonzero left factor in `addPhase`. -/
theorem addPhase_mul_cancel_left {m n : ℕ} (hm : m ≠ 0) (a : ℤ) :
    addPhase (m * n) ((m : ℤ) * a) = addPhase n a := by
  rw [mul_comm m n, mul_comm (m : ℤ) a]
  exact addPhase_mul_cancel_right hm a

/-- Pairing opposite phases `e_N(a) + e_N(-a)` produces `2 cos(2π a / N)`. -/
theorem addPhase_add_neg (N : ℕ) (a : ℤ) :
    addPhase N a + addPhase N (-a) =
      2 * (Real.cos (2 * Real.pi * (a : ℝ) / (N : ℝ)) : ℂ) := by
  unfold addPhase
  set θ : ℝ := 2 * Real.pi * (a : ℝ) / (N : ℝ)
  have h1 : 2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  have h2 : 2 * Real.pi * Complex.I * ((-a : ℤ) : ℂ) / (N : ℂ) = -(θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  rw [h1, h2, Complex.ofReal_cos, Complex.cos]
  ring

/-- Explicit sum characterization of `salieRootTrace N t` for nonzero `N`. -/
theorem salieRootTrace_eq_sum {N : ℕ} [NeZero N] (t : ℕ) :
    salieRootTrace N t =
      ∑ z : ZMod N,
        if z ^ 2 = 1 then
          Complex.exp (2 * Real.pi * Complex.I * ((t * z.val : ℕ) : ℂ) / (N : ℂ))
        else 0 := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    simp only [salieRootTrace, addPhase]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs
    · push_cast
      rfl
    · rfl

private theorem salieRootTrace_eq_sum_addPhase {N : ℕ} [NeZero N] (t : ℕ) :
    salieRootTrace N t =
      ∑ z : ZMod N, if z ^ 2 = 1 then addPhase N ((t : ℤ) * (z.val : ℤ)) else 0 := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => rfl

/-- At `N = 1`, the trivial root trace equals `1`. -/
theorem salieRootTrace_one (t : ℕ) : salieRootTrace 1 t = 1 := by
  change (∑ z : ZMod 1, if z ^ 2 = 1 then addPhase 1 ((t : ℤ) * (z.val : ℤ)) else 0) = 1
  rw [Finset.univ_unique, Finset.sum_singleton]
  have h1 : ∀ z : ZMod 1, z ^ 2 = 1 := fun z => Subsingleton.elim _ _
  have hv : ∀ z : ZMod 1, z.val = 0 := fun z => Nat.lt_one_iff.mp (ZMod.val_lt z)
  split_ifs with h
  · rw [hv]
    simp [addPhase]
  · exact absurd (h1 _) h

/-- `salieRootTrace N t` depends only on `t mod N`. -/
theorem salieRootTrace_congr_t {N t₁ t₂ : ℕ} (h : t₁ ≡ t₂ [MOD N]) :
    salieRootTrace N t₁ = salieRootTrace N t₂ := by
  cases N with
  | zero => rfl
  | succ n =>
    simp only [salieRootTrace]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs
    · have hm : t₁ * z.val ≡ t₂ * z.val [MOD n + 1] := h.mul_right z.val
      simpa only [Nat.cast_mul] using addPhase_nat_eq_of_modEq (Nat.succ_ne_zero n) hm
    · rfl

/-- Cosine periodicity `cos(2π a / N) = cos(2π b / N)` for `a ≡ b [MOD N]`. -/
theorem cos_two_pi_div_eq_of_modEq {N a b : ℕ} (hN : N ≠ 0) (h : a ≡ b [MOD N]) :
    Real.cos (2 * Real.pi * (a : ℝ) / (N : ℝ)) = Real.cos (2 * Real.pi * (b : ℝ) / (N : ℝ)) := by
  have h1 : addPhase N (a : ℤ) + addPhase N (-(a : ℤ)) =
      addPhase N (b : ℤ) + addPhase N (-(b : ℤ)) := by
    have hz : (a : ℤ) ≡ (b : ℤ) [ZMOD (N : ℤ)] := Int.natCast_modEq_iff.mpr h
    rw [addPhase_eq_of_modEq hN hz, addPhase_eq_of_modEq hN hz.neg]
  rw [addPhase_add_neg, addPhase_add_neg] at h1
  have h2 : (2 : ℂ) * (Real.cos (2 * Real.pi * (a : ℝ) / (N : ℝ)) : ℂ) =
      (2 : ℂ) * (Real.cos (2 * Real.pi * (b : ℝ) / (N : ℝ)) : ℂ) := by
    simpa only [Int.cast_natCast] using h1
  have h3 : (Real.cos (2 * Real.pi * (a : ℝ) / (N : ℝ)) : ℂ) =
      (Real.cos (2 * Real.pi * (b : ℝ) / (N : ℝ)) : ℂ) :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  exact Complex.ofReal_injective h3

/-! ### 2. Odd Prime-Power Evaluation -/

/-- In `ZMod (p ^ v)` for an odd prime `p` and `v ≥ 1`, the only square roots of `1`
are `1` and `-1`. -/
theorem sq_eq_one_iff_odd_prime_pow {p v : ℕ} (hp : p.Prime) (hodd : Odd p) (hv : 1 ≤ v)
    (z : ZMod (p ^ v)) : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro hz
    have hgt1 : 1 < p ^ v := one_lt_pow₀ hp.one_lt (by omega)
    have hpos : 0 < p ^ v := by omega
    have _ : NeZero (p ^ v) := ⟨hpos.ne'⟩
    have hzval_ne0 : z.val ≠ 0 := by
      intro h0
      have hz0 : z = 0 := by
        rw [← ZMod.natCast_zmod_val z, h0, Nat.cast_zero]
      rw [hz0] at hz
      have h01 : (0 : ZMod (p ^ v)) = 1 := by simpa using hz
      have hdvd : p ^ v ∣ 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa using h01.symm
      have hle : p ^ v ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
      omega
    have hzval_ge1 : 1 ≤ z.val := Nat.pos_of_ne_zero hzval_ne0
    have hdvd_prod : p ^ v ∣ (z.val - 1) * (z.val + 1) := by
      have hsq : ((z.val ^ 2 : ℕ) : ZMod (p ^ v)) = ((1 : ℕ) : ZMod (p ^ v)) := by
        simpa [ZMod.natCast_zmod_val] using hz
      have hmod : z.val ^ 2 ≡ 1 [MOD p ^ v] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hsq
      have hsub : p ^ v ∣ z.val ^ 2 - 1 :=
        (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ z.val ^ 2)).mp hmod.symm
      have hfac : z.val ^ 2 - 1 = (z.val - 1) * (z.val + 1) := by
        zify [hzval_ge1, show 1 ≤ z.val ^ 2 by nlinarith]
        ring
      rwa [← hfac]
    have hnot_both : ¬ (p ∣ z.val - 1 ∧ p ∣ z.val + 1) := by
      rintro ⟨h1, h2⟩
      have h2_eq : (z.val + 1) - (z.val - 1) = 2 := by omega
      have hp2 : p ∣ 2 := h2_eq ▸ Nat.dvd_sub h2 h1
      have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
      have hp_ge2 : 2 ≤ p := hp.two_le
      have hp_eq2 : p = 2 := by omega
      rw [hp_eq2] at hodd
      obtain ⟨k, hk⟩ := hodd
      omega
    by_cases h1 : p ∣ z.val - 1
    · have hndvd : ¬ p ∣ z.val + 1 := fun h2 => hnot_both ⟨h1, h2⟩
      have hcop : (p ^ v).Coprime (z.val + 1) :=
        (hp.coprime_iff_not_dvd.mpr hndvd).pow_left v
      have hdvd1 : p ^ v ∣ z.val - 1 := hcop.dvd_of_dvd_mul_right hdvd_prod
      left
      have hcast : ((z.val - 1 : ℕ) : ZMod (p ^ v)) = 0 :=
        (ZMod.natCast_eq_zero_iff (z.val - 1) (p ^ v)).mpr hdvd1
      rw [Nat.cast_sub hzval_ge1, ZMod.natCast_zmod_val, Nat.cast_one] at hcast
      exact sub_eq_zero.mp hcast
    · have hcop : (p ^ v).Coprime (z.val - 1) :=
        (hp.coprime_iff_not_dvd.mpr h1).pow_left v
      have hdvd2 : p ^ v ∣ z.val + 1 := hcop.dvd_of_dvd_mul_left hdvd_prod
      right
      have hcast : ((z.val + 1 : ℕ) : ZMod (p ^ v)) = 0 :=
        (ZMod.natCast_eq_zero_iff (z.val + 1) (p ^ v)).mpr hdvd2
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at hcast
      exact eq_neg_of_add_eq_zero_left hcast
  · rintro (rfl | rfl) <;> ring

/-- For any odd modulus `m > 1`, `1 ≠ -1` in `ZMod m`. -/
theorem one_ne_neg_one_zmod_of_odd {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    (1 : ZMod m) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod m) = 0 := by
    have : (1 : ZMod m) + 1 = 0 := by
      calc
        (1 : ZMod m) + 1 = 1 + (-1) := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel 1
    simpa [one_add_one_eq_two] using this
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hm2 : m = 2 := by omega
  rw [hm2] at hodd
  obtain ⟨k, hk⟩ := hodd
  omega

/-- For an odd prime `p` and `v ≥ 1`, the Salié root trace evaluates to
`2 cos(2π t / p^v)`. -/
theorem salieRootTrace_odd_prime_pow {p v : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hv : 1 ≤ v) (t : ℕ) :
    salieRootTrace (p ^ v) t =
      2 * (Real.cos (2 * Real.pi * (t : ℝ) / ((p ^ v : ℕ) : ℝ)) : ℂ) := by
  have hgt1 : 1 < p ^ v := one_lt_pow₀ hp.one_lt (by omega)
  have hne0 : p ^ v ≠ 0 := by omega
  have _ : NeZero (p ^ v) := ⟨hne0⟩
  have hpv_odd : Odd (p ^ v) := hodd.pow
  have hne : (1 : ZMod (p ^ v)) ≠ -1 := one_ne_neg_one_zmod_of_odd hgt1 hpv_odd
  rw [salieRootTrace_eq_sum_addPhase]
  have hfilter :
      (∑ z : ZMod (p ^ v), if z ^ 2 = 1 then addPhase (p ^ v) ((t : ℤ) * (z.val : ℤ)) else 0) =
        ∑ z ∈ ({(1 : ZMod (p ^ v)), (-1 : ZMod (p ^ v))} : Finset (ZMod (p ^ v))),
          addPhase (p ^ v) ((t : ℤ) * (z.val : ℤ)) := by
    rw [← Finset.sum_filter]
    congr 1
    ext z
    simp [sq_eq_one_iff_odd_prime_pow hp hodd hv z]
  rw [hfilter, Finset.sum_pair hne]
  have h1_mod : ((t : ℤ) * ((1 : ZMod (p ^ v)).val : ℤ)) ≡ (t : ℤ) [ZMOD ((p ^ v : ℕ) : ℤ)] := by
    have hval1 : (1 : ZMod (p ^ v)).val = 1 := ZMod.val_one'' (by omega)
    rw [hval1]
    simp [Int.ModEq.refl]
  have hm1_mod : ((t : ℤ) * ((-1 : ZMod (p ^ v)).val : ℤ)) ≡ -(t : ℤ) [ZMOD ((p ^ v : ℕ) : ℤ)] := by
    have hmod_neg1 : ((-1 : ZMod (p ^ v)).val : ℤ) ≡ (-1 : ℤ) [ZMOD ((p ^ v : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    simpa using hmod_neg1.mul_left (t : ℤ)
  rw [addPhase_eq_of_modEq hne0 h1_mod, addPhase_eq_of_modEq hne0 hm1_mod, addPhase_add_neg]
  simp only [Int.cast_natCast]

/-! ### 3. CRT Multiplicativity and Amplification -/

/-- CRT factorization of the Salié root trace across coprime positive moduli:
if `u_m * n ≡ 1 [MOD m]` and `u_n * m ≡ 1 [MOD n]`, then
`R_{m * n}(t) = R_m(u_m * t) * R_n(u_n * t)`. -/
theorem salieRootTrace_mul_coprime {m n u_m u_n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) (hum : u_m * n ≡ 1 [MOD m]) (hun : u_n * m ≡ 1 [MOD n]) (t : ℕ) :
    salieRootTrace (m * n) t = salieRootTrace m (u_m * t) * salieRootTrace n (u_n * t) := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : NeZero n := ⟨hn.ne'⟩
  have _ : NeZero (m * n) := ⟨hmn.ne'⟩
  rw [salieRootTrace_eq_sum_addPhase, salieRootTrace_eq_sum_addPhase,
    salieRootTrace_eq_sum_addPhase]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have hphase : ∀ z : ZMod (m * n),
      addPhase (m * n) ((t : ℤ) * (z.val : ℤ)) =
        addPhase m (((u_m * t : ℕ) : ℤ) * ((e z).1.val : ℤ)) *
          addPhase n (((u_n * t : ℕ) : ℤ) * ((e z).2.val : ℤ)) := by
    intro z
    have hx_mod : (e z).1.val ≡ z.val [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      change (ZMod.castHom (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff])
        (ZMod m × ZMod n) z).1 = (z.val : ZMod m)
      rw [ZMod.castHom_apply, Prod.fst_zmod_cast, ← ZMod.natCast_val]
    have hy_mod : (e z).2.val ≡ z.val [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      change (ZMod.castHom (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff])
        (ZMod m × ZMod n) z).2 = (z.val : ZMod n)
      rw [ZMod.castHom_apply, Prod.snd_zmod_cast, ← ZMod.natCast_val]
    have hcrt_m : u_m * n * (e z).1.val + u_n * m * (e z).2.val ≡ z.val [MOD m] := by
      have h1 : u_m * n * (e z).1.val ≡ 1 * z.val [MOD m] := hum.mul hx_mod
      have h2 : u_n * m * (e z).2.val ≡ 0 [MOD m] := by
        rw [Nat.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_left (dvd_mul_left m u_n) _
      simpa using h1.add h2
    have hcrt_n : u_m * n * (e z).1.val + u_n * m * (e z).2.val ≡ z.val [MOD n] := by
      have h1 : u_m * n * (e z).1.val ≡ 0 [MOD n] := by
        rw [Nat.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_left (dvd_mul_left n u_m) _
      have h2 : u_n * m * (e z).2.val ≡ 1 * z.val [MOD n] := hun.mul hy_mod
      simpa using h1.add h2
    have hcrt : t * z.val ≡
        t * (u_m * n * (e z).1.val + u_n * m * (e z).2.val) [MOD m * n] :=
      ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hcrt_m, hcrt_n⟩).symm.mul_left t
    have h1 := addPhase_nat_eq_of_modEq hmn.ne' hcrt
    have halg :
        ((t * (u_m * n * (e z).1.val + u_n * m * (e z).2.val) : ℕ) : ℤ) =
          (((u_m * t : ℕ) : ℤ) * ((e z).1.val : ℤ)) * (n : ℤ) +
            (m : ℤ) * (((u_n * t : ℕ) : ℤ) * ((e z).2.val : ℤ)) := by
      push_cast
      ring
    calc
      addPhase (m * n) ((t : ℤ) * (z.val : ℤ))
          = addPhase (m * n) ((t * z.val : ℕ) : ℤ) := by push_cast; rfl
      _ = addPhase (m * n) ((t * (u_m * n * (e z).1.val + u_n * m * (e z).2.val) : ℕ) : ℤ) := h1
      _ = addPhase (m * n) ((((u_m * t : ℕ) : ℤ) * ((e z).1.val : ℤ)) * (n : ℤ) +
            (m : ℤ) * (((u_n * t : ℕ) : ℤ) * ((e z).2.val : ℤ))) := by rw [halg]
      _ = addPhase (m * n) ((((u_m * t : ℕ) : ℤ) * ((e z).1.val : ℤ)) * (n : ℤ)) *
            addPhase (m * n) ((m : ℤ) * (((u_n * t : ℕ) : ℤ) * ((e z).2.val : ℤ))) :=
          addPhase_add _ _ _
      _ = addPhase m (((u_m * t : ℕ) : ℤ) * ((e z).1.val : ℤ)) *
            addPhase n (((u_n * t : ℕ) : ℤ) * ((e z).2.val : ℤ)) := by
          rw [addPhase_mul_cancel_right hn.ne', addPhase_mul_cancel_left hm.ne']
  have hsum :
      (∑ z : ZMod (m * n), if z ^ 2 = 1 then addPhase (m * n) ((t : ℤ) * (z.val : ℤ)) else 0) =
        ∑ p : ZMod m × ZMod n,
          (if p.1 ^ 2 = 1 then addPhase m (((u_m * t : ℕ) : ℤ) * (p.1.val : ℤ)) else 0) *
          (if p.2 ^ 2 = 1 then addPhase n (((u_n * t : ℕ) : ℤ) * (p.2.val : ℤ)) else 0) := by
    refine Fintype.sum_equiv e.toEquiv _ _ ?_
    intro z
    change (if z ^ 2 = 1 then addPhase (m * n) ((t : ℤ) * (z.val : ℤ)) else 0) =
      (if (e z).1 ^ 2 = 1 then addPhase m (((u_m * t : ℕ) : ℤ) * ((e z).1.val : ℤ)) else 0) *
      (if (e z).2 ^ 2 = 1 then addPhase n (((u_n * t : ℕ) : ℤ) * ((e z).2.val : ℤ)) else 0)
    have hsq : z ^ 2 = 1 ↔ (e z).1 ^ 2 = 1 ∧ (e z).2 ^ 2 = 1 := by
      constructor
      · intro h
        have he : e (z ^ 2) = e 1 := congrArg e h
        rw [map_pow, map_one] at he
        exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      · rintro ⟨h1, h2⟩
        apply e.injective
        rw [map_pow, map_one]
        exact Prod.ext h1 h2
    by_cases hz : z ^ 2 = 1
    · obtain ⟨h1, h2⟩ := hsq.mp hz
      simp only [hz, h1, h2, ↓reduceIte, hphase z]
    · have hnot : ¬ ((e z).1 ^ 2 = 1 ∧ (e z).2 ^ 2 = 1) := fun h => hz (hsq.mpr h)
      by_cases h1 : (e z).1 ^ 2 = 1
      · have h2 : (e z).2 ^ 2 ≠ 1 := fun h2 => hnot ⟨h1, h2⟩
        simp [hz, h1, h2]
      · simp [hz, h1]
  rw [hsum, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]

/-- CRT amplification identity from `salie_factoring.py`: for coprime positive
moduli `N` and `M`, evaluating at `M * t + N * s` multiplies the root traces
without needing explicit modular inverses. -/
theorem salieRootTrace_crt_amplification {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hcop : N.Coprime M) (t s : ℕ) :
    salieRootTrace (N * M) (M * t + N * s) = salieRootTrace N t * salieRootTrace M s := by
  have _ : NeZero N := ⟨hN.ne'⟩
  have _ : NeZero M := ⟨hM.ne'⟩
  let u_N : ℕ := ((M : ZMod N)⁻¹).val
  let u_M : ℕ := ((N : ZMod M)⁻¹).val
  have huN : u_N * M ≡ 1 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one M hcop.symm]
  have huM : u_M * N ≡ 1 [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one N hcop]
  rw [salieRootTrace_mul_coprime hN hM hcop huN huM]
  have ht_mod : u_N * (M * t + N * s) ≡ t [MOD N] := by
    have h1 : u_N * (M * t + N * s) = (u_N * M) * t + N * (u_N * s) := by ring
    rw [h1]
    have h2 : (u_N * M) * t ≡ 1 * t [MOD N] := huN.mul_right t
    have h3 : N * (u_N * s) ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right N _)
    simpa using h2.add h3
  have hs_mod : u_M * (M * t + N * s) ≡ s [MOD M] := by
    have h1 : u_M * (M * t + N * s) = M * (u_M * t) + (u_M * N) * s := by ring
    rw [h1]
    have h2 : M * (u_M * t) ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M _)
    have h3 : (u_M * N) * s ≡ 1 * s [MOD M] := huM.mul_right s
    simpa using h2.add h3
  rw [salieRootTrace_congr_t ht_mod, salieRootTrace_congr_t hs_mod]

/-! ### 4. Global Prime-Power Cosine Product -/

private theorem salieRootTrace_prod_primePowers_of_inv (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p ∧ 1 ≤ e p) :
    ∀ (t : ℕ) (u : ℕ → ℕ),
      (∀ p ∈ S, u p * ((∏ q ∈ S, q ^ e q) / p ^ e p) ≡ 1 [MOD p ^ e p]) →
      salieRootTrace (∏ q ∈ S, q ^ e q) t =
        ∏ p ∈ S, (2 * (Real.cos (2 * Real.pi * ((u p * t : ℕ) : ℝ) / ((p ^ e p : ℕ) : ℝ)) : ℂ)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro t _ _
    simp [salieRootTrace_one]
  | @insert q S hq ih =>
    intro t u hu
    have hq_info := hS q (Finset.mem_insert_self q S)
    have hS_info : ∀ p ∈ S, p.Prime ∧ Odd p ∧ 1 ≤ e p :=
      fun p hp => hS p (Finset.mem_insert_of_mem hp)
    set m := q ^ e q
    set n := ∏ p ∈ S, p ^ e p
    have hm_pos : 0 < m := pow_pos hq_info.1.pos _
    have hn_pos : 0 < n := Finset.prod_pos (fun p hp => pow_pos (hS_info p hp).1.pos _)
    have hcop : m.Coprime n := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_prime := (hS_info p hp).1
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact ((hq_info.1.coprime_iff_not_dvd.mpr
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq_info.1 hp_prime).mp hd))).pow_left _).pow_right _
    have hprod_eq : (∏ p ∈ insert q S, p ^ e p) = m * n := Finset.prod_insert hq
    rw [hprod_eq, Finset.prod_insert hq]
    have huq : u q * n ≡ 1 [MOD m] := by
      have h := hu q (Finset.mem_insert_self q S)
      rwa [hprod_eq, Nat.mul_div_cancel_left n hm_pos] at h
    let u_n : ℕ := ((m : ZMod n)⁻¹).val
    have _ : NeZero n := ⟨hn_pos.ne'⟩
    have hun : u_n * m ≡ 1 [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one m hcop]
    rw [salieRootTrace_mul_coprime hm_pos hn_pos hcop huq hun,
      salieRootTrace_odd_prime_pow hq_info.1 hq_info.2.1 hq_info.2.2]
    congr 1
    let u' : ℕ → ℕ := fun p => u p * m
    have hu' : ∀ p ∈ S, u' p * (n / p ^ e p) ≡ 1 [MOD p ^ e p] := by
      intro p hp
      have hp_dvd_n : p ^ e p ∣ n := Finset.dvd_prod_of_mem (fun r => r ^ e r) hp
      have hdiv : m * (n / p ^ e p) = (m * n) / p ^ e p := (Nat.mul_div_assoc m hp_dvd_n).symm
      have h := hu p (Finset.mem_insert_of_mem hp)
      rw [hprod_eq, ← hdiv] at h
      simpa only [u', mul_assoc] using h
    rw [ih hS_info (u_n * t) u' hu']
    apply Finset.prod_congr rfl
    intro p hp
    have hp_dvd_n : p ^ e p ∣ n := Finset.dvd_prod_of_mem (fun r => r ^ e r) hp
    have hp_ne0 : p ^ e p ≠ 0 := (pow_pos (hS_info p hp).1.pos _).ne'
    have hun_p : u_n * m ≡ 1 [MOD p ^ e p] := hun.of_dvd hp_dvd_n
    have hmod : u' p * (u_n * t) ≡ u p * t [MOD p ^ e p] := by
      have heq : u' p * (u_n * t) = (u_n * m) * (u p * t) := by
        dsimp only [u']
        ring
      rw [heq]
      simpa using hun_p.mul_right (u p * t)
    congr 1
    exact congrArg Complex.ofReal (cos_two_pi_div_eq_of_modEq hp_ne0 hmod)

/-- For any odd `N` and any choice of CRT inverse weights `u p` satisfying
`u p * (N / p^{v_p(N)}) ≡ 1 [MOD p^{v_p(N)}]`, the complete Salié root trace
factors into the cosine product over prime powers of `N`. -/
theorem salieRootTrace_eq_prod_cos_of_inv {N : ℕ} (hodd : Odd N) (t : ℕ) (u : ℕ → ℕ)
    (hu : ∀ p ∈ N.primeFactors,
      u p * (N / p ^ N.factorization p) ≡ 1 [MOD p ^ N.factorization p]) :
    salieRootTrace N t =
      ∏ p ∈ N.primeFactors,
        (2 * (Real.cos (2 * Real.pi * ((u p * t : ℕ) : ℝ) /
          ((p ^ N.factorization p : ℕ) : ℝ)) : ℂ)) := by
  have hN_ne : N ≠ 0 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have hprod_eq : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N :=
    Nat.prod_factorization_pow_eq_self hN_ne
  have hS : ∀ p ∈ N.primeFactors, p.Prime ∧ Odd p ∧ 1 ≤ N.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact ⟨hpp, hodd.of_dvd_nat hdvd, hpp.factorization_pos_of_dvd hN_ne hdvd⟩
  have hu' : ∀ p ∈ N.primeFactors,
      u p * ((∏ q ∈ N.primeFactors, q ^ N.factorization q) / p ^ N.factorization p) ≡
        1 [MOD p ^ N.factorization p] := by
    simpa only [hprod_eq] using hu
  have hres := salieRootTrace_prod_primePowers_of_inv N.primeFactors N.factorization hS t u hu'
  simpa only [hprod_eq] using hres

/-- For any odd `N`, the complete Salié root trace equals the CRT product of
`2 cos(2π u_p t / p^{v_p(N)})` with canonical inverse weights
`u_p = ((N / p^{v_p(N)})⁻¹ : ZMod (p^{v_p(N)})).val`. -/
theorem salieRootTrace_eq_prod_cos {N : ℕ} (hodd : Odd N) (t : ℕ) :
    salieRootTrace N t =
      ∏ p ∈ N.primeFactors,
        (2 * (Real.cos (2 * Real.pi *
          ((((N / p ^ N.factorization p : ZMod (p ^ N.factorization p))⁻¹).val * t : ℕ) : ℝ) /
          ((p ^ N.factorization p : ℕ) : ℝ)) : ℂ)) := by
  have hN_ne : N ≠ 0 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  refine salieRootTrace_eq_prod_cos_of_inv hodd t
    (fun p => ((N / p ^ N.factorization p : ZMod (p ^ N.factorization p))⁻¹).val) ?_
  intro p hp
  have hp_pos : 0 < p ^ N.factorization p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have _ : NeZero (p ^ N.factorization p) := ⟨hp_pos.ne'⟩
  have hcop : (N / p ^ N.factorization p).Coprime (p ^ N.factorization p) :=
    ((Nat.coprime_ordCompl (Nat.prime_of_mem_primeFactors hp) hN_ne).pow_left _).symm
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one _ hcop]

/-! ### 5. Exact Cosine Product and Base-2 Log-Magnitude Identity -/

/-- For any primitive `m`-th root of unity `ω` in `ℂ`,
`∏_{k < m} (X - C (ω ^ k)) = X ^ m - 1`. -/
private theorem prod_X_sub_C_pow_eq_X_pow_sub_one {m : ℕ} (hm : 0 < m)
    {ω : ℂ} (hω : IsPrimitiveRoot ω m) :
    (∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ω ^ k))) =
      Polynomial.X ^ m - 1 := by
  set P : Polynomial ℂ := ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ω ^ k))
  set Q : Polynomial ℂ := Polynomial.X ^ m - 1
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (ω ^ k))
  have hQ_monic : Q.Monic := Polynomial.monic_X_pow_sub_C (1 : ℂ) hm.ne'
  have hP_deg : P.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (ω ^ k))]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hQ_deg : Q.natDegree = m := by
    simpa [Q] using Polynomial.natDegree_X_pow_sub_C (n := m) (r := (1 : ℂ))
  have hdvd : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      have hne : ω ^ i ≠ ω ^ j := fun heq =>
        hij (hω.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) heq)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro k _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm k m, pow_mul, hω.pow_eq_one, one_pow, sub_self]
  obtain ⟨R, hR⟩ := hdvd
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR
    exact hQ_monic.ne_zero hR
  have hR_deg : R.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hR
    rw [hQ_deg, Polynomial.natDegree_mul hP_monic.ne_zero hR_ne, hP_deg] at hdeg
    omega
  have hR_lc : R.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hR
    rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR_one : R = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
    have hcoeff0 : R.coeff 0 = R.leadingCoeff := by
      rw [← hR_deg]
      rfl
    rw [hcoeff0, hR_lc, map_one]
  rw [hR, hR_one, mul_one]

/-- For odd `m`, `∏_{k < m} (1 + exp(2πi / m)^{2k}) = 2`. -/
theorem prod_one_add_rootOfUnity_sq {m : ℕ} (hodd : Odd m) :
    ∏ k ∈ Finset.range m, (1 + Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ (2 * k)) = 2 := by
  have hm_pos : 0 < m := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm_pos.ne'
  have hcop2 : Nat.Coprime 2 m := by
    obtain ⟨k, rfl⟩ := hodd
    simp
  have hω : IsPrimitiveRoot (ζ ^ 2) m := hζ.pow_of_coprime 2 hcop2
  have hpoly := prod_X_sub_C_pow_eq_X_pow_sub_one hm_pos hω
  have heval := congrArg (Polynomial.eval (-1 : ℂ)) hpoly
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_one] at heval
  have hlhs :
      (∏ k ∈ Finset.range m, (-1 - (ζ ^ 2) ^ k)) =
        (-1 : ℂ) ^ m * ∏ k ∈ Finset.range m, (1 + ζ ^ (2 * k)) := by
    have hterm (k : ℕ) : -1 - (ζ ^ 2) ^ k = (-1 : ℂ) * (1 + ζ ^ (2 * k)) := by
      rw [pow_mul]
      ring
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hlhs, hodd.neg_one_pow] at heval
  linear_combination -heval

/-- Exact cosine-magnitude product for any odd `m`:
`∏_{k < m} |2 cos(2π k / m)| = 2`. -/
theorem prod_abs_two_cos_eq_two {m : ℕ} (hodd : Odd m) :
    ∏ k ∈ Finset.range m, |2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))| = 2 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hnorm_term : ∀ k : ℕ,
      ‖1 + ζ ^ (2 * k)‖ = |2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))| := by
    intro k
    set θ : ℝ := 2 * Real.pi * (k : ℝ) / (m : ℝ)
    have hpow : ζ ^ (2 * k) = Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      simp only [θ]
      push_cast
      ring
    have hfac :
        1 + ζ ^ (2 * k) =
          Complex.exp ((θ : ℂ) * Complex.I) * ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [hpow, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      have hinv : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero]
      linear_combination -hinv
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  calc
    ∏ k ∈ Finset.range m, |2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))|
        = ∏ k ∈ Finset.range m, ‖1 + ζ ^ (2 * k)‖ := by
          apply Finset.prod_congr rfl
          intro k _
          exact (hnorm_term k).symm
    _ = ‖∏ k ∈ Finset.range m, (1 + ζ ^ (2 * k))‖ := (norm_prod _ _).symm
    _ = ‖(2 : ℂ)‖ := by rw [prod_one_add_rootOfUnity_sq hodd]
    _ = 2 := by norm_num

/-- Every term `|2 cos(2π k / m)|` for odd `m` is strictly positive. -/
theorem abs_two_cos_pos_of_odd {m : ℕ} (hodd : Odd m) (k : ℕ) :
    0 < |2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))| := by
  have hm_pos : 0 < m := by
    obtain ⟨j, rfl⟩ := hodd
    omega
  have hmod : k ≡ k % m [MOD m] := (Nat.mod_modEq k m).symm
  rw [cos_two_pi_div_eq_of_modEq hm_pos.ne' hmod]
  have hlt : k % m < m := Nat.mod_lt k hm_pos
  have hne : |2 * Real.cos (2 * Real.pi * ((k % m : ℕ) : ℝ) / (m : ℝ))| ≠ 0 := by
    intro h0
    have hprod0 :
        ∏ j ∈ Finset.range m, |2 * Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ))| = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) h0
    rw [prod_abs_two_cos_eq_two hodd] at hprod0
    norm_num at hprod0
  exact lt_of_le_of_ne (abs_nonneg _) hne.symm

/-- Exact base-2 log-magnitude sum for odd `m`:
`∑_{k < m} log₂ |2 cos(2π k / m)| = 1`. -/
theorem sum_logb_abs_two_cos_eq_one {m : ℕ} (hodd : Odd m) :
    ∑ k ∈ Finset.range m, Real.logb 2 |2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))| = 1 := by
  have hne : ∀ k ∈ Finset.range m, |2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))| ≠ 0 :=
    fun k _ => (abs_two_cos_pos_of_odd hodd k).ne'
  calc
    ∑ k ∈ Finset.range m, Real.logb 2 |2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))|
        = (∑ k ∈ Finset.range m, Real.log |2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))|) /
            Real.log 2 := by
          simp only [Real.logb, Finset.sum_div]
    _ = Real.log (∏ k ∈ Finset.range m, |2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))|) /
          Real.log 2 := by
          rw [Real.log_prod hne]
    _ = Real.log 2 / Real.log 2 := by rw [prod_abs_two_cos_eq_two hodd]
    _ = 1 := div_self (Real.log_pos (by norm_num)).ne'

/-- Nonnegativity of the base-2 log-magnitude sum for odd `m`, supplying the
`E[log A] ≥ 0` hypothesis of `ShorResearch.SalieSignal`. -/
theorem sum_logb_abs_two_cos_nonneg {m : ℕ} (hodd : Odd m) :
    0 ≤ ∑ k ∈ Finset.range m, Real.logb 2 |2 * Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))| := by
  rw [sum_logb_abs_two_cos_eq_one hodd]
  norm_num

private theorem coprime_of_mul_modEq_one {a b m : ℕ} (h : a * b ≡ 1 [MOD m]) : a.Coprime m := by
  have hgcd : (a * b).gcd m = 1 := by
    rw [Nat.ModEq.gcd_eq h, Nat.gcd_one_left]
  exact (Nat.coprime_mul_iff_left.mp hgcd).1

/-- Re-indexing a periodic sum over `ZMod n` by multiplication with a coprime residue. -/
private theorem sum_zmod_mul_of_coprime {α : Type*} [AddCommMonoid α] {n a : ℕ} [NeZero n]
    (hcop : a.Coprime n) (g : ℕ → α) (hper : ∀ x y : ℕ, x ≡ y [MOD n] → g x = g y) :
    ∑ x : ZMod n, g (a * x.val) = ∑ x : ZMod n, g x.val := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a n).mpr hcop
  let e : ZMod n ≃ ZMod n :=
    { toFun := fun x => (u : ZMod n) * x
      invFun := fun x => ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun x => by simp [← mul_assoc] }
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  apply hper
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [e, Equiv.coe_fn_mk, ZMod.natCast_zmod_val, Nat.cast_mul, hu]

/-- For any odd `N` and any `t`, `‖R_N(t)‖` is strictly positive and bounded by `2^{ω(N)}`. -/
theorem norm_salieRootTrace_bounds {N : ℕ} (hodd : Odd N) (t : ℕ) :
    0 < ‖salieRootTrace N t‖ ∧ ‖salieRootTrace N t‖ ≤ (2 : ℝ) ^ N.primeFactors.card := by
  rw [salieRootTrace_eq_prod_cos hodd t, norm_prod]
  constructor
  · apply Finset.prod_pos
    intro p hp
    have hp_odd : Odd (p ^ N.factorization p) :=
      (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)).pow
    have hnorm :
        ‖(2 : ℂ) * (Real.cos (2 * Real.pi *
            ((((N / p ^ N.factorization p : ZMod (p ^ N.factorization p))⁻¹).val * t : ℕ) : ℝ) /
            ((p ^ N.factorization p : ℕ) : ℝ)) : ℂ)‖ =
          |2 * Real.cos (2 * Real.pi *
            ((((N / p ^ N.factorization p : ZMod (p ^ N.factorization p))⁻¹).val * t : ℕ) : ℝ) /
            ((p ^ N.factorization p : ℕ) : ℝ))| := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact abs_two_cos_pos_of_odd hp_odd _
  · calc
      ∏ p ∈ N.primeFactors,
          ‖(2 : ℂ) * (Real.cos (2 * Real.pi *
            ((((N / p ^ N.factorization p : ZMod (p ^ N.factorization p))⁻¹).val * t : ℕ) : ℝ) /
            ((p ^ N.factorization p : ℕ) : ℝ)) : ℂ)‖
          ≤ ∏ _p ∈ N.primeFactors, (2 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro p _; exact norm_nonneg _
        · intro p _
          rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
      _ = (2 : ℝ) ^ N.primeFactors.card := by rw [Finset.prod_const]

/-- Pointwise upper bound `log₂ ‖R_N(t)‖ ≤ ω(N)` for every odd `N`. -/
theorem logb_norm_salieRootTrace_le {N : ℕ} (hodd : Odd N) (t : ℕ) :
    Real.logb 2 ‖salieRootTrace N t‖ ≤ (N.primeFactors.card : ℝ) := by
  obtain ⟨hpos, hle⟩ := norm_salieRootTrace_bounds hodd t
  calc
    Real.logb 2 ‖salieRootTrace N t‖
        ≤ Real.logb 2 ((2 : ℝ) ^ N.primeFactors.card) :=
      Real.logb_le_logb_of_le (by norm_num) hpos hle
    _ = (N.primeFactors.card : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Nonnegativity of the average base-2 log-magnitude of `‖R_N(t)‖` over `ZMod N`
for every odd `N` (exact `E[log A] ≥ 0` condition across all remaining factors). -/
theorem sum_logb_norm_salieRootTrace_nonneg {N : ℕ} (hodd : Odd N) :
    0 ≤ ∑ t ∈ Finset.range N, Real.logb 2 ‖salieRootTrace N t‖ := by
  have hN_ne : N ≠ 0 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have hmain : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p ∧ 1 ≤ N.factorization p) →
      0 ≤ ∑ t ∈ Finset.range (∏ p ∈ S, p ^ N.factorization p),
        Real.logb 2 ‖salieRootTrace (∏ p ∈ S, p ^ N.factorization p) t‖ := by
    classical
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      simp [salieRootTrace_one]
    | @insert q S hq ih =>
      intro hS
      have hq_info := hS q (Finset.mem_insert_self q S)
      have hS_info : ∀ p ∈ S, p.Prime ∧ Odd p ∧ 1 ≤ N.factorization p :=
        fun p hp => hS p (Finset.mem_insert_of_mem hp)
      set m := q ^ N.factorization q
      set n := ∏ p ∈ S, p ^ N.factorization p
      have hm_pos : 0 < m := pow_pos hq_info.1.pos _
      have hn_pos : 0 < n := Finset.prod_pos (fun p hp => pow_pos (hS_info p hp).1.pos _)
      have hmn_pos : 0 < m * n := Nat.mul_pos hm_pos hn_pos
      have hm_odd : Odd m := hq_info.2.1.pow
      have hn_odd : Odd n := by
        refine Finset.prod_induction (fun p => p ^ N.factorization p) Odd
          (fun _ _ ha hb => ha.mul hb) odd_one (fun p hp => (hS_info p hp).2.1.pow)
      have hcop : m.Coprime n := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hp_prime := (hS_info p hp).1
        have hne : q ≠ p := fun h => hq (h ▸ hp)
        exact ((hq_info.1.coprime_iff_not_dvd.mpr
          (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq_info.1 hp_prime).mp hd))).pow_left _).pow_right _
      have _ : NeZero m := ⟨hm_pos.ne'⟩
      have _ : NeZero n := ⟨hn_pos.ne'⟩
      have _ : NeZero (m * n) := ⟨hmn_pos.ne'⟩
      rw [Finset.prod_insert hq]
      change 0 ≤ ∑ t ∈ Finset.range (m * n), Real.logb 2 ‖salieRootTrace (m * n) t‖
      let u_m : ℕ := ((n : ZMod m)⁻¹).val
      let u_n : ℕ := ((m : ZMod n)⁻¹).val
      have hum : u_m * n ≡ 1 [MOD m] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one n hcop.symm]
      have hun : u_n * m ≡ 1 [MOD n] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one m hcop]
      have hum_cop : u_m.Coprime m := coprime_of_mul_modEq_one hum
      have hun_cop : u_n.Coprime n := coprime_of_mul_modEq_one hun
      have hrange_eq (k : ℕ) [NeZero k] (f : ℕ → ℝ) :
          ∑ t ∈ Finset.range k, f t = ∑ t : ZMod k, f t.val := by
        cases k with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ r => exact (Fin.sum_univ_eq_sum_range f (r + 1)).symm
      rw [hrange_eq (m * n)]
      let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
      have hsplit :
          (∑ t : ZMod (m * n), Real.logb 2 ‖salieRootTrace (m * n) t.val‖) =
            ∑ p : ZMod m × ZMod n,
              (Real.logb 2 ‖salieRootTrace m (u_m * p.1.val)‖ +
                Real.logb 2 ‖salieRootTrace n (u_n * p.2.val)‖) := by
        refine Fintype.sum_equiv e.toEquiv _ _ ?_
        intro t
        have hx_mod : (e t).1.val ≡ t.val [MOD m] := by
          rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
          change (ZMod.castHom (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff])
            (ZMod m × ZMod n) t).1 = (t.val : ZMod m)
          rw [ZMod.castHom_apply, Prod.fst_zmod_cast, ← ZMod.natCast_val]
        have hy_mod : (e t).2.val ≡ t.val [MOD n] := by
          rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
          change (ZMod.castHom (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff])
            (ZMod m × ZMod n) t).2 = (t.val : ZMod n)
          rw [ZMod.castHom_apply, Prod.snd_zmod_cast, ← ZMod.natCast_val]
        rw [salieRootTrace_mul_coprime hm_pos hn_pos hcop hum hun,
          salieRootTrace_congr_t (hx_mod.symm.mul_left u_m),
          salieRootTrace_congr_t (hy_mod.symm.mul_left u_n),
          norm_mul,
          Real.logb_mul (norm_salieRootTrace_bounds hm_odd _).1.ne'
            (norm_salieRootTrace_bounds hn_odd _).1.ne']
        rfl
      rw [hsplit, Fintype.sum_prod_type]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      have hsum_m :
          ∑ x : ZMod m, Real.logb 2 ‖salieRootTrace m (u_m * x.val)‖ =
            ∑ x : ZMod m, Real.logb 2 ‖salieRootTrace m x.val‖ :=
        sum_zmod_mul_of_coprime hum_cop (fun a => Real.logb 2 ‖salieRootTrace m a‖)
          (fun _ _ h => by rw [salieRootTrace_congr_t h])
      have hsum_n :
          ∑ y : ZMod n, Real.logb 2 ‖salieRootTrace n (u_n * y.val)‖ =
            ∑ y : ZMod n, Real.logb 2 ‖salieRootTrace n y.val‖ :=
        sum_zmod_mul_of_coprime hun_cop (fun a => Real.logb 2 ‖salieRootTrace n a‖)
          (fun _ _ h => by rw [salieRootTrace_congr_t h])
      rw [hsum_m, hsum_n, ← hrange_eq m (fun a => Real.logb 2 ‖salieRootTrace m a‖),
        ← hrange_eq n (fun a => Real.logb 2 ‖salieRootTrace n a‖)]
      have hm_ge0 : 0 ≤ ∑ t ∈ Finset.range m, Real.logb 2 ‖salieRootTrace m t‖ := by
        have heq :
            ∑ t ∈ Finset.range m, Real.logb 2 ‖salieRootTrace m t‖ =
              ∑ t ∈ Finset.range m, Real.logb 2 |2 * Real.cos (2 * Real.pi * (t : ℝ) / (m : ℝ))| := by
          apply Finset.sum_congr rfl
          intro t _
          rw [salieRootTrace_odd_prime_pow hq_info.1 hq_info.2.1 hq_info.2.2,
            ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [heq]
        exact sum_logb_abs_two_cos_nonneg hm_odd
      have hn_ge0 : 0 ≤ ∑ t ∈ Finset.range n, Real.logb 2 ‖salieRootTrace n t‖ := ih hS_info
      positivity
  have hprod_eq : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N :=
    Nat.prod_factorization_pow_eq_self hN_ne
  have hS : ∀ p ∈ N.primeFactors, p.Prime ∧ Odd p ∧ 1 ≤ N.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact ⟨hpp, hodd.of_dvd_nat hdvd, hpp.factorization_pos_of_dvd hN_ne hdvd⟩
  simpa only [hprod_eq] using hmain N.primeFactors hS

/-! ### 6. Target-Frequency GCD Factoring Recovery -/

/-- Exact gcd recovery step from `salie_factoring.py`: for any odd modulus `N`
(in particular `N > 0`), any `p` (in particular `p ∈ N.primeFactors`), primary
component `m = p^{v_p(N)}`, and `u` satisfying `(N / m) * u ≡ 1 [MOD m]`, we have
`gcd(2 * u * (N / m), N) = N / m`. -/
theorem salie_target_freq_gcd {N p u : ℕ} (hodd : Odd N)
    (hu : (N / p ^ N.factorization p) * u ≡ 1 [MOD p ^ N.factorization p]) :
    Nat.gcd (2 * u * (N / p ^ N.factorization p)) N = N / p ^ N.factorization p := by
  set m := p ^ N.factorization p
  set q := N / m
  have hm_dvd : m ∣ N := Nat.ordProj_dvd N p
  have hmq : m * q = N := Nat.mul_div_cancel' hm_dvd
  have hm_odd : Odd m := hodd.of_dvd_nat hm_dvd
  have h2_cop : Nat.Coprime 2 m := by
    obtain ⟨k, hk⟩ := hm_odd
    rw [hk]
    simp
  have hu_cop : u.Coprime m := coprime_of_mul_modEq_one (by simpa [mul_comm] using hu)
  have h2u_cop : (2 * u).Coprime m := h2_cop.mul_left hu_cop
  calc
    Nat.gcd (2 * u * q) N = Nat.gcd (2 * u * q) (m * q) := by rw [hmq]
    _ = Nat.gcd (2 * u) m * q := Nat.gcd_mul_right (2 * u) q m
    _ = 1 * q := by rw [h2u_cop.gcd_eq_one]
    _ = q := one_mul q

/-- When `N` has at least two distinct prime factors, the recovered gcd
`N / p^{v_p(N)}` is a nontrivial proper divisor of `N`. -/
theorem salie_target_freq_nontrivial {N p : ℕ} (hN : 0 < N) (hp : p ∈ N.primeFactors)
    (hcomp : 2 ≤ N.primeFactors.card) :
    1 < N / p ^ N.factorization p ∧ N / p ^ N.factorization p < N ∧
      N / p ^ N.factorization p ∣ N := by
  set m := p ^ N.factorization p
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hm_dvd : m ∣ N := Nat.ordProj_dvd N p
  have hmq : m * (N / m) = N := Nat.mul_div_cancel' hm_dvd
  have hm_gt1 : 1 < m :=
    one_lt_pow₀ hpp.one_lt (hpp.factorization_pos_of_dvd hN.ne' (Nat.dvd_of_mem_primeFactors hp)).ne'
  have hq_pos : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hN hm_dvd) (by omega)
  have hq_lt : N / m < N := by nlinarith
  have hq_dvd : N / m ∣ N := ⟨m, by rw [mul_comm, hmq]⟩
  have hq_gt1 : 1 < N / m := by
    by_contra hle
    have hq1 : N / m = 1 := by omega
    rw [hq1, mul_one] at hmq
    have hpf : N.primeFactors = {p} := by
      rw [← hmq]
      exact Nat.primeFactors_pow p
        (hpp.factorization_pos_of_dvd hN.ne' (Nat.dvd_of_mem_primeFactors hp)).ne' ▸ hpp.primeFactors
    rw [hpf] at hcomp
    simp at hcomp
  exact ⟨hq_gt1, hq_lt, hq_dvd⟩

/-! ### 7. Piecewise-Linear Dyadic Log Amplifier and Connection to `SalieSignal` -/

/-- Piecewise-linear dyadic logarithm `L(s) = ⌊log₂ s⌋ + s / 2^⌊log₂ s⌋ - 1`
from `salie_factoring.py` (`_linear_log`), defined for `s ≥ 1`. -/
noncomputable def piecewiseLog (s : ℝ) : ℝ :=
  (Nat.floor (Real.logb 2 s) : ℝ) + s / (2 : ℝ) ^ Nat.floor (Real.logb 2 s) - 1

private theorem floor_logb_two_bounds {s : ℝ} (hs : 1 ≤ s) :
    (2 : ℝ) ^ Nat.floor (Real.logb 2 s) ≤ s ∧ s < (2 : ℝ) ^ (Nat.floor (Real.logb 2 s) + 1) := by
  have hs_pos : 0 < s := by linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 s := Real.logb_nonneg (by norm_num) hs
  have hle : (Nat.floor (Real.logb 2 s) : ℝ) ≤ Real.logb 2 s := Nat.floor_le hlog_nonneg
  have hlt : Real.logb 2 s < (Nat.floor (Real.logb 2 s) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hrpow : (2 : ℝ) ^ Real.logb 2 s = s := Real.rpow_logb (by norm_num) (by norm_num) hs_pos
  constructor
  · calc
      (2 : ℝ) ^ Nat.floor (Real.logb 2 s)
          = (2 : ℝ) ^ (Nat.floor (Real.logb 2 s) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = s := hrpow
  · calc
      s = (2 : ℝ) ^ Real.logb 2 s := hrpow.symm
      _ < (2 : ℝ) ^ ((Nat.floor (Real.logb 2 s) : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      _ = (2 : ℝ) ^ (Nat.floor (Real.logb 2 s) + 1 : ℕ) := by
        rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]

private theorem floor_logb_two_eq_of_bounds {j : ℕ} {s : ℝ}
    (hlo : (2 : ℝ) ^ j ≤ s) (hhi : s < (2 : ℝ) ^ (j + 1)) :
    Nat.floor (Real.logb 2 s) = j := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hs_pos : 0 < s := lt_of_lt_of_le h2j_pos hlo
  have h1 : (j : ℝ) ≤ Real.logb 2 s := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2j_pos hlo
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have h2 : Real.logb 2 s < (j : ℝ) + 1 := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hs_pos hhi
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add, Nat.cast_one] at h
    exact h
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) h1)).mpr ⟨h1, h2⟩

private theorem piecewiseLog_two_pow (j : ℕ) : piecewiseLog ((2 : ℝ) ^ j) = (j : ℝ) := by
  have hlo : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ j := le_rfl
  have hhi : (2 : ℝ) ^ j < (2 : ℝ) ^ (j + 1) := by
    rw [pow_succ]
    have : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    linarith
  have hf := floor_logb_two_eq_of_bounds hlo hhi
  unfold piecewiseLog
  rw [hf, div_self (by positivity)]
  ring

private theorem piecewiseLog_dyadic_step :
    ∀ (k j₁ j₂ : ℕ), j₂ = j₁ + k →
      ∀ {s₁ s₂ : ℝ},
        (2 : ℝ) ^ j₁ ≤ s₁ → s₁ < (2 : ℝ) ^ (j₁ + 1) →
        (2 : ℝ) ^ j₂ ≤ s₂ → s₂ < (2 : ℝ) ^ (j₂ + 1) →
        s₁ ≤ s₂ →
        Real.log s₂ - Real.log s₁ ≤ piecewiseLog s₂ - piecewiseLog s₁ ∧
        piecewiseLog s₂ - piecewiseLog s₁ ≤ (s₂ - s₁) / (2 : ℝ) ^ j₁ := by
  intro k
  induction k with
  | zero =>
    intro j₁ j₂ hj s₁ s₂ h1lo h1hi h2lo h2hi hle
    have hj' : j₂ = j₁ := by omega
    rw [hj'] at h2lo h2hi
    have hf1 := floor_logb_two_eq_of_bounds h1lo h1hi
    have hf2 := floor_logb_two_eq_of_bounds h2lo h2hi
    have hdiff : piecewiseLog s₂ - piecewiseLog s₁ = (s₂ - s₁) / (2 : ℝ) ^ j₁ := by
      unfold piecewiseLog
      rw [hf1, hf2, sub_div]
      ring
    rw [hdiff]
    refine ⟨?_, le_rfl⟩
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j₁ := by positivity
    have hs1_pos : 0 < s₁ := lt_of_lt_of_le h2j_pos h1lo
    have hs2_pos : 0 < s₂ := lt_of_lt_of_le hs1_pos hle
    calc
      Real.log s₂ - Real.log s₁ = Real.log (s₂ / s₁) := (Real.log_div hs2_pos.ne' hs1_pos.ne').symm
      _ ≤ s₂ / s₁ - 1 := Real.log_le_sub_one_of_pos (div_pos hs2_pos hs1_pos)
      _ = (s₂ - s₁) / s₁ := by field_simp [hs1_pos.ne']
      _ ≤ (s₂ - s₁) / (2 : ℝ) ^ j₁ :=
        div_le_div_of_nonneg_left (by linarith) h2j_pos h1lo
  | succ k ih =>
    intro j₁ j₂ hj s₁ s₂ h1lo h1hi h2lo h2hi _
    set m : ℝ := (2 : ℝ) ^ (j₁ + 1)
    have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ j₁ := by positivity
    have hs1_pos : 0 < s₁ := lt_of_lt_of_le h2j1_pos h1lo
    have hm_pos : 0 < m := by positivity
    have hm_le_s2 : m ≤ s₂ := by
      have hpow : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ := by
        have hexp : j₁ + 1 ≤ j₂ := by omega
        exact pow_le_pow_right₀ (by norm_num) hexp
      exact hpow.trans h2lo
    have hm_lt : m < (2 : ℝ) ^ (j₁ + 1 + 1) := by
      rw [pow_succ]
      linarith
    have hf1 := floor_logb_two_eq_of_bounds h1lo h1hi
    have hfirst : piecewiseLog m - piecewiseLog s₁ = (m - s₁) / (2 : ℝ) ^ j₁ := by
      rw [piecewiseLog_two_pow]
      unfold piecewiseLog
      rw [hf1]
      have hm_div : m / (2 : ℝ) ^ j₁ = 2 := by
        simp only [m, pow_succ]
        field_simp [h2j1_pos.ne']
      rw [sub_div, hm_div, Nat.cast_add, Nat.cast_one]
      ring
    have hfirst_log : Real.log m - Real.log s₁ ≤ piecewiseLog m - piecewiseLog s₁ := by
      rw [hfirst]
      calc
        Real.log m - Real.log s₁ = Real.log (m / s₁) := (Real.log_div hm_pos.ne' hs1_pos.ne').symm
        _ ≤ m / s₁ - 1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hs1_pos)
        _ = (m - s₁) / s₁ := by field_simp [hs1_pos.ne']
        _ ≤ (m - s₁) / (2 : ℝ) ^ j₁ :=
          div_le_div_of_nonneg_left (by linarith) h2j1_pos h1lo
    have hrest := ih (j₁ + 1) j₂ (by omega) le_rfl hm_lt h2lo h2hi hm_le_s2
    constructor
    · linarith [hfirst_log, hrest.1]
    · have hstep : (s₂ - m) / (2 : ℝ) ^ (j₁ + 1) ≤ (s₂ - m) / (2 : ℝ) ^ j₁ := by
        apply div_le_div_of_nonneg_left (by linarith) h2j1_pos
        rw [pow_succ]
        linarith
      calc
        piecewiseLog s₂ - piecewiseLog s₁
            = (piecewiseLog s₂ - piecewiseLog m) + (piecewiseLog m - piecewiseLog s₁) := by ring
        _ ≤ (s₂ - m) / (2 : ℝ) ^ j₁ + (m - s₁) / (2 : ℝ) ^ j₁ := by linarith [hrest.2, hfirst, hstep]
        _ = (s₂ - s₁) / (2 : ℝ) ^ j₁ := by ring

/-- Lower slope comparison: on `[1, ∞)`, the piecewise-linear amplifier `L`
grows at least as fast as the natural logarithm (`L' ≥ 1/s`). -/
theorem log_sub_le_piecewiseLog_sub {s₁ s₂ : ℝ} (h1 : 1 ≤ s₁) (hle : s₁ ≤ s₂) :
    Real.log s₂ - Real.log s₁ ≤ piecewiseLog s₂ - piecewiseLog s₁ := by
  have h2 : 1 ≤ s₂ := h1.trans hle
  obtain ⟨h1lo, h1hi⟩ := floor_logb_two_bounds h1
  obtain ⟨h2lo, h2hi⟩ := floor_logb_two_bounds h2
  set j₁ := Nat.floor (Real.logb 2 s₁)
  set j₂ := Nat.floor (Real.logb 2 s₂)
  have hj_le : j₁ ≤ j₂ := Nat.floor_mono (Real.logb_le_logb_of_le (by norm_num) (by linarith) hle)
  exact (piecewiseLog_dyadic_step (j₂ - j₁) j₁ j₂ (by omega) h1lo h1hi h2lo h2hi hle).1

/-- Upper slope / Lipschitz bound: on `[1, ∞)`, `L(s₂) - L(s₁) ≤ 2 (s₂ - s₁) / s₁`
(`L' ≤ 2/s`, used for rounding stability in `salie_factoring.py`). -/
theorem piecewiseLog_sub_le {s₁ s₂ : ℝ} (h1 : 1 ≤ s₁) (hle : s₁ ≤ s₂) :
    piecewiseLog s₂ - piecewiseLog s₁ ≤ 2 * (s₂ - s₁) / s₁ := by
  have h2 : 1 ≤ s₂ := h1.trans hle
  obtain ⟨h1lo, h1hi⟩ := floor_logb_two_bounds h1
  obtain ⟨h2lo, h2hi⟩ := floor_logb_two_bounds h2
  set j₁ := Nat.floor (Real.logb 2 s₁)
  set j₂ := Nat.floor (Real.logb 2 s₂)
  have hj_le : j₁ ≤ j₂ := Nat.floor_mono (Real.logb_le_logb_of_le (by norm_num) (by linarith) hle)
  have hstep := (piecewiseLog_dyadic_step (j₂ - j₁) j₁ j₂ (by omega) h1lo h1hi h2lo h2hi hle).2
  have hs1_pos : 0 < s₁ := by linarith
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j₁ := by positivity
  have hs1_lt : s₁ < 2 * (2 : ℝ) ^ j₁ := by
    rw [pow_succ] at h1hi
    linarith
  calc
    piecewiseLog s₂ - piecewiseLog s₁ ≤ (s₂ - s₁) / (2 : ℝ) ^ j₁ := hstep
    _ = 2 * (s₂ - s₁) / (2 * (2 : ℝ) ^ j₁) := by field_simp [h2j_pos.ne']
    _ ≤ 2 * (s₂ - s₁) / s₁ := div_le_div_of_nonneg_left (by linarith) hs1_pos hs1_lt.le

/-- `piecewiseLog` is monotone increasing on `[1, ∞)`. -/
theorem piecewiseLog_monoOn : MonotoneOn piecewiseLog (Set.Ici 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hlog : 0 ≤ Real.log s₂ - Real.log s₁ :=
    sub_nonneg.mpr (Real.log_le_log (by linarith [Set.mem_Ici.mp hs₁]) hle)
  linarith [log_sub_le_piecewiseLog_sub (Set.mem_Ici.mp hs₁) hle]

/-- Elementary slope lower bound `≥ 1/8` for `log(1 + v A √(2 + 2x))` when
`A ≥ 1/2`, `v ≥ 1`, and `-1 ≤ x₁ ≤ x₂ ≤ 1`. -/
theorem log_salie_slope_ge {A v x₁ x₂ : ℝ} (hA : (1 / 2 : ℝ) ≤ A) (hv : 1 ≤ v)
    (hx₁ : -1 ≤ x₁) (hle : x₁ ≤ x₂) (hx₂ : x₂ ≤ 1) :
    (1 / 8 : ℝ) * (x₂ - x₁) ≤
      Real.log (1 + v * A * Real.sqrt (2 + 2 * x₂)) -
        Real.log (1 + v * A * Real.sqrt (2 + 2 * x₁)) := by
  set c : ℝ := v * A
  have hc : (1 / 2 : ℝ) ≤ c := by nlinarith
  set r₁ : ℝ := Real.sqrt (2 + 2 * x₁)
  set r₂ : ℝ := Real.sqrt (2 + 2 * x₂)
  have hr1_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr2_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr1_le2 : r₁ ≤ 2 := by
    have : 2 + 2 * x₁ ≤ 2 ^ 2 := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt this
  have hr2_le2 : r₂ ≤ 2 := by
    have : 2 + 2 * x₂ ≤ 2 ^ 2 := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt this
  have hr_le : r₁ ≤ r₂ := Real.sqrt_le_sqrt (by linarith)
  have hsq_diff : (r₂ - r₁) * (r₁ + r₂) = 2 * (x₂ - x₁) := by
    have h1 : r₁ ^ 2 = 2 + 2 * x₁ := Real.sq_sqrt (by linarith)
    have h2 : r₂ ^ 2 = 2 + 2 * x₂ := Real.sq_sqrt (by linarith)
    nlinarith
  have hd1_pos : 0 < 1 + c * r₁ := by nlinarith
  have hd2_pos : 0 < 1 + c * r₂ := by nlinarith
  have hlog :
      c * (r₂ - r₁) / (1 + c * r₂) ≤ Real.log (1 + c * r₂) - Real.log (1 + c * r₁) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hd1_pos hd2_pos)
    rw [Real.log_div hd1_pos.ne' hd2_pos.ne'] at h1
    have h2 : (1 + c * r₁) / (1 + c * r₂) - 1 = -(c * (r₂ - r₁) / (1 + c * r₂)) := by
      field_simp [hd2_pos.ne']
      ring
    linarith
  have hprod_le : (r₁ + r₂) * (1 + c * r₂) ≤ 16 * c := by
    have ha : r₁ + r₂ ≤ 4 := by linarith
    have hb : 1 + c * r₂ ≤ 4 * c := by nlinarith
    nlinarith
  have hfrac : (1 / 8 : ℝ) * (x₂ - x₁) ≤ c * (r₂ - r₁) / (1 + c * r₂) := by
    rw [le_div_iff₀ hd2_pos]
    have hr_diff_nn : 0 ≤ r₂ - r₁ := by linarith
    have hmul : (r₂ - r₁) * ((r₁ + r₂) * (1 + c * r₂)) ≤ (r₂ - r₁) * (16 * c) :=
      mul_le_mul_of_nonneg_left hprod_le hr_diff_nn
    nlinarith [hsq_diff, hmul]
  exact hfrac.trans hlog

/-- Slope lower bound `≥ 1/8` for the piecewise-linear amplifier
`L(1 + v A √(2 + 2x))` when `A ≥ 1/2`, `v ≥ 1`, and `-1 ≤ x₁ ≤ x₂ ≤ 1`. -/
theorem piecewiseLog_salie_slope_ge {A v x₁ x₂ : ℝ} (hA : (1 / 2 : ℝ) ≤ A) (hv : 1 ≤ v)
    (hx₁ : -1 ≤ x₁) (hle : x₁ ≤ x₂) (hx₂ : x₂ ≤ 1) :
    (1 / 8 : ℝ) * (x₂ - x₁) ≤
      piecewiseLog (1 + v * A * Real.sqrt (2 + 2 * x₂)) -
        piecewiseLog (1 + v * A * Real.sqrt (2 + 2 * x₁)) := by
  have hs1 : 1 ≤ 1 + v * A * Real.sqrt (2 + 2 * x₁) := by
    have : 0 ≤ v * A * Real.sqrt (2 + 2 * x₁) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _)
    linarith
  have hs_le : 1 + v * A * Real.sqrt (2 + 2 * x₁) ≤ 1 + v * A * Real.sqrt (2 + 2 * x₂) := by
    have hsqrt : Real.sqrt (2 + 2 * x₁) ≤ Real.sqrt (2 + 2 * x₂) := Real.sqrt_le_sqrt (by linarith)
    have hvA : 0 ≤ v * A := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact (log_salie_slope_ge hA hv hx₁ hle hx₂).trans (log_sub_le_piecewiseLog_sub hs1 hs_le)

/-- General `MonovaryOn` witness for any amplifier `g` whose increments dominate
`Real.log` on `[1, ∞)` (including both `Real.log` and `piecewiseLog`), ready to
plug directly into `ShorResearch.salie_conditional_coefficient`. -/
theorem monovaryOn_salie_of_log_slope {ι : Type*} (s : Set ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, -1 ≤ x i ∧ x i ≤ 1) {A v : ℝ} (hA : (1 / 2 : ℝ) ≤ A) (hv : 1 ≤ v)
    (g : ℝ → ℝ) (hg : ∀ s₁ s₂ : ℝ, 1 ≤ s₁ → s₁ ≤ s₂ → Real.log s₂ - Real.log s₁ ≤ g s₂ - g s₁) :
    MonovaryOn (fun i => g (1 + v * A * Real.sqrt (2 + 2 * x i)) - (1 / 8 : ℝ) * x i) x s := by
  intro i hi j hj hlt
  have hxi := hx i hi
  have hxj := hx j hj
  have hvA : 0 ≤ v * A := mul_nonneg (by linarith) (by linarith)
  have hs1 : 1 ≤ 1 + v * A * Real.sqrt (2 + 2 * x i) := by
    have : 0 ≤ v * A * Real.sqrt (2 + 2 * x i) := mul_nonneg hvA (Real.sqrt_nonneg _)
    linarith
  have hs_le : 1 + v * A * Real.sqrt (2 + 2 * x i) ≤ 1 + v * A * Real.sqrt (2 + 2 * x j) := by
    have hsqrt := Real.sqrt_le_sqrt (show 2 + 2 * x i ≤ 2 + 2 * x j by linarith)
    nlinarith
  have hslope := (log_salie_slope_ge hA hv hxi.1 hlt.le hxj.2).trans (hg _ _ hs1 hs_le)
  linarith

/-- Specialization of `monovaryOn_salie_of_log_slope` to `piecewiseLog`. -/
theorem monovaryOn_piecewiseLog_salie {ι : Type*} (s : Set ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, -1 ≤ x i ∧ x i ≤ 1) {A v : ℝ} (hA : (1 / 2 : ℝ) ≤ A) (hv : 1 ≤ v) :
    MonovaryOn
      (fun i => piecewiseLog (1 + v * A * Real.sqrt (2 + 2 * x i)) - (1 / 8 : ℝ) * x i) x s :=
  monovaryOn_salie_of_log_slope s x hx hA hv piecewiseLog
    (fun _ _ h1 hle => log_sub_le_piecewiseLog_sub h1 hle)

/-- For odd `m ≥ 3`, `∑_{k < m} cos(4π k / m) = 0` and
`∑_{k < m} cos(4π k / m)^2 = m / 2` (mean `0` and variance `1/2` of `X`). -/
theorem sum_cos_four_pi_and_sq {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    (∑ k ∈ Finset.range m, Real.cos (4 * Real.pi * (k : ℝ) / (m : ℝ))) = 0 ∧
    (∑ k ∈ Finset.range m, Real.cos (4 * Real.pi * (k : ℝ) / (m : ℝ)) ^ 2) = (m : ℝ) / 2 := by
  have hm_pos : 0 < m := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm_pos.ne'
  have hsum_zero : ∀ r : ℕ, ¬ m ∣ r →
      (∑ k ∈ Finset.range m, Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (m : ℝ))) = 0 := by
    intro r hndvd
    have hne1 : ζ ^ r ≠ 1 := fun h1 => hndvd (hζ.dvd_of_pow_eq_one r h1)
    have hgeom : ∑ k ∈ Finset.range m, (ζ ^ r) ^ k = 0 := by
      have h := mul_geom_sum (ζ ^ r) m
      rw [← pow_mul, mul_comm r m, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne1)
    have hre : (∑ k ∈ Finset.range m, (ζ ^ r) ^ k).re =
        ∑ k ∈ Finset.range m, Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (m : ℝ)) := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hexp : (ζ ^ r) ^ k =
          Complex.exp (((2 * Real.pi * (r : ℝ) * (k : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [← pow_mul, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hexp, Complex.exp_ofReal_mul_I_re]
    rw [← hre, hgeom, Complex.zero_re]
  have hndvd2 : ¬ m ∣ 2 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide) hd
    have hm2 : m = 2 := by omega
    rw [hm2] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hndvd4 : ¬ m ∣ 4 := by
    intro hd
    have hcop2 : Nat.Coprime m 2 := by
      obtain ⟨k, rfl⟩ := hodd
      simp [Nat.coprime_two_right]
    have hcop4 : Nat.Coprime m 4 := by
      simpa using hcop2.pow_right 2
    have h1 : m ∣ 1 := by
      rw [← hcop4.gcd_eq_one]
      exact Nat.dvd_gcd dvd_rfl hd
    have hle := Nat.le_of_dvd Nat.one_pos h1
    omega
  have hzero : (∑ k ∈ Finset.range m, Real.cos (4 * Real.pi * (k : ℝ) / (m : ℝ))) = 0 := by
    have h2 := hsum_zero 2 hndvd2
    convert h2 using 2 with k
    congr 1
    push_cast
    ring
  refine ⟨hzero, ?_⟩
  have h4 := hsum_zero 4 hndvd4
  have hsq : ∀ k : ℕ,
      Real.cos (4 * Real.pi * (k : ℝ) / (m : ℝ)) ^ 2 =
        (1 + Real.cos (2 * Real.pi * (4 : ℕ) * (k : ℝ) / (m : ℝ))) / 2 := by
    intro k
    have hangle : 2 * (4 * Real.pi * (k : ℝ) / (m : ℝ)) =
        2 * Real.pi * ((4 : ℕ) : ℝ) * (k : ℝ) / (m : ℝ) := by
      push_cast
      ring
    have hcos2 := Real.cos_two_mul (4 * Real.pi * (k : ℝ) / (m : ℝ))
    rw [hangle] at hcos2
    linarith
  simp_rw [hsq]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, h4, add_zero]

/-- Double-angle magnitude identity `|2 cos θ| = √(2 + 2 cos(2θ))`. -/
private theorem abs_two_cos_eq_sqrt (θ : ℝ) :
    |2 * Real.cos θ| = Real.sqrt (2 + 2 * Real.cos (2 * θ)) := by
  have h : 2 + 2 * Real.cos (2 * θ) = (2 * Real.cos θ) ^ 2 := by
    rw [Real.cos_two_mul]
    ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- Master Fourier coefficient lower bound connecting `salieRootTrace`,
`prod_abs_two_cos_eq_two`, `salie_conditional_coefficient`, and
`salie_average_coefficient`: for any odd `N > 1`, prime `p ∣ N`, amplification
factor `v ≥ 1`, and amplifier `g` whose increments dominate `Real.log` on `[1, ∞)`,
the real Fourier coefficient of `g(1 + v ‖R_N(t)‖)` at target frequency
`k = 2 u (N / m)` is at least `1 / (16 ω(N))`. -/
theorem salie_fourier_coeff_lower_bound_of_log_slope {N p : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hp : p ∈ N.primeFactors) {v : ℝ} (hv : 1 ≤ v) (g : ℝ → ℝ)
    (hg : ∀ s₁ s₂ : ℝ, 1 ≤ s₁ → s₁ ≤ s₂ → Real.log s₂ - Real.log s₁ ≤ g s₂ - g s₁) :
    let m := p ^ N.factorization p
    let u := ((N / m : ZMod m)⁻¹).val
    let k := 2 * u * (N / m)
    1 / (16 * (N.primeFactors.card : ℝ)) ≤
      (∑ t ∈ Finset.range N,
        g (1 + v * ‖salieRootTrace N t‖) *
          Real.cos (2 * Real.pi * ((k * t : ℕ) : ℝ) / (N : ℝ))) / (N : ℝ) := by
  intro m u k
  have hN_pos : 0 < N := by omega
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
  have he_ge1 : 1 ≤ N.factorization p := hpp.factorization_pos_of_dvd hN_pos.ne' hp_dvd
  set q := N / m
  have hm_dvd : m ∣ N := Nat.ordProj_dvd N p
  have hmq : m * q = N := Nat.mul_div_cancel' hm_dvd
  have hm_gt1 : 1 < m := one_lt_pow₀ hpp.one_lt (by omega)
  have hm_pos : 0 < m := by omega
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hN_pos hm_dvd) hm_pos
  have hm_odd : Odd m := hp_odd.pow
  have hq_odd : Odd q := hodd.of_dvd_nat ⟨m, by rw [mul_comm, hmq]⟩
  have hcop : m.Coprime q := (Nat.coprime_ordCompl hpp hN_pos.ne').pow_left _
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  have _ : NeZero q := ⟨hq_pos.ne'⟩
  have _ : NeZero (m * q) := ⟨(Nat.mul_pos hm_pos hq_pos).ne'⟩
  let u_q : ℕ := ((m : ZMod q)⁻¹).val
  have hum : u * q ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one q hcop.symm]
  have huq : u_q * m ≡ 1 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one m hcop]
  have hu_cop : u.Coprime m := coprime_of_mul_modEq_one hum
  have huq_cop : u_q.Coprime q := coprime_of_mul_modEq_one huq
  -- Define component variables X on ZMod m and A on ZMod q
  let X : ZMod m → ℝ := fun t₁ => Real.cos (4 * Real.pi * ((u * t₁.val : ℕ) : ℝ) / (m : ℝ))
  let A : ZMod q → ℝ := fun t₂ => ‖salieRootTrace q (u_q * t₂.val)‖
  let f : ZMod q → ℝ := fun t₂ => Real.logb 2 (A t₂)
  let coeff : ZMod q → ℝ := fun t₂ =>
    (∑ t₁ : ZMod m, g (1 + v * A t₂ * Real.sqrt (2 + 2 * X t₁)) * X t₁) / (m : ℝ)
  have hrange_eq (n : ℕ) [NeZero n] (φ : ℕ → ℝ) :
      ∑ t ∈ Finset.range n, φ t = ∑ t : ZMod n, φ t.val := by
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ r => exact (Fin.sum_univ_eq_sum_range φ (r + 1)).symm
  -- 1. Mean 0 and variance 1/2 for X on ZMod m
  have hX_per : ∀ a b : ℕ, a ≡ b [MOD m] →
      Real.cos (4 * Real.pi * (a : ℝ) / (m : ℝ)) = Real.cos (4 * Real.pi * (b : ℝ) / (m : ℝ)) := by
    intro a b hab
    have h2 : 2 * a ≡ 2 * b [MOD m] := hab.mul_left 2
    have h := cos_two_pi_div_eq_of_modEq hm_pos.ne' h2
    convert h using 2 <;> (push_cast; ring)
  have hX_zero : ∑ t₁ : ZMod m, X t₁ = 0 := by
    have h1 := sum_zmod_mul_of_coprime hu_cop
      (fun a => Real.cos (4 * Real.pi * (a : ℝ) / (m : ℝ))) hX_per
    change ∑ t₁ : ZMod m, Real.cos (4 * Real.pi * ((u * t₁.val : ℕ) : ℝ) / (m : ℝ)) = 0
    rw [h1, ← hrange_eq m (fun a => Real.cos (4 * Real.pi * (a : ℝ) / (m : ℝ)))]
    exact (sum_cos_four_pi_and_sq hm_gt1 hm_odd).1
  have hX_var : (∑ t₁ : ZMod m, X t₁ ^ 2) = ((Finset.univ : Finset (ZMod m)).card : ℝ) / 2 := by
    have h1 := sum_zmod_mul_of_coprime hu_cop
      (fun a => Real.cos (4 * Real.pi * (a : ℝ) / (m : ℝ)) ^ 2)
      (fun a b hab => by rw [hX_per a b hab])
    change ∑ t₁ : ZMod m, Real.cos (4 * Real.pi * ((u * t₁.val : ℕ) : ℝ) / (m : ℝ)) ^ 2 = _
    rw [h1, ← hrange_eq m (fun a => Real.cos (4 * Real.pi * (a : ℝ) / (m : ℝ)) ^ 2),
      Finset.card_univ, ZMod.card]
    exact (sum_cos_four_pi_and_sq hm_gt1 hm_odd).2
  -- 2. Nonnegative conditional coefficient for every t₂ : ZMod q
  have hcoeff_nonneg : ∀ t₂ ∈ (Finset.univ : Finset (ZMod q)), 0 ≤ coeff t₂ := by
    intro t₂ _
    have hA_nn : 0 ≤ A t₂ := norm_nonneg _
    have hmono0 : MonovaryOn
        (fun t₁ => g (1 + v * A t₂ * Real.sqrt (2 + 2 * X t₁)) - 0 * X t₁)
        X ((Finset.univ : Finset (ZMod m)) : Set (ZMod m)) := by
      intro i _ j _ hlt
      simp only [zero_mul, sub_zero]
      have hvA : 0 ≤ v * A t₂ := mul_nonneg (by linarith) hA_nn
      have hs1 : 1 ≤ 1 + v * A t₂ * Real.sqrt (2 + 2 * X i) := by
        have : 0 ≤ v * A t₂ * Real.sqrt (2 + 2 * X i) := mul_nonneg hvA (Real.sqrt_nonneg _)
        linarith
      have hs_le : 1 + v * A t₂ * Real.sqrt (2 + 2 * X i) ≤
          1 + v * A t₂ * Real.sqrt (2 + 2 * X j) := by
        have hsqrt := Real.sqrt_le_sqrt (show 2 + 2 * X i ≤ 2 + 2 * X j by linarith)
        nlinarith
      have hlog : 0 ≤ Real.log (1 + v * A t₂ * Real.sqrt (2 + 2 * X j)) -
          Real.log (1 + v * A t₂ * Real.sqrt (2 + 2 * X i)) :=
        sub_nonneg.mpr (Real.log_le_log (by linarith) hs_le)
      linarith [hg _ _ hs1 hs_le]
    have hcor := ShorResearch.salie_correlation_sum Finset.univ Finset.univ_nonempty
      X (fun t₁ => g (1 + v * A t₂ * Real.sqrt (2 + 2 * X t₁))) 0 hX_zero hmono0
    simp only [zero_mul] at hcor
    exact div_nonneg hcor (by positivity)
  -- 3. Conditional coefficient ≥ 1/16 whenever -1 ≤ f t₂ (i.e. 1/2 ≤ A t₂)
  have hcoeff_good : ∀ t₂ ∈ (Finset.univ : Finset (ZMod q)), -1 ≤ f t₂ → (1 / 16 : ℝ) ≤ coeff t₂ := by
    intro t₂ _ hf
    have hA_pos : 0 < A t₂ := (norm_salieRootTrace_bounds hq_odd _).1
    have hA_ge : (1 / 2 : ℝ) ≤ A t₂ := by
      have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
      rw [← hlog_half] at hf
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hln : Real.log (1 / 2 : ℝ) ≤ Real.log (A t₂) := by
        have hdiv := (div_le_div_iff_of_pos_right hlog2_pos).mp hf
        exact hdiv
      exact (Real.log_le_log_iff (by norm_num) hA_pos).mp hln
    have hX_bounds : ∀ t₁ ∈ ((Finset.univ : Finset (ZMod m)) : Set (ZMod m)),
        -1 ≤ X t₁ ∧ X t₁ ≤ 1 :=
      fun t₁ _ => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hmono := monovaryOn_salie_of_log_slope
      ((Finset.univ : Finset (ZMod m)) : Set (ZMod m)) X hX_bounds hA_ge hv g hg
    have hcond := ShorResearch.salie_conditional_coefficient Finset.univ Finset.univ_nonempty
      X (fun t₁ => g (1 + v * A t₂ * Real.sqrt (2 + 2 * X t₁))) hX_zero hX_var hmono
    simpa only [coeff, Finset.card_univ, ZMod.card] using hcond
  -- 4. Hypotheses for salie_average_coefficient on ZMod q
  have hq_card : (q.primeFactors.card : ℝ) = (N.primeFactors.card : ℝ) - 1 := by
    have hpf_eq : N.primeFactors = insert p q.primeFactors := by
      rw [← hmq, Nat.primeFactors_mul hm_pos.ne' hq_pos.ne']
      have hm_pf : m.primeFactors = {p} := by
        rw [Nat.primeFactors_pow p (by omega), hpp.primeFactors]
      rw [hm_pf]
      ext r
      simp
    have hp_not_q : p ∉ q.primeFactors := by
      intro hmem
      have hpdvdq : p ∣ q := Nat.dvd_of_mem_primeFactors hmem
      have hpdvdm : p ∣ m := dvd_pow_self p (by omega)
      have hpdvd1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hpdvdm hpdvdq
      exact hpp.not_dvd_one hpdvd1
    have hcard : N.primeFactors.card = q.primeFactors.card + 1 := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_q]
    have hcast : (N.primeFactors.card : ℝ) = (q.primeFactors.card : ℝ) + 1 := by
      exact_mod_cast hcard
    linarith
  have hf_mean : 0 ≤ ∑ t₂ : ZMod q, f t₂ := by
    have h1 := sum_zmod_mul_of_coprime huq_cop
      (fun a => Real.logb 2 ‖salieRootTrace q a‖)
      (fun _ _ h => by rw [salieRootTrace_congr_t h])
    change 0 ≤ ∑ t₂ : ZMod q, Real.logb 2 ‖salieRootTrace q (u_q * t₂.val)‖
    rw [h1, ← hrange_eq q (fun a => Real.logb 2 ‖salieRootTrace q a‖)]
    exact sum_logb_norm_salieRootTrace_nonneg hq_odd
  have hf_bound : ∀ t₂ ∈ (Finset.univ : Finset (ZMod q)),
      f t₂ ≤ (N.primeFactors.card : ℝ) - 1 := by
    intro t₂ _
    rw [← hq_card]
    exact logb_norm_salieRootTrace_le hq_odd (u_q * t₂.val)
  have homega_pos : (0 : ℝ) < (N.primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
  have havg := ShorResearch.salie_average_coefficient (Finset.univ : Finset (ZMod q))
    Finset.univ_nonempty f coeff (N.primeFactors.card : ℝ) homega_pos
    hf_mean hf_bound hcoeff_nonneg hcoeff_good
  -- 5. Identify the averaged conditional coefficient with the Fourier coefficient on range N
  have hident :
      (∑ t₂ : ZMod q, coeff t₂) / ((Finset.univ : Finset (ZMod q)).card : ℝ) =
        (∑ t ∈ Finset.range N,
          g (1 + v * ‖salieRootTrace N t‖) *
            Real.cos (2 * Real.pi * ((k * t : ℕ) : ℝ) / (N : ℝ))) / (N : ℝ) := by
    rw [Finset.card_univ, ZMod.card]
    conv_rhs => rw [← hmq, hrange_eq (m * q)]
    let e : ZMod (m * q) ≃+* ZMod m × ZMod q := ZMod.chineseRemainder hcop
    have hsum_eq :
        (∑ t : ZMod (m * q),
          g (1 + v * ‖salieRootTrace (m * q) t.val‖) *
            Real.cos (2 * Real.pi * ((k * t.val : ℕ) : ℝ) / ((m * q : ℕ) : ℝ))) =
        ∑ t₂ : ZMod q, ∑ t₁ : ZMod m,
          g (1 + v * A t₂ * Real.sqrt (2 + 2 * X t₁)) * X t₁ := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type
        (f := fun p : ZMod m × ZMod q => g (1 + v * A p.2 * Real.sqrt (2 + 2 * X p.1)) * X p.1)]
      refine Fintype.sum_equiv e.toEquiv _ _ ?_
      intro t
      have hx_mod : (e t).1.val ≡ t.val [MOD m] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
        change (ZMod.castHom (show m.lcm q ∣ m * q by simp [Nat.lcm_dvd_iff])
          (ZMod m × ZMod q) t).1 = (t.val : ZMod m)
        rw [ZMod.castHom_apply, Prod.fst_zmod_cast, ← ZMod.natCast_val]
      have hy_mod : (e t).2.val ≡ t.val [MOD q] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
        change (ZMod.castHom (show m.lcm q ∣ m * q by simp [Nat.lcm_dvd_iff])
          (ZMod m × ZMod q) t).2 = (t.val : ZMod q)
        rw [ZMod.castHom_apply, Prod.snd_zmod_cast, ← ZMod.natCast_val]
      have hcos_eq :
          Real.cos (2 * Real.pi * ((k * t.val : ℕ) : ℝ) / ((m * q : ℕ) : ℝ)) = X (e t).1 := by
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        have hangle :
            2 * Real.pi * ((k * t.val : ℕ) : ℝ) / ((m * q : ℕ) : ℝ) =
              4 * Real.pi * ((u * t.val : ℕ) : ℝ) / (m : ℝ) := by
          simp only [k]
          push_cast
          field_simp [hq_ne]
          ring
        rw [hangle]
        exact hX_per (u * t.val) (u * (e t).1.val) (hx_mod.symm.mul_left u)
      have hnorm_eq :
          ‖salieRootTrace (m * q) t.val‖ = A (e t).2 * Real.sqrt (2 + 2 * X (e t).1) := by
        rw [salieRootTrace_mul_coprime hm_pos hq_pos hcop hum huq,
          salieRootTrace_congr_t (hx_mod.symm.mul_left u),
          salieRootTrace_congr_t (hy_mod.symm.mul_left u_q),
          norm_mul, mul_comm]
        congr 1
        rw [salieRootTrace_odd_prime_pow hpp hp_odd he_ge1,
          ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_two_cos_eq_sqrt]
        congr 2
        have h2 : 2 * (2 * Real.pi * ((u * (e t).1.val : ℕ) : ℝ) / (m : ℝ)) =
            4 * Real.pi * ((u * (e t).1.val : ℕ) : ℝ) / (m : ℝ) := by ring
        rw [h2]
      rw [hcos_eq, hnorm_eq, ← mul_assoc]
      rfl
    rw [hsum_eq]
    simp only [coeff, ← Finset.sum_div, div_div, Nat.cast_mul]
  simpa only [hident] using havg

/-- Exact Fourier coefficient lower bound for the piecewise-linear amplifier
`L(1 + v ‖R_N(t)‖)` from `salie_factoring.py`. -/
theorem salie_fourier_coeff_lower_bound {N p : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hp : p ∈ N.primeFactors) {v : ℝ} (hv : 1 ≤ v) :
    let m := p ^ N.factorization p
    let u := ((N / m : ZMod m)⁻¹).val
    let k := 2 * u * (N / m)
    1 / (16 * (N.primeFactors.card : ℝ)) ≤
      (∑ t ∈ Finset.range N,
        piecewiseLog (1 + v * ‖salieRootTrace N t‖) *
          Real.cos (2 * Real.pi * ((k * t : ℕ) : ℝ) / (N : ℝ))) / (N : ℝ) :=
  salie_fourier_coeff_lower_bound_of_log_slope hN hodd hp hv piecewiseLog
    (fun _ _ h1 hle => log_sub_le_piecewiseLog_sub h1 hle)

/-- Exact Fourier coefficient lower bound for `log(1 + v ‖R_N(t)‖)`
(verified numerically in `salie_factoring.py` `check()`). -/
theorem salie_fourier_coeff_lower_bound_log {N p : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hp : p ∈ N.primeFactors) {v : ℝ} (hv : 1 ≤ v) :
    let m := p ^ N.factorization p
    let u := ((N / m : ZMod m)⁻¹).val
    let k := 2 * u * (N / m)
    1 / (16 * (N.primeFactors.card : ℝ)) ≤
      (∑ t ∈ Finset.range N,
        Real.log (1 + v * ‖salieRootTrace N t‖) *
          Real.cos (2 * Real.pi * ((k * t : ℕ) : ℝ) / (N : ℝ))) / (N : ℝ) :=
  salie_fourier_coeff_lower_bound_of_log_slope hN hodd hp hv Real.log (fun _ _ _ _ => le_rfl)

#print axioms addPhase_add_mul
#print axioms salieRootTrace_odd_prime_pow
#print axioms salieRootTrace_mul_coprime
#print axioms salieRootTrace_crt_amplification
#print axioms salieRootTrace_eq_prod_cos
#print axioms prod_abs_two_cos_eq_two
#print axioms sum_logb_abs_two_cos_eq_one
#print axioms sum_logb_abs_two_cos_nonneg
#print axioms sum_logb_norm_salieRootTrace_nonneg
#print axioms salie_target_freq_gcd
#print axioms salie_target_freq_nontrivial
#print axioms log_sub_le_piecewiseLog_sub
#print axioms piecewiseLog_sub_le
#print axioms log_salie_slope_ge
#print axioms piecewiseLog_salie_slope_ge
#print axioms monovaryOn_piecewiseLog_salie
#print axioms salie_fourier_coeff_lower_bound
#print axioms salie_fourier_coeff_lower_bound_log

end ShorResearch.SalieProduct
