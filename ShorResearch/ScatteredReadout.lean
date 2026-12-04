import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import ShorResearch.ScatteredFourier

namespace ShorResearch.ScatteredReadout

open Finset

/-!
# Scattered Readout of Shor's Fourier Measurement

Formalization of the analytic core of `scattered_fourier.py` (lines 12–108):

1. Exact Shor output probabilities `shorProb` and discrete characteristic function
   `shor_char_func_eq`, proved via `ShorResearch.work_label_cyclic_count`.
2. Uniform L¹ average bound `dirichlet_avg_abs_le` for the normalized Dirichlet
   kernel on a dyadic grid of size `2 ^ t`.
3. Run-factored Fourier L¹ bound `cylinder_fourier_l1_le` for `k`-bit cylinders on
   `range (2 ^ m)`, via `ShorResearch.cylinder_character_product`, iterated
   conditioning from the largest-denominator run downward, and AM–GM.
4. Cylinder discrepancy `pattern_discrepancy_le` and adaptive `k`-bit decision-tree
   total-variation bounds (`AdaptiveTree`, `adaptive_tree_tv_le`).
-/

/-! ### Section 1: Exact Shor Output Law and Characteristic Function -/

/-- Orthogonality of discrete additive characters on `range Q`: for `Q > 0` and
`k : ℤ`, the sum `∑ y ∈ range Q, exp(2πi k y / Q)` equals `Q` if `Q ∣ k` and `0`
otherwise. -/
private theorem sum_exp_int_div_eq {Q : ℕ} (hQ : 0 < Q) (k : ℤ) :
    (∑ y ∈ range Q,
      Complex.exp (2 * Real.pi * Complex.I * ((k * (y : ℤ) : ℤ) : ℂ) / (Q : ℂ))) =
      if (Q : ℤ) ∣ k then (Q : ℂ) else 0 := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (Q : ℂ))
  have hterm : ∀ y : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((k * (y : ℤ) : ℤ) : ℂ) / (Q : ℂ)) = z ^ y := by
    intro y
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hz1 : z = 1 := by
      dsimp only [z]
      have harg : 2 * Real.pi * Complex.I * (((Q : ℤ) * q : ℤ) : ℂ) / (Q : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hQ0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hz1]
  · have hz_ne : z ≠ 1 := by
      intro hz1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz1
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hdiv : (k : ℂ) / (Q : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (Q : ℂ)) =
            2 * Real.pi * Complex.I * (k : ℂ) / (Q : ℂ) := by ring
        rw [h1, hn]
        ring
      have hmul : (k : ℂ) = (Q : ℂ) * (n : ℂ) := by
        calc
          (k : ℂ) = ((k : ℂ) / (Q : ℂ)) * (Q : ℂ) := (div_mul_cancel₀ _ hQ0).symm
          _ = (n : ℂ) * (Q : ℂ) := by rw [hdiv]
          _ = (Q : ℂ) * (n : ℂ) := mul_comm _ _
      have hint : k = (Q : ℤ) * n := by
        exact_mod_cast hmul
      exact hdvd ⟨n, hint⟩
    have hzQ : z ^ Q = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : (Q : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (Q : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hQ0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hgeom := geom_sum_mul z Q
    rw [hzQ, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

/-- The Shor Fourier readout probability of observing outcome `y` on a grid of size
`Q` for group element `a`, expressed as the real normalized double phase sum over
colliding inputs `a ^ x₁ = a ^ x₂`. -/
noncomputable def shorProb {G : Type*} [Group G] [DecidableEq G] (a : G) (Q y : ℕ) : ℝ :=
  (∑ x₁ ∈ range Q, ∑ x₂ ∈ range Q,
    if a ^ x₁ = a ^ x₂ then
      Complex.exp (2 * Real.pi * Complex.I * (((y : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) : ℤ) : ℂ) / (Q : ℂ))
    else 0).re / (Q : ℝ) ^ 2

/-- The discrete characteristic function `E[exp(2πi d Y / Q)]` of Shor's Fourier
readout distribution `shorProb a Q`. -/
noncomputable def shorCharFunc {G : Type*} [Group G] [DecidableEq G] (a : G) (Q d : ℕ) : ℂ :=
  ∑ y ∈ range Q,
    (shorProb a Q y : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (Q : ℂ))

/-- The unnormalized double phase sum over colliding inputs equals the sum of
squared norms of the Fourier amplitudes grouped by work-register fiber `a ^ x = g`. -/
private theorem shor_double_sum_eq_fiber_normSq {G : Type*} [Group G] [DecidableEq G]
    (a : G) (Q y : ℕ) :
    (∑ x₁ ∈ range Q, ∑ x₂ ∈ range Q,
      if a ^ x₁ = a ^ x₂ then
        Complex.exp (2 * Real.pi * Complex.I * (((y : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) : ℤ) : ℂ) / (Q : ℂ))
      else 0) =
      ((∑ g ∈ (range Q).image (fun x => a ^ x),
        ‖∑ x ∈ (range Q).filter (fun x => a ^ x = g),
          Complex.exp (2 * Real.pi * Complex.I * ((y * x : ℕ) : ℂ) / (Q : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  let efun : ℕ → ℂ := fun x =>
    Complex.exp (2 * Real.pi * Complex.I * ((y * x : ℕ) : ℂ) / (Q : ℂ))
  have hconj : ∀ x : ℕ,
      starRingEnd ℂ (efun x) =
        Complex.exp (-(2 * Real.pi * Complex.I * ((y * x : ℕ) : ℂ) / (Q : ℂ))) := by
    intro x
    dsimp only [efun]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  have hmul : ∀ x₁ x₂ : ℕ,
      efun x₁ * starRingEnd ℂ (efun x₂) =
        Complex.exp (2 * Real.pi * Complex.I * (((y : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) : ℤ) : ℂ) / (Q : ℂ)) := by
    intro x₁ x₂
    rw [hconj, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfiber : ∀ g : G,
      ((‖∑ x ∈ (range Q).filter (fun x => a ^ x = g), efun x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x₁ ∈ (range Q).filter (fun x => a ^ x = g),
          ∑ x₂ ∈ (range Q).filter (fun x => a ^ x = g),
            efun x₁ * starRingEnd ℂ (efun x₂) := by
    intro g
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x₁ _
    rw [Finset.mul_sum]
  change _ = ((∑ g ∈ (range Q).image (fun x => a ^ x),
      ‖∑ x ∈ (range Q).filter (fun x => a ^ x = g), efun x‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_sum]
  simp_rw [hfiber]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => a ^ x)
    (t := (range Q).image (fun x => a ^ x)) (fun x hx => mem_image_of_mem _ hx)]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro x₁ hx₁
  have hax₁ : a ^ x₁ = g := (mem_filter.mp hx₁).2
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x₂ _
  by_cases h : g = a ^ x₂
  · simp [hax₁, h, hmul]
  · have h' : a ^ x₂ ≠ g := Ne.symm h
    simp [hax₁, h, h']

/-- The Shor output probability equals the normalized sum of squared norms of
the fiber Fourier amplitudes. -/
theorem shorProb_eq_sum_fiber_normSq {G : Type*} [Group G] [DecidableEq G]
    (a : G) (Q y : ℕ) :
    shorProb a Q y =
      (∑ g ∈ (range Q).image (fun x => a ^ x),
        ‖∑ x ∈ (range Q).filter (fun x => a ^ x = g),
          Complex.exp (2 * Real.pi * Complex.I * ((y * x : ℕ) : ℂ) / (Q : ℂ))‖ ^ 2) /
        (Q : ℝ) ^ 2 := by
  unfold shorProb
  rw [shor_double_sum_eq_fiber_normSq, Complex.ofReal_re]

/-- Every Shor output probability is nonnegative. -/
theorem shorProb_nonneg {G : Type*} [Group G] [DecidableEq G] (a : G) (Q y : ℕ) :
    0 ≤ shorProb a Q y := by
  rw [shorProb_eq_sum_fiber_normSq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- Exact discrete characteristic function of Shor's Fourier readout on any grid
`Q > 0` and any group element `a`, proved via `ShorResearch.work_label_cyclic_count`. -/
theorem shor_char_func_eq {G : Type*} [Group G] [DecidableEq G]
    (a : G) {Q d : ℕ} (hQ : 0 < Q) (hd : d ≤ Q) :
    shorCharFunc a Q d =
      (((Q - d : ℕ) : ℂ) * (if a ^ d = 1 then 1 else 0) +
       (d : ℂ) * (if a ^ (Q - d) = 1 then 1 else 0)) / (Q : ℂ) := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hprob_coe : ∀ y : ℕ,
      (shorProb a Q y : ℂ) =
        (∑ x₁ ∈ range Q, ∑ x₂ ∈ range Q,
          if a ^ x₁ = a ^ x₂ then
            Complex.exp (2 * Real.pi * Complex.I * (((y : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) : ℤ) : ℂ) / (Q : ℂ))
          else 0) / (Q : ℂ) ^ 2 := by
    intro y
    unfold shorProb
    rw [shor_double_sum_eq_fiber_normSq, Complex.ofReal_re]
    push_cast
    rfl
  unfold shorCharFunc
  simp_rw [hprob_coe, div_mul_eq_mul_div, ← Finset.sum_div]
  have hpush : ∀ y : ℕ,
      (∑ x₁ ∈ range Q, ∑ x₂ ∈ range Q,
        if a ^ x₁ = a ^ x₂ then
          Complex.exp (2 * Real.pi * Complex.I * (((y : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) : ℤ) : ℂ) / (Q : ℂ))
        else 0) * Complex.exp (2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (Q : ℂ)) =
      ∑ x₁ ∈ range Q,
        (∑ x₂ ∈ range Q,
          if a ^ x₁ = a ^ x₂ then
            Complex.exp (2 * Real.pi * Complex.I * (((y : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) : ℤ) : ℂ) / (Q : ℂ))
          else 0) * Complex.exp (2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (Q : ℂ)) := by
    intro y
    rw [Finset.sum_mul]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  have hswap :
      (∑ x₁ ∈ range Q, ∑ y ∈ range Q,
        (∑ x₂ ∈ range Q,
          if a ^ x₁ = a ^ x₂ then
            Complex.exp (2 * Real.pi * Complex.I * (((y : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) : ℤ) : ℂ) / (Q : ℂ))
          else 0) * Complex.exp (2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (Q : ℂ))) =
        ∑ x₁ ∈ range Q, ∑ x₂ ∈ range Q,
          if a ^ x₁ = a ^ x₂ then
            if (Q : ℤ) ∣ ((x₁ : ℤ) - (x₂ : ℤ) + (d : ℤ)) then (Q : ℂ) else 0
          else 0 := by
    apply Finset.sum_congr rfl
    intro x₁ _
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x₂ _
    by_cases hax : a ^ x₁ = a ^ x₂
    · simp only [hax, ↓reduceIte]
      have harg : ∀ y : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * (((y : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) : ℤ) : ℂ) / (Q : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (Q : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((((x₁ : ℤ) - (x₂ : ℤ) + (d : ℤ)) * (y : ℤ) : ℤ) : ℂ) / (Q : ℂ)) := by
        intro y
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp_rw [harg]
      exact sum_exp_int_div_eq hQ ((x₁ : ℤ) - (x₂ : ℤ) + (d : ℤ))
    · simp [hax]
  rw [hswap]
  have hinner : ∀ x₁ ∈ range Q,
      (∑ x₂ ∈ range Q,
        if a ^ x₁ = a ^ x₂ then
          if (Q : ℤ) ∣ ((x₁ : ℤ) - (x₂ : ℤ) + (d : ℤ)) then (Q : ℂ) else 0
        else 0) =
        (Q : ℂ) * (if a ^ ((x₁ + d) % Q) = a ^ x₁ then 1 else 0) := by
    intro x₁ _
    have hmem : (x₁ + d) % Q ∈ range Q := mem_range.mpr (Nat.mod_lt _ hQ)
    rw [Finset.sum_eq_single ((x₁ + d) % Q)]
    · have hdvd : (Q : ℤ) ∣ ((x₁ : ℤ) - (((x₁ + d) % Q : ℕ) : ℤ) + (d : ℤ)) := by
        refine ⟨((x₁ + d) / Q : ℕ), ?_⟩
        have hdm := Nat.div_add_mod (x₁ + d) Q
        omega
      simp only [hdvd, ↓reduceIte]
      by_cases hax : a ^ x₁ = a ^ ((x₁ + d) % Q)
      · simp [hax]
      · have hax' : a ^ ((x₁ + d) % Q) ≠ a ^ x₁ := Ne.symm hax
        simp [hax, hax']
    · intro x₂ hx₂ hne
      have hndvd : ¬ ((Q : ℤ) ∣ ((x₁ : ℤ) - (x₂ : ℤ) + (d : ℤ))) := by
        intro ⟨q, hq⟩
        apply hne
        have hx₂lt : x₂ < Q := mem_range.mp hx₂
        have hmod : ((x₁ + d : ℕ) : ℤ) % (Q : ℤ) = (x₂ : ℤ) % (Q : ℤ) := by
          have heq : ((x₁ + d : ℕ) : ℤ) = (x₂ : ℤ) + (Q : ℤ) * q := by omega
          rw [heq, Int.add_mul_emod_self_left]
        have hnat : (x₁ + d) % Q = x₂ % Q := by exact_mod_cast hmod
        rw [Nat.mod_eq_of_lt hx₂lt] at hnat
        exact hnat.symm
      simp [hndvd]
    · intro habs
      exact absurd hmem habs
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hcount :
      (∑ x ∈ range Q, if a ^ ((x + d) % Q) = a ^ x then (1 : ℂ) else 0) =
        (((Q - d : ℕ) : ℂ) * (if a ^ d = 1 then 1 else 0) +
         (d : ℂ) * (if a ^ (Q - d) = 1 then 1 else 0)) := by
    have hnat := ShorResearch.work_label_cyclic_count a hd
    have hcast := congrArg (Nat.cast (R := ℂ)) hnat
    simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, apply_ite Nat.cast,
      Nat.cast_one, Nat.cast_zero] using hcast
  rw [hcount]
  field_simp [hQ0]

/-- Shor's Fourier readout probabilities sum to `1` on every positive grid `Q`. -/
theorem shorProb_sum_eq_one {G : Type*} [Group G] [DecidableEq G]
    (a : G) {Q : ℕ} (hQ : 0 < Q) :
    (∑ y ∈ range Q, shorProb a Q y) = 1 := by
  have h0 := shor_char_func_eq a hQ (Nat.zero_le Q)
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have h1 : (∑ y ∈ range Q, (shorProb a Q y : ℂ)) = 1 := by
    simpa [shorCharFunc, hQ0] using h0
  exact_mod_cast h1

/-- The Shor characteristic function has modulus at most `1` for every `d ≤ Q`. -/
theorem norm_shorCharFunc_le_one {G : Type*} [Group G] [DecidableEq G]
    (a : G) {Q d : ℕ} (hQ : 0 < Q) (hd : d ≤ Q) :
    ‖shorCharFunc a Q d‖ ≤ 1 := by
  rw [shor_char_func_eq a hQ hd, norm_div, Complex.norm_natCast]
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  rw [div_le_one hQpos]
  calc
    ‖(((Q - d : ℕ) : ℂ) * (if a ^ d = 1 then 1 else 0) +
      (d : ℂ) * (if a ^ (Q - d) = 1 then 1 else 0))‖
      ≤ ‖((Q - d : ℕ) : ℂ) * (if a ^ d = 1 then 1 else 0)‖ +
        ‖(d : ℂ) * (if a ^ (Q - d) = 1 then 1 else 0)‖ := norm_add_le _ _
    _ ≤ ((Q - d : ℕ) : ℝ) + (d : ℝ) := by
        apply add_le_add
        · split_ifs <;> simp
        · split_ifs <;> simp
    _ = (Q : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd

/-! ### Section 2: Dirichlet Kernel Average L¹ Bound -/

/-- Unnormalized Dirichlet exponential sum `∑_{j=0}^{H-1} exp(2πi j x)`. -/
noncomputable def dirichletSum (H : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range H, Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * x)

/-- Normalized Dirichlet exponential sum `(1 / H) ∑_{j=0}^{H-1} exp(2πi j x)`. -/
noncomputable def dirichletNorm (H : ℕ) (x : ℝ) : ℂ :=
  (∑ j ∈ range H, Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * x)) / (H : ℂ)

private theorem dirichletSum_add_int (H : ℕ) (x : ℝ) (k : ℤ) :
    dirichletSum H (x + (k : ℝ)) = dirichletSum H x := by
  unfold dirichletSum
  apply Finset.sum_congr rfl
  intro j _
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((j : ℝ) : ℂ) * ((x + (k : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (j : ℝ) * x + (((j : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem dirichletNorm_add_int (H : ℕ) (x : ℝ) (k : ℤ) :
    dirichletNorm H (x + (k : ℝ)) = dirichletNorm H x := by
  unfold dirichletNorm
  change dirichletSum H (x + (k : ℝ)) / (H : ℂ) = dirichletSum H x / (H : ℂ)
  rw [dirichletSum_add_int]

private theorem norm_exp_two_pi_I_mul (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Trivial upper bound `‖dirichletNorm H x‖ ≤ 1` for every positive `H`. -/
theorem norm_dirichletNorm_le_one {H : ℕ} (hH : 0 < H) (x : ℝ) :
    ‖dirichletNorm H x‖ ≤ 1 := by
  unfold dirichletNorm
  rw [norm_div, Complex.norm_natCast]
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  rw [div_le_one hHpos]
  calc
    ‖∑ j ∈ range H, Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * x)‖
      ≤ ∑ j ∈ range H, ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * x)‖ := norm_sum_le _ _
    _ = ∑ _j ∈ range H, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        have h : 2 * (Real.pi : ℂ) * Complex.I * (j : ℝ) * x =
            2 * Real.pi * Complex.I * (((j : ℝ) * x : ℝ) : ℂ) := by
          push_cast
          ring
        rw [h, norm_exp_two_pi_I_mul]
    _ = (H : ℝ) := by simp

private theorem norm_dirichletSum_le_inv_sin {H : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ‖dirichletSum H x‖ ≤ 1 / Real.sin (Real.pi * x) := by
  set z : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * x) = z ^ j := by
    intro j
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0)
      (by nlinarith [Real.pi_pos])
  have hznorm : ‖z - 1‖ = 2 * Real.sin (Real.pi * x) := by
    dsimp only [z]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    have hdiv : 2 * Real.pi * x / 2 = Real.pi * x := by ring
    rw [hdiv, Real.norm_eq_abs, abs_of_pos (mul_pos two_pos hsin_pos)]
  have hgeom : dirichletSum H x * (z - 1) = z ^ H - 1 := by
    unfold dirichletSum
    simp_rw [hterm]
    exact geom_sum_mul z H
  have hpow : ‖z ^ H‖ = 1 := by
    rw [norm_pow]
    dsimp only [z]
    rw [Complex.norm_exp_I_mul_ofReal, one_pow]
  have hmul_le : ‖dirichletSum H x‖ * (2 * Real.sin (Real.pi * x)) ≤ 2 := by
    calc
      ‖dirichletSum H x‖ * (2 * Real.sin (Real.pi * x))
        = ‖dirichletSum H x‖ * ‖z - 1‖ := by rw [hznorm]
      _ = ‖dirichletSum H x * (z - 1)‖ := (norm_mul _ _).symm
      _ = ‖z ^ H - 1‖ := by rw [hgeom]
      _ ≤ ‖z ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hpow, norm_one]; norm_num
  rw [le_div_iff₀ hsin_pos]
  linarith

private theorem norm_dirichletNorm_le_left {H : ℕ} (hH : 0 < H) {x : ℝ}
    (hx0 : 0 < x) (hx_half : x ≤ 1 / 2) :
    ‖dirichletNorm H x‖ ≤ 1 / (2 * (H : ℝ) * x) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hsin : 2 * x ≤ Real.sin (Real.pi * x) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx0.le)
      (by nlinarith [Real.pi_pos])
    have hpi : 2 / Real.pi * (Real.pi * x) = 2 * x := by
      field_simp [Real.pi_ne_zero]
    rwa [hpi] at h
  have hds := norm_dirichletSum_le_inv_sin (H := H) hx0 (by linarith)
  have hinv : 1 / Real.sin (Real.pi * x) ≤ 1 / (2 * x) :=
    one_div_le_one_div_of_le (by positivity) hsin
  unfold dirichletNorm
  change ‖dirichletSum H x / (H : ℂ)‖ ≤ 1 / (2 * (H : ℝ) * x)
  rw [norm_div, Complex.norm_natCast]
  calc
    ‖dirichletSum H x‖ / (H : ℝ)
      ≤ (1 / (2 * x)) / (H : ℝ) := div_le_div_of_nonneg_right (hds.trans hinv) hHpos.le
    _ = 1 / (2 * (H : ℝ) * x) := by ring

private theorem norm_dirichletNorm_le_right {H : ℕ} (hH : 0 < H) {x : ℝ}
    (hx_half : 1 / 2 ≤ x) (hx1 : x < 1) :
    ‖dirichletNorm H x‖ ≤ 1 / (2 * (H : ℝ) * (1 - x)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hsin : 2 * (1 - x) ≤ Real.sin (Real.pi * x) := by
    have hsym : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    rw [hsym]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le h1x)
      (by nlinarith [Real.pi_pos, hx_half])
    have hpi : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by
      field_simp [Real.pi_ne_zero]
    rwa [hpi] at h
  have hds := norm_dirichletSum_le_inv_sin (H := H) (by linarith) hx1
  have hinv : 1 / Real.sin (Real.pi * x) ≤ 1 / (2 * (1 - x)) :=
    one_div_le_one_div_of_le (by linarith) hsin
  unfold dirichletNorm
  change ‖dirichletSum H x / (H : ℂ)‖ ≤ 1 / (2 * (H : ℝ) * (1 - x))
  rw [norm_div, Complex.norm_natCast]
  calc
    ‖dirichletSum H x‖ / (H : ℝ)
      ≤ (1 / (2 * (1 - x))) / (H : ℝ) := div_le_div_of_nonneg_right (hds.trans hinv) hHpos.le
    _ = 1 / (2 * (H : ℝ) * (1 - x)) := by
        rw [div_div]
        ring_nf

/-- Elementary harmonic sum bound `∑_{s=1}^n 1/s ≤ 1 + log n` for `n ≥ 1`,
proved by telescoping `1 / (k + 1) ≤ log (k + 1) - log k`. -/
private theorem harmonic_sum_le_one_add_log : ∀ n : ℕ, 1 ≤ n →
    (∑ s ∈ Ico 1 (n + 1), (1 : ℝ) / (s : ℝ)) ≤ 1 + Real.log (n : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := harmonic_sum_le_one_add_log (n + 1) (by omega)
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2)]
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤
        Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hn1 hn2)
      rw [Real.log_div hn1.ne' hn2.ne'] at hlog
      have hdiff : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      linarith
    linarith

/-- Shifting the phase offset `θ` by its floor leaves the average over `h ∈ range H`
unchanged. -/
private theorem sum_norm_dirichletNorm_shift {H : ℕ} (hH : 0 < H) (θ : ℝ) :
    (∑ h ∈ range H, ‖dirichletNorm H (((h : ℝ) + θ) / (H : ℝ))‖) =
      ∑ h ∈ range H, ‖dirichletNorm H (((h : ℝ) + Int.fract θ) / (H : ℝ))‖ := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  let n : ℤ := ⌊θ⌋
  let shift : ℕ := (n % (H : ℤ)).toNat
  have hHz : (0 : ℤ) < (H : ℤ) := Int.natCast_pos.mpr hH
  have hmod_nonneg : 0 ≤ n % (H : ℤ) := Int.emod_nonneg n hHz.ne'
  have hmod_lt : n % (H : ℤ) < (H : ℤ) := Int.emod_lt_of_pos n hHz
  have hshift_cast : (shift : ℤ) = n % (H : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hshift_lt : shift < H := by omega
  refine Finset.sum_bij (fun h _ => (h + shift) % H) ?_ ?_ ?_ ?_
  · intro h _
    exact mem_range.mpr (Nat.mod_lt _ hH)
  · intro h₁ hh₁ h₂ hh₂ heq
    have h1lt : h₁ < H := mem_range.mp hh₁
    have h2lt : h₂ < H := mem_range.mp hh₂
    have h1 : (h₁ + shift) % H = if h₁ + shift < H then h₁ + shift else h₁ + shift - H := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : (h₂ + shift) % H = if h₂ + shift < H then h₂ + shift else h₂ + shift - H := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at heq
    split_ifs at heq <;> omega
  · intro b hb
    have hblt : b < H := mem_range.mp hb
    refine ⟨(b + (H - shift)) % H, mem_range.mpr (Nat.mod_lt _ hH), ?_⟩
    rw [Nat.mod_add_mod]
    have hadd : b + (H - shift) + shift = b + H := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hblt]
  · intro h _
    let k : ℤ := n / (H : ℤ) + ((h + shift) / H : ℕ)
    have hdiff :
        (((h : ℝ) + θ) / (H : ℝ)) =
          (((((h + shift) % H : ℕ) : ℝ) + Int.fract θ) / (H : ℝ)) + (k : ℝ) := by
      have hθ : θ = (n : ℝ) + Int.fract θ := (Int.floor_add_fract θ).symm
      have hn : n = (H : ℤ) * (n / (H : ℤ)) + (shift : ℤ) := by
        rw [hshift_cast, Int.mul_ediv_add_emod]
      have hhs : ((h + shift : ℕ) : ℤ) =
          (H : ℤ) * ((h + shift) / H : ℕ) + (((h + shift) % H : ℕ) : ℤ) := by
        have hdm := Nat.div_add_mod (h + shift) H
        omega
      have hnum : (h : ℝ) + θ = (((h + shift) % H : ℕ) : ℝ) + Int.fract θ + (k : ℝ) * (H : ℝ) := by
        have hint : ((h : ℤ) + n) = (((h + shift) % H : ℕ) : ℤ) + k * (H : ℤ) := by
          dsimp only [k]
          have hhs' : (h : ℤ) + (shift : ℤ) =
              (H : ℤ) * ((h + shift) / H : ℕ) + (((h + shift) % H : ℕ) : ℤ) := by
            simpa [Nat.cast_add] using hhs
          linarith
        calc
          (h : ℝ) + θ = (((h : ℤ) + n : ℤ) : ℝ) + Int.fract θ := by
            rw [Int.cast_add, Int.cast_natCast]
            linarith [hθ]
          _ = ((((((h + shift) % H : ℕ) : ℤ) + k * (H : ℤ)) : ℤ) : ℝ) + Int.fract θ := by
            rw [hint]
          _ = (((h + shift) % H : ℕ) : ℝ) + Int.fract θ + (k : ℝ) * (H : ℝ) := by
            rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
            ring
      rw [hnum, add_div, mul_div_cancel_right₀ _ hHpos.ne']
    rw [hdiff, dirichletNorm_add_int]

/-- Uniform average L¹ bound for the normalized Dirichlet kernel over a dyadic
grid of size `2 ^ t` (`scattered_fourier.py` lines 97–100):
`∑_{h < 2^t} ‖dirichletNorm (2^t) ((h + θ) / 2^t)‖ ≤ 3 + t * log 2`. -/
theorem dirichlet_avg_abs_le (t : ℕ) (θ : ℝ) :
    (∑ h ∈ range (2 ^ t), ‖dirichletNorm (2 ^ t) (((h : ℝ) + θ) / (2 ^ t : ℝ))‖) ≤
      3 + (t : ℝ) * Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  match t with
  | 0 =>
    simp only [pow_zero, range_one, sum_singleton, Nat.cast_zero, zero_mul, add_zero]
    have h1 := norm_dirichletNorm_le_one (H := 1) (by omega) (((0 : ℕ) : ℝ) + θ)
    simpa using h1.trans (by norm_num)
  | 1 =>
    have hle :
        (∑ h ∈ range 2, ‖dirichletNorm 2 (((h : ℝ) + θ) / (2 : ℝ))‖) ≤ ∑ _h ∈ range 2, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro h _
      exact norm_dirichletNorm_le_one (H := 2) (by omega) _
    have hsum : (∑ _h ∈ range 2, (1 : ℝ)) = 2 := by simp
    have : (∑ h ∈ range (2 ^ 1), ‖dirichletNorm (2 ^ 1) (((h : ℝ) + θ) / ((2 ^ 1 : ℕ) : ℝ))‖) ≤ 2 := by
      simpa [hsum] using hle
    have hcast : ((2 ^ 1 : ℕ) : ℝ) = (2 ^ 1 : ℝ) := by norm_num
    rw [← hcast]
    linarith
  | t' + 2 =>
    let M : ℕ := 2 ^ (t' + 1)
    have hM2 : 2 ≤ M := by
      dsimp only [M]
      have hpow : 2 ^ 1 ≤ 2 ^ (t' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using hpow
    have hH : 2 ^ (t' + 2) = 2 * M := by
      dsimp only [M]
      ring
    have hHpos : 0 < 2 ^ (t' + 2) := by positivity
    rw [show ((2 ^ (t' + 2) : ℝ)) = ((2 ^ (t' + 2) : ℕ) : ℝ) by norm_cast]
    rw [sum_norm_dirichletNorm_shift hHpos θ]
    set α : ℝ := Int.fract θ
    have hα0 : 0 ≤ α := Int.fract_nonneg θ
    have hα1 : α < 1 := Int.fract_lt_one θ
    let f : ℕ → ℝ := fun h => ‖dirichletNorm (2 * M) (((h : ℝ) + α) / ((2 * M : ℕ) : ℝ))‖
    have hgoal_eq :
        (∑ h ∈ range (2 ^ (t' + 2)),
          ‖dirichletNorm (2 ^ (t' + 2)) (((h : ℝ) + α) / ((2 ^ (t' + 2) : ℕ) : ℝ))‖) =
          ∑ h ∈ range (2 * M), f h := by
      rw [hH]
    rw [hgoal_eq]
    have hsplit :
        (∑ h ∈ range (2 * M), f h) =
          f 0 + (∑ h ∈ Ico 1 M, f h) + (∑ h ∈ Ico M (2 * M - 1), f h) + f (2 * M - 1) := by
      have htop : 2 * M = (2 * M - 1) + 1 := by omega
      conv_lhs => rw [htop, Finset.sum_range_succ, ← Nat.Ico_zero_eq_range]
      have h0 : ∑ h ∈ Ico 0 (2 * M - 1), f h = f 0 + ∑ h ∈ Ico 1 (2 * M - 1), f h := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * M - 1)]
      have hmid : ∑ h ∈ Ico 1 (2 * M - 1), f h =
          (∑ h ∈ Ico 1 M, f h) + (∑ h ∈ Ico M (2 * M - 1), f h) :=
        (Finset.sum_Ico_consecutive f (by omega : 1 ≤ M) (by omega : M ≤ 2 * M - 1)).symm
      rw [h0, hmid]
      ring
    rw [hsplit]
    have hf0 : f 0 ≤ 1 := norm_dirichletNorm_le_one (by omega) _
    have hftop : f (2 * M - 1) ≤ 1 := norm_dirichletNorm_le_one (by omega) _
    have hleft : (∑ h ∈ Ico 1 M, f h) ≤ ∑ s ∈ Ico 1 M, (1 : ℝ) / (2 * (s : ℝ)) := by
      apply Finset.sum_le_sum
      intro h hh
      have hh1 : 1 ≤ h := (mem_Ico.mp hh).1
      have hhM : h < M := (mem_Ico.mp hh).2
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      have hx0 : 0 < ((h : ℝ) + α) / ((2 * M : ℕ) : ℝ) := by
        apply div_pos <;> positivity
      have hx_half : ((h : ℝ) + α) / ((2 * M : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        have hle : (h : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hhM
        push_cast
        linarith
      have hb := norm_dirichletNorm_le_left (H := 2 * M) (by omega) hx0 hx_half
      have hsimp : 2 * ((2 * M : ℕ) : ℝ) * (((h : ℝ) + α) / ((2 * M : ℕ) : ℝ)) =
          2 * ((h : ℝ) + α) := by
        have h2M : ((2 * M : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h2M]
      rw [hsimp] at hb
      refine hb.trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have hright : (∑ h ∈ Ico M (2 * M - 1), f h) ≤ ∑ r ∈ Ico 1 M, (1 : ℝ) / (2 * (r : ℝ)) := by
      have hreindex :
          (∑ h ∈ Ico M (2 * M - 1), f h) = ∑ r ∈ Ico 1 M, f (2 * M - 1 - r) := by
        refine Finset.sum_bij (fun h _ => 2 * M - 1 - h) ?_ ?_ ?_ ?_
        · intro h hh
          have h1 := (mem_Ico.mp hh).1
          have h2 := (mem_Ico.mp hh).2
          exact mem_Ico.mpr ⟨by omega, by omega⟩
        · intro h₁ hh₁ h₂ hh₂ heq
          have h1 := (mem_Ico.mp hh₁).2
          have h2 := (mem_Ico.mp hh₂).2
          omega
        · intro r hr
          have hr1 := (mem_Ico.mp hr).1
          have hr2 := (mem_Ico.mp hr).2
          refine ⟨2 * M - 1 - r, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro h hh
          have h2 := (mem_Ico.mp hh).2
          congr 1
          omega
      rw [hreindex]
      apply Finset.sum_le_sum
      intro r hr
      have hr1 : 1 ≤ r := (mem_Ico.mp hr).1
      have hrM : r < M := (mem_Ico.mp hr).2
      let h : ℕ := 2 * M - 1 - r
      have hhM : M ≤ h := by omega
      have hh2 : h < 2 * M - 1 := by omega
      have h2Mpos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by positivity
      have hx_half : 1 / 2 ≤ ((h : ℝ) + α) / ((2 * M : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ two_pos h2Mpos]
        have : (M : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhM
        push_cast
        linarith
      have hx1 : ((h : ℝ) + α) / ((2 * M : ℕ) : ℝ) < 1 := by
        rw [div_lt_one h2Mpos]
        have : (h : ℝ) + 1 ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show h + 1 ≤ 2 * M by omega)
        linarith
      have hb := norm_dirichletNorm_le_right (H := 2 * M) (by omega) hx_half hx1
      have h1sub :
          2 * ((2 * M : ℕ) : ℝ) * (1 - ((h : ℝ) + α) / ((2 * M : ℕ) : ℝ)) =
            2 * ((r : ℝ) + (1 - α)) := by
        have h2Mne : ((2 * M : ℕ) : ℝ) ≠ 0 := h2Mpos.ne'
        have hhr : ((2 * M : ℕ) : ℝ) - (h : ℝ) = (r : ℝ) + 1 := by
          have : 2 * M = h + r + 1 := by omega
          have : ((2 * M : ℕ) : ℝ) = (h : ℝ) + (r : ℝ) + 1 := by exact_mod_cast this
          linarith
        field_simp [h2Mne]
        linarith
      change f h ≤ 1 / (2 * (r : ℝ))
      dsimp only [f]
      rw [h1sub] at hb
      refine hb.trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have hpair :
        (∑ s ∈ Ico 1 M, (1 : ℝ) / (2 * (s : ℝ))) + (∑ r ∈ Ico 1 M, (1 : ℝ) / (2 * (r : ℝ))) =
          ∑ s ∈ Ico 1 ((M - 1) + 1), (1 : ℝ) / (s : ℝ) := by
      have hM1 : (M - 1) + 1 = M := by omega
      rw [hM1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      ring
    have hharm := harmonic_sum_le_one_add_log (M - 1) (by omega)
    have hlogM : Real.log ((M - 1 : ℕ) : ℝ) ≤ ((t' + 2 : ℕ) : ℝ) * Real.log 2 := by
      have hle : ((M - 1 : ℕ) : ℝ) ≤ (2 ^ (t' + 2) : ℝ) := by
        have : M - 1 ≤ 2 ^ (t' + 2) := by omega
        exact_mod_cast this
      calc
        Real.log ((M - 1 : ℕ) : ℝ) ≤ Real.log (2 ^ (t' + 2) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < M - 1 by omega)) hle
        _ = ((t' + 2 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    linarith

/-- Unnormalized form of `dirichlet_avg_abs_le` for `dirichletSum`. -/
private theorem dirichletSum_avg_abs_le (t : ℕ) (θ : ℝ) :
    (∑ h ∈ range (2 ^ t), ‖dirichletSum (2 ^ t) (((h : ℝ) + θ) / (2 ^ t : ℝ))‖) ≤
      (2 ^ t : ℝ) * (3 + (t : ℝ) * Real.log 2) := by
  have h := dirichlet_avg_abs_le t θ
  have h2pos : (0 : ℝ) < (2 ^ t : ℝ) := by positivity
  have hterm : ∀ h : ℕ,
      ‖dirichletNorm (2 ^ t) (((h : ℝ) + θ) / (2 ^ t : ℝ))‖ =
        ‖dirichletSum (2 ^ t) (((h : ℝ) + θ) / (2 ^ t : ℝ))‖ / (2 ^ t : ℝ) := by
    intro h
    unfold dirichletNorm dirichletSum
    rw [norm_div, Complex.norm_natCast]
    norm_cast
  simp_rw [hterm, ← Finset.sum_div] at h
  exact (div_le_iff₀ h2pos).mp h |>.trans_eq (mul_comm _ _)

/-! ### Section 3: Run-Factored Cylinder Fourier L¹ Bound -/

/-- Indicator function of a binary cylinder on `range (2 ^ m)` that fixes each
bit position `j ∈ fixed` to `val j`. -/
def cylinderIndicator (m : ℕ) (fixed : Finset ℕ) (val : ℕ → Bool) (y : ℕ) : ℝ :=
  if y < 2 ^ m ∧ ∀ j ∈ fixed, y.testBit j = val j then 1 else 0

/-- Normalized discrete Fourier coefficient `ghat(d)` of a binary cylinder on
`range (2 ^ m)`. -/
noncomputable def cylinderFourierCoeff (m : ℕ) (fixed : Finset ℕ) (val : ℕ → Bool) (d : ℕ) : ℂ :=
  (∑ y ∈ range (2 ^ m),
    (cylinderIndicator m fixed val y : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (2 ^ m : ℂ)))) /
    ((2 ^ m : ℕ) : ℂ)

private theorem sum_two_pow_lt_of_subset_range {S : Finset ℕ} {m : ℕ} (hS : S ⊆ range m) :
    (∑ i ∈ S, 2 ^ i) < 2 ^ m := by
  have hgeom : ∀ n : ℕ, (∑ i ∈ range n, 2 ^ i) + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ']
      omega
  have hle : (∑ i ∈ S, 2 ^ i) ≤ ∑ i ∈ range m, 2 ^ i :=
    Finset.sum_le_sum_of_subset hS
  have hm := hgeom m
  omega

private theorem testBit_two_pow_add_of_lt {a r : ℕ} (hr : r < 2 ^ a) (j : ℕ) :
    (2 ^ a + r).testBit j = if j = a then true else r.testBit j := by
  rw [Nat.testBit, Nat.testBit]
  simp only [Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  split_ifs with hja
  · subst j
    have hdiv : (2 ^ a + r) / 2 ^ a = 1 := by
      rw [Nat.add_div_left r (by positivity : 0 < 2 ^ a)]
      have : r / 2 ^ a = 0 := Nat.div_eq_of_lt hr
      omega
    rw [hdiv]
    decide
  · rcases lt_or_gt_of_ne hja with hlt | hgt
    · have hpow : 2 ^ a = 2 ^ j * (2 * 2 ^ (a - j - 1)) := by
        have hexp : a = j + (1 + (a - j - 1)) := by omega
        conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
      have hdiv : (2 ^ a + r) / 2 ^ j = 2 * 2 ^ (a - j - 1) + r / 2 ^ j := by
        rw [hpow, Nat.mul_add_div (by positivity : 0 < 2 ^ j)]
      rw [hdiv, Nat.mul_add_mod]
    · have hlt1 : 2 ^ a + r < 2 ^ j := by
        have hpow : 2 ^ (a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by ring
        omega
      have hlt2 : r < 2 ^ j := lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

private theorem testBit_sum_two_pow (S : Finset ℕ) (j : ℕ) :
    (∑ i ∈ S, 2 ^ i).testBit j = decide (j ∈ S) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h c ih =>
    by_cases hne : S.Nonempty
    · let a := S.max' hne
      have ha : a ∈ S := S.max'_mem hne
      let S' := S.erase a
      have hS'sub : S' ⊆ range a := by
        intro i hi
        have hiS : i ∈ S := (mem_erase.mp hi).2
        have hine : i ≠ a := (mem_erase.mp hi).1
        have hile : i ≤ a := S.le_max' i hiS
        exact mem_range.mpr (lt_of_le_of_ne hile hine)
      have hsum : (∑ i ∈ S, 2 ^ i) = 2 ^ a + ∑ i ∈ S', 2 ^ i := by
        rw [← Finset.add_sum_erase S (fun i => 2 ^ i) ha]
      have hrlt : (∑ i ∈ S', 2 ^ i) < 2 ^ a := sum_two_pow_lt_of_subset_range hS'sub
      have hcard : S'.card < c := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem ha
      rw [hsum, testBit_two_pow_add_of_lt hrlt j, ih S'.card hcard S' rfl]
      by_cases hja : j = a
      · subst hja
        simp [ha]
      · simp [S', hja]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private theorem eq_sum_two_pow_filter_testBit : ∀ (m y : ℕ), y < 2 ^ m →
    y = ∑ j ∈ (range m).filter (fun j => y.testBit j = true), 2 ^ j
  | 0, y, hy => by
    have hy0 : y = 0 := by simpa using hy
    simp [hy0]
  | m + 1, y, hy => by
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hlt : y < 2 ^ m
    · have hbit : y.testBit m = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
        rfl
      simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      exact eq_sum_two_pow_filter_testBit m y hlt
    · have hle : 2 ^ m ≤ y := Nat.le_of_not_lt hlt
      let r : ℕ := y - 2 ^ m
      have hrlt : r < 2 ^ m := by
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
      have hyr : y = 2 ^ m + r := by omega
      have hbitm : y.testBit m = true := by
        rw [hyr, testBit_two_pow_add_of_lt hrlt m]
        simp
      have hfilt : (range m).filter (fun j => y.testBit j = true) =
          (range m).filter (fun j => r.testBit j = true) := by
        ext j
        simp only [mem_filter, mem_range]
        constructor <;> intro ⟨hjm, hb⟩ <;> refine ⟨hjm, ?_⟩
        · rw [hyr, testBit_two_pow_add_of_lt hrlt j] at hb
          simpa [hjm.ne] using hb
        · rw [hyr, testBit_two_pow_add_of_lt hrlt j]
          simpa [hjm.ne] using hb
      simp only [hbitm, ↓reduceIte, hfilt]
      have hm_not : m ∉ (range m).filter (fun j => r.testBit j = true) := by simp
      rw [Finset.sum_insert hm_not, ← eq_sum_two_pow_filter_testBit m r hrlt]
      exact hyr

/-- Expressing the normalized Fourier coefficient `cylinderFourierCoeff` of a
binary cylinder via `ShorResearch.cylinder_character_product`. -/
theorem cylinderFourierCoeff_eq_prod {m : ℕ} (fixed : Finset ℕ) (hfixed : fixed ⊆ range m)
    (val : ℕ → Bool) (d : ℕ) :
    cylinderFourierCoeff m fixed val d =
      let z : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (d : ℂ) / ((2 ^ m : ℕ) : ℂ)))
      let offset : ℕ := ∑ j ∈ fixed, if val j then 2 ^ j else 0
      (z ^ offset * ∏ j ∈ range m \ fixed, (1 + z ^ (2 ^ j))) / ((2 ^ m : ℕ) : ℂ) := by
  dsimp only
  set z : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (d : ℂ) / ((2 ^ m : ℕ) : ℂ)))
  set offset : ℕ := ∑ j ∈ fixed, if val j then 2 ^ j else 0
  set free : Finset ℕ := range m \ fixed
  have hoffset_eq : offset = ∑ j ∈ fixed.filter (fun j => val j = true), 2 ^ j := by
    dsimp only [offset]
    rw [Finset.sum_filter]
  have hpow : ∀ y : ℕ,
      Complex.exp (-(2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (2 ^ m : ℂ))) = z ^ y := by
    intro y
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold cylinderFourierCoeff
  congr 1
  rw [← ShorResearch.cylinder_character_product z offset free]
  have hlhs :
      (∑ y ∈ range (2 ^ m),
        (cylinderIndicator m fixed val y : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (2 ^ m : ℂ)))) =
        ∑ y ∈ (range (2 ^ m)).filter (fun y => ∀ j ∈ fixed, y.testBit j = val j), z ^ y := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y hy
    have hylt : y < 2 ^ m := mem_range.mp hy
    unfold cylinderIndicator
    by_cases hcond : ∀ j ∈ fixed, y.testBit j = val j
    · simp only [eq_true hcond, hylt, and_self, ↓reduceIte, Complex.ofReal_one, one_mul]
      exact hpow y
    · simp only [eq_false hcond, and_false, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  rw [hlhs]
  symm
  refine Finset.sum_bij (fun mask _ => offset + ∑ j ∈ mask, 2 ^ j) ?_ ?_ ?_ ?_
  · intro mask hmask
    have hmsub : mask ⊆ free := mem_powerset.mp hmask
    have hdisj : Disjoint (fixed.filter (fun j => val j = true)) mask := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (mem_sdiff.mp (hmsub hj2)).2 (mem_filter.mp hj1).1
    have hunion : offset + ∑ j ∈ mask, 2 ^ j =
        ∑ j ∈ fixed.filter (fun j => val j = true) ∪ mask, 2 ^ j := by
      rw [hoffset_eq, Finset.sum_union hdisj]
    have hsubm : fixed.filter (fun j => val j = true) ∪ mask ⊆ range m := by
      apply Finset.union_subset
      · exact (Finset.filter_subset _ _).trans hfixed
      · exact hmsub.trans Finset.sdiff_subset
    rw [mem_filter, mem_range]
    refine ⟨?_, ?_⟩
    · rw [hunion]
      exact sum_two_pow_lt_of_subset_range hsubm
    · intro j hj
      rw [hunion, testBit_sum_two_pow]
      have hj_not_mask : j ∉ mask := fun hm => (mem_sdiff.mp (hmsub hm)).2 hj
      by_cases hval : val j = true
      · simp [hj, hval]
      · have hvf : val j = false := Bool.eq_false_iff.mpr hval
        simp [hj_not_mask, hvf]
  · intro m₁ _ m₂ _ heq
    have hsum_eq : (∑ j ∈ m₁, 2 ^ j) = ∑ j ∈ m₂, 2 ^ j := Nat.add_left_cancel heq
    ext j
    have htb := congrArg (fun n => n.testBit j) hsum_eq
    rw [testBit_sum_two_pow, testBit_sum_two_pow] at htb
    simpa only [decide_eq_decide] using htb
  · intro y hy
    have hylt : y < 2 ^ m := mem_range.mp (mem_filter.mp hy).1
    have hcond : ∀ j ∈ fixed, y.testBit j = val j := (mem_filter.mp hy).2
    refine ⟨free.filter (fun j => y.testBit j = true), mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hdisj : Disjoint (fixed.filter (fun j => val j = true))
        (free.filter (fun j => y.testBit j = true)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (mem_sdiff.mp (mem_filter.mp hj2).1).2 (mem_filter.mp hj1).1
    have hunion : fixed.filter (fun j => val j = true) ∪
        free.filter (fun j => y.testBit j = true) =
        (range m).filter (fun j => y.testBit j = true) := by
      ext j
      simp only [mem_union, mem_filter, free, mem_sdiff]
      constructor
      · rintro (⟨hjf, hjv⟩ | ⟨⟨hjm, _⟩, hjb⟩)
        · exact ⟨hfixed hjf, by rw [hcond j hjf, hjv]⟩
        · exact ⟨hjm, hjb⟩
      · rintro ⟨hjm, hjb⟩
        by_cases hjf : j ∈ fixed
        · left
          exact ⟨hjf, by rw [← hcond j hjf, hjb]⟩
        · right
          exact ⟨⟨hjm, hjf⟩, hjb⟩
    rw [hoffset_eq, ← Finset.sum_union hdisj, hunion, ← eq_sum_two_pow_filter_testBit m y hylt]
  · intro _ _
    rfl

/-- The zeroth Fourier coefficient of a `k`-bit cylinder is `2 ^ (-k)`. -/
theorem cylinderFourierCoeff_zero {m k : ℕ} (fixed : Finset ℕ) (hfixed : fixed ⊆ range m)
    (hk : fixed.card = k) (val : ℕ → Bool) :
    cylinderFourierCoeff m fixed val 0 = (((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) := by
  rw [cylinderFourierCoeff_eq_prod fixed hfixed val 0]
  have hz : Complex.exp (-(2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) / ((2 ^ m : ℕ) : ℂ))) = 1 := by
    simp
  have hcard : (range m \ fixed).card = m - k := by
    rw [Finset.card_sdiff_of_subset hfixed, Finset.card_range, hk]
  have hkm : k ≤ m := by
    rw [← hk]
    exact (Finset.card_le_card hfixed).trans_eq (Finset.card_range m)
  simp only [hz, one_pow, one_mul, Finset.prod_const, hcard]
  have htwo : (1 + (1 : ℂ)) = (2 : ℂ) := by norm_num
  rw [htwo]
  have hpow : ((2 ^ m : ℕ) : ℂ) = (2 : ℂ) ^ (m - k) * (2 : ℂ) ^ k := by
    push_cast
    rw [← pow_add, Nat.sub_add_cancel hkm]
  rw [hpow]
  have hne : (2 : ℂ) ^ (m - k) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [div_mul_eq_div_div, div_self hne]
  push_cast
  rw [one_div, inv_pow]

/-- Geometric binary-product identity: `∏_{r < t} (1 + w^(2^r)) = ∑_{s < 2^t} w^s`. -/
private theorem prod_one_add_pow_two_pow {R : Type*} [CommSemiring R] (w : R) :
    ∀ t : ℕ, (∏ r ∈ range t, (1 + w ^ (2 ^ r))) = ∑ s ∈ range (2 ^ t), w ^ s
  | 0 => by simp
  | t + 1 => by
    rw [Finset.prod_range_succ, prod_one_add_pow_two_pow w t, mul_add, mul_one,
      Finset.sum_mul, pow_succ', two_mul, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [← pow_add, add_comm]

/-- A list of contiguous free-bit runs `(u, t)` is valid from lower bound `lo` up to
`m` if the runs are ordered, non-overlapping, and lie within `[lo, m)`. -/
def ValidRunsFrom (lo m : ℕ) : List (ℕ × ℕ) → Prop
  | [] => lo ≤ m
  | (u, t) :: rest => lo ≤ u ∧ u + t ≤ m ∧ ValidRunsFrom (u + t) m rest

/-- The union of the half-open intervals `[u, u + t)` covered by a list of runs. -/
def runsFinset : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (u, t) :: rest => Finset.Ico u (u + t) ∪ runsFinset rest

private theorem validRunsFrom_mono {lo₁ lo₂ m : ℕ} (hlo : lo₁ ≤ lo₂) :
    ∀ {runs : List (ℕ × ℕ)}, ValidRunsFrom lo₂ m runs → ValidRunsFrom lo₁ m runs
  | [], h => le_trans hlo h
  | (_, _) :: _, ⟨hu, hutm, hrest⟩ => ⟨le_trans hlo hu, hutm, hrest⟩

private theorem mem_runsFinset_ge {lo m : ℕ} :
    ∀ {runs : List (ℕ × ℕ)}, ValidRunsFrom lo m runs → ∀ j ∈ runsFinset runs, lo ≤ j
  | [], _, j, hj => by simp [runsFinset] at hj
  | (u, t) :: rest, ⟨hu, _, hrest⟩, j, hj => by
    simp only [runsFinset, mem_union, mem_Ico] at hj
    rcases hj with ⟨huj, _⟩ | hjr
    · omega
    · have := mem_runsFinset_ge hrest j hjr
      omega

private theorem validRunsFrom_mem_bounds {lo m : ℕ} :
    ∀ {runs : List (ℕ × ℕ)}, ValidRunsFrom lo m runs →
      ∀ p ∈ runs, lo ≤ p.1 ∧ p.1 + p.2 ≤ m
  | [], _, _, hp => by simp at hp
  | (u, t) :: rest, ⟨hu, hutm, hrest⟩, p, hp => by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hpr
    · exact ⟨hu, hutm⟩
    · have ⟨h1, h2⟩ := validRunsFrom_mem_bounds hrest p hpr
      exact ⟨by omega, h2⟩

private theorem card_runsFinset {lo m : ℕ} :
    ∀ {runs : List (ℕ × ℕ)}, ValidRunsFrom lo m runs →
      (runsFinset runs).card = (runs.map Prod.snd).sum
  | [], _ => by simp [runsFinset]
  | (u, t) :: rest, ⟨_, _, hrest⟩ => by
    have hdisj : Disjoint (Finset.Ico u (u + t)) (runsFinset rest) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 : j < u + t := (mem_Ico.mp hj1).2
      have h2 : u + t ≤ j := mem_runsFinset_ge hrest j hj2
      omega
    simp only [runsFinset, Finset.card_union_of_disjoint hdisj, Nat.card_Ico,
      Nat.add_sub_cancel_left, List.map_cons, List.sum_cons]
    rw [card_runsFinset hrest]

private theorem norm_prod_free_eq_run_prod {m : ℕ} (d : ℕ) :
    ∀ {lo : ℕ} {runs : List (ℕ × ℕ)}, ValidRunsFrom lo m runs →
      ‖∏ j ∈ runsFinset runs,
        (1 + Complex.exp (-(2 * Real.pi * Complex.I * (d : ℂ) / ((2 ^ m : ℕ) : ℂ))) ^ (2 ^ j))‖ =
        (runs.map fun p => ‖dirichletSum (2 ^ p.2) ((d : ℝ) / (2 ^ (m - p.1) : ℝ))‖).prod
  | _, [], _ => by simp [runsFinset]
  | _, (u, t) :: rest, ⟨_, hutm, hrest⟩ => by
    set z : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (d : ℂ) / ((2 ^ m : ℕ) : ℂ)))
    have hdisj : Disjoint (Finset.Ico u (u + t)) (runsFinset rest) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 : j < u + t := (mem_Ico.mp hj1).2
      have h2 : u + t ≤ j := mem_runsFinset_ge hrest j hj2
      omega
    simp only [runsFinset, Finset.prod_union hdisj, norm_mul, List.map_cons, List.prod_cons]
    congr 1
    · have hIco :
          (∏ j ∈ Finset.Ico u (u + t), (1 + z ^ (2 ^ j))) =
            ∏ r ∈ range t, (1 + (z ^ (2 ^ u)) ^ (2 ^ r)) := by
        refine Finset.prod_bij (fun j _ => j - u) ?_ ?_ ?_ ?_
        · intro j hj
          have h1 := (mem_Ico.mp hj).1
          have h2 := (mem_Ico.mp hj).2
          exact mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (mem_Ico.mp hj₁).1
          have h2 := (mem_Ico.mp hj₂).1
          omega
        · intro r hr
          have hrlt : r < t := mem_range.mp hr
          refine ⟨u + r, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have h1 := (mem_Ico.mp hj).1
          rw [← pow_mul, ← pow_add, Nat.add_sub_of_le h1]
      rw [hIco, prod_one_add_pow_two_pow]
      have hconj :
          (∑ s ∈ range (2 ^ t), (z ^ (2 ^ u)) ^ s) =
            starRingEnd ℂ (dirichletSum (2 ^ t) ((d : ℝ) / (2 ^ (m - u) : ℝ))) := by
        unfold dirichletSum
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro s _
        dsimp only [z]
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj]
        congr 1
        have hum : u ≤ m := by omega
        have hpow : (2 : ℂ) ^ m = (2 : ℂ) ^ u * (2 : ℂ) ^ (m - u) := by
          rw [← pow_add, Nat.add_sub_of_le hum]
        have h2u : (2 : ℂ) ^ u ≠ 0 := pow_ne_zero _ two_ne_zero
        have h2mu : (2 : ℂ) ^ (m - u) ≠ 0 := pow_ne_zero _ two_ne_zero
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I,
          map_ofNat, Nat.cast_pow, Nat.cast_ofNat]
        push_cast
        rw [hpow]
        field_simp [h2u, h2mu]
      rw [hconj, Complex.norm_conj]
    · exact norm_prod_free_eq_run_prod d hrest

/-- The modulus of a cylinder Fourier coefficient factors into one Dirichlet-kernel
modulus per contiguous run of free bits (`scattered_fourier.py` line 91). -/
theorem norm_cylinderFourierCoeff_eq_run_prod {m : ℕ} (fixed : Finset ℕ)
    (hfixed : fixed ⊆ range m) (val : ℕ → Bool) (runs : List (ℕ × ℕ))
    (hvalid : ValidRunsFrom 0 m runs) (hcover : runsFinset runs = range m \ fixed) (d : ℕ) :
    ‖cylinderFourierCoeff m fixed val d‖ =
      (runs.map fun p => ‖dirichletSum (2 ^ p.2) ((d : ℝ) / (2 ^ (m - p.1) : ℝ))‖).prod /
        (2 ^ m : ℝ) := by
  rw [cylinderFourierCoeff_eq_prod fixed hfixed val d]
  dsimp only
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  have hz1 :
      ‖Complex.exp (-(2 * Real.pi * Complex.I * (d : ℂ) / ((2 ^ m : ℕ) : ℂ)))‖ = 1 := by
    have h : -(2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / ((2 ^ m : ℕ) : ℂ)) =
        2 * Real.pi * Complex.I * ((-(d : ℝ) / (2 ^ m : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h, norm_exp_two_pi_I_mul]
  rw [hz1, one_pow, one_mul, ← hcover, norm_prod_free_eq_run_prod d hvalid]
  norm_cast

/-- Splitting a sum over `range (a * b)` into quotient and remainder blocks. -/
private theorem sum_range_mul_eq (a b : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ range (a * b), f d) = ∑ r ∈ range b, ∑ q ∈ range a, f (q * b + r) := by
  by_cases hb : b = 0
  · subst hb; simp
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb
  rw [Finset.sum_comm]
  symm
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => p.1 * b + p.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hp1 : p.1 < a := mem_range.mp (mem_product.mp hp).1
    have hp2 : p.2 < b := mem_range.mp (mem_product.mp hp).2
    rw [mem_range]
    have h1 : p.1 + 1 ≤ a := hp1
    have h2 : (p.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    nlinarith
  · intro p₁ hp₁ p₂ hp₂ heq
    have h12 : p₁.2 < b := mem_range.mp (mem_product.mp hp₁).2
    have h22 : p₂.2 < b := mem_range.mp (mem_product.mp hp₂).2
    have hq : p₁.1 = p₂.1 := by
      have h1 : (p₁.1 * b + p₁.2) / b = p₁.1 := by
        rw [mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt h12, add_zero]
      have h2 : (p₂.1 * b + p₂.2) / b = p₂.1 := by
        rw [mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt h22, add_zero]
      rw [← h1, ← h2, heq]
    have hr : p₁.2 = p₂.2 := by
      rw [hq] at heq
      omega
    exact Prod.ext hq hr
  · intro d hd
    have hdlt : d < a * b := mem_range.mp hd
    refine ⟨(d / b, d % b), mem_product.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
      mem_range.mpr (Nat.mod_lt d hbpos)⟩, ?_⟩
    dsimp only
    rw [mul_comm, Nat.div_add_mod]
  · intro _ _
    rfl

/-- Iterated-conditioning L¹ bound for a product of Dirichlet kernels over valid
runs (`scattered_fourier.py` lines 94–100): conditioning from the lowest-bit
(largest-denominator) run leaves all remaining factors invariant. -/
private theorem run_dirichlet_prod_avg_le {m : ℕ} :
    ∀ {lo : ℕ} (runs : List (ℕ × ℕ)), ValidRunsFrom lo m runs →
      (∑ d ∈ range (2 ^ m),
        (runs.map fun p => ‖dirichletSum (2 ^ p.2) ((d : ℝ) / (2 ^ (m - p.1) : ℝ))‖).prod) /
        (2 ^ m : ℝ) ≤
        (runs.map fun p => 3 + (p.2 : ℝ) * Real.log 2).prod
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
          (3 + (t : ℝ) * Real.log 2) * (∑ d ∈ range (2 ^ m), F d) := by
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
              ((2 ^ u : ℝ) * ((2 ^ t : ℝ) * (3 + (t : ℝ) * Real.log 2))) * F r := by
            apply Finset.sum_le_sum
            intro r _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (dirichletSum_avg_abs_le t ((r : ℝ) / (2 ^ s : ℝ)))
                (by positivity))
              (hF_nonneg r)
        _ = (3 + (t : ℝ) * Real.log 2) * ((2 ^ (u + t) : ℝ) * ∑ r ∈ range (2 ^ s), F r) := by
            rw [← Finset.mul_sum, pow_add]
            ring
        _ = (3 + (t : ℝ) * Real.log 2) * (∑ d ∈ range (2 ^ m), F d) := by
            rw [hF_avg]
    have hih := run_dirichlet_prod_avg_le rest hrest
    have hfac_nonneg : 0 ≤ 3 + (t : ℝ) * Real.log 2 := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    simp only [List.map_cons, List.prod_cons]
    calc
      (∑ d ∈ range (2 ^ m), ‖dirichletSum (2 ^ t) ((d : ℝ) / (2 ^ M : ℝ))‖ * F d) / (2 ^ m : ℝ)
        ≤ ((3 + (t : ℝ) * Real.log 2) * (∑ d ∈ range (2 ^ m), F d)) / (2 ^ m : ℝ) :=
          div_le_div_of_nonneg_right hmain_sum (by positivity)
      _ = (3 + (t : ℝ) * Real.log 2) * ((∑ d ∈ range (2 ^ m), F d) / (2 ^ m : ℝ)) := by ring
      _ ≤ (3 + (t : ℝ) * Real.log 2) * (rest.map fun p => 3 + (p.2 : ℝ) * Real.log 2).prod :=
          mul_le_mul_of_nonneg_left hih hfac_nonneg

/-- Run-factored Fourier L¹ norm bound for any valid contiguous-run decomposition
of the free bit positions of a binary cylinder. -/
theorem cylinder_fourier_l1_le_run_prod {m : ℕ} (fixed : Finset ℕ) (hfixed : fixed ⊆ range m)
    (val : ℕ → Bool) (runs : List (ℕ × ℕ)) (hvalid : ValidRunsFrom 0 m runs)
    (hcover : runsFinset runs = range m \ fixed) :
    (∑ d ∈ range (2 ^ m), ‖cylinderFourierCoeff m fixed val d‖) ≤
      (runs.map fun p => 3 + (p.2 : ℝ) * Real.log 2).prod := by
  simp_rw [norm_cylinderFourierCoeff_eq_run_prod fixed hfixed val runs hvalid hcover,
    ← Finset.sum_div]
  exact run_dirichlet_prod_avg_le runs hvalid

/-- Canonical decomposition of `[lo, m) \ bs` into `bs.length + 1` contiguous
(possibly empty) runs, given a strictly increasing list `bs` of fixed bit positions
in `[lo, m)`. -/
def gapsFrom (lo m : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(lo, m - lo)]
  | b :: bs => (lo, b - lo) :: gapsFrom (b + 1) m bs

private theorem gapsFrom_length (lo m : ℕ) :
    ∀ bs : List ℕ, (gapsFrom lo m bs).length = bs.length + 1
  | [] => rfl
  | _ :: bs => by
    simp [gapsFrom, gapsFrom_length]

private theorem gapsFrom_valid :
    ∀ (bs : List ℕ) (lo m : ℕ),
      lo ≤ m → bs.Pairwise (· < ·) → (∀ b ∈ bs, lo ≤ b ∧ b < m) →
        ValidRunsFrom lo m (gapsFrom lo m bs)
  | [], lo, m, hlo, _, _ => by
    simp only [gapsFrom, ValidRunsFrom]
    exact ⟨le_rfl, by omega, by omega⟩
  | b :: bs, lo, m, _, hpw, hmem => by
    have hb : lo ≤ b ∧ b < m := hmem b (List.mem_cons_self ..)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hrest : ValidRunsFrom (b + 1) m (gapsFrom (b + 1) m bs) := by
      apply gapsFrom_valid bs (b + 1) m (by omega) hpw_cons.2
      intro b' hb'
      exact ⟨by have := hpw_cons.1 b' hb'; omega, (hmem b' (List.mem_cons_of_mem b hb')).2⟩
    simp only [gapsFrom, ValidRunsFrom]
    exact ⟨le_rfl, by omega, validRunsFrom_mono (by omega : lo + (b - lo) ≤ b + 1) hrest⟩

private theorem gapsFrom_runsFinset :
    ∀ (bs : List ℕ) (lo m : ℕ),
      lo ≤ m → bs.Pairwise (· < ·) → (∀ b ∈ bs, lo ≤ b ∧ b < m) →
        runsFinset (gapsFrom lo m bs) = Finset.Ico lo m \ bs.toFinset
  | [], lo, m, hlo, _, _ => by
    simp [gapsFrom, runsFinset, Nat.add_sub_of_le hlo]
  | b :: bs, lo, m, _, hpw, hmem => by
    have hb : lo ≤ b ∧ b < m := hmem b (List.mem_cons_self ..)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hrest := gapsFrom_runsFinset bs (b + 1) m (by omega) hpw_cons.2 (fun b' hb' =>
      ⟨by have := hpw_cons.1 b' hb'; omega, (hmem b' (List.mem_cons_of_mem b hb')).2⟩)
    simp only [gapsFrom, runsFinset, Nat.add_sub_of_le hb.1, hrest, List.toFinset_cons]
    ext j
    simp only [mem_union, mem_Ico, mem_sdiff, mem_insert, List.mem_toFinset]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hjbs⟩)
      · refine ⟨⟨h1, by omega⟩, ?_⟩
        rintro (rfl | hjbs)
        · omega
        · have := hpw_cons.1 j hjbs
          omega
      · refine ⟨⟨by omega, h2⟩, ?_⟩
        rintro (rfl | h)
        · omega
        · exact hjbs h
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      have hjb : j ≠ b := fun h => hnot (Or.inl h)
      have hjbs : j ∉ bs := fun h => hnot (Or.inr h)
      rcases lt_or_gt_of_ne hjb with hlt | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hjbs⟩

/-- Elementary AM–GM inequality for a nonempty list of positive reals, proved
directly from `Real.log_le_sub_one_of_pos`. -/
private theorem list_prod_le_pow_avg (xs : List ℝ) (hne : xs ≠ []) (hpos : ∀ x ∈ xs, 0 < x) :
    xs.prod ≤ (xs.sum / (xs.length : ℝ)) ^ xs.length := by
  have hlen_pos : (0 : ℝ) < (xs.length : ℝ) := by
    exact_mod_cast List.length_pos_of_ne_nil hne
  have hsum_pos : 0 < xs.sum := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons a as =>
      have ha : 0 < a := hpos a (List.mem_cons_self ..)
      have has : 0 ≤ as.sum := List.sum_nonneg fun x hx => (hpos x (List.mem_cons_of_mem a hx)).le
      simp only [List.sum_cons]
      linarith
  set μ : ℝ := xs.sum / (xs.length : ℝ)
  have hμ : 0 < μ := div_pos hsum_pos hlen_pos
  have hlog_prod : ∀ l : List ℝ, (∀ x ∈ l, 0 < x) →
      Real.log l.prod = (l.map Real.log).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro hpa
      have ha : 0 < a := hpa a (List.mem_cons_self ..)
      have has : ∀ x ∈ as, 0 < x := fun x hx => hpa x (List.mem_cons_of_mem a hx)
      have hprod_pos : 0 < as.prod := List.prod_pos has
      simp only [List.prod_cons, List.map_cons, List.sum_cons]
      rw [Real.log_mul ha.ne' hprod_pos.ne', ih has]
  have hdiv_pos : ∀ x ∈ xs.map (fun y => y / μ), 0 < x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact div_pos (hpos y hy) hμ
  have hlog_le : Real.log (xs.map (fun y => y / μ)).prod ≤ 0 := by
    rw [hlog_prod _ hdiv_pos, List.map_map]
    have hterm_le : ∀ l : List ℝ, (∀ x ∈ l, 0 < x) →
        (l.map (Real.log ∘ fun y => y / μ)).sum ≤ (l.map fun y => y / μ - 1).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hpa
        have ha : 0 < a := hpa a (List.mem_cons_self ..)
        have has : ∀ x ∈ as, 0 < x := fun x hx => hpa x (List.mem_cons_of_mem a hx)
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        exact add_le_add (Real.log_le_sub_one_of_pos (div_pos ha hμ)) (ih has)
    have hsum_zero : (xs.map fun y => y / μ - 1).sum = 0 := by
      have hlin : ∀ l : List ℝ, (l.map fun y => y / μ - 1).sum = l.sum / μ - (l.length : ℝ) := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [ih]
          ring
      rw [hlin]
      dsimp only [μ]
      field_simp [hsum_pos.ne', hlen_pos.ne']
      ring
    linarith [hterm_le xs hpos]
  have hprod_le_one : (xs.map (fun y => y / μ)).prod ≤ 1 := by
    have hp : 0 < (xs.map (fun y => y / μ)).prod := List.prod_pos hdiv_pos
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hp, Real.exp_zero] at hexp
  have hprod_div : ∀ l : List ℝ, (l.map (fun y => y / μ)).prod = l.prod / μ ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]
      ring
  rw [hprod_div xs] at hprod_le_one
  exact (div_le_one (pow_pos hμ _)).mp hprod_le_one

/-- Uniform Fourier L¹ norm bound for any `k`-bit fixed cylinder on `range (2 ^ m)`
(`scattered_fourier.py` line 103):
`∑_{d < 2^m} ‖ghat(d)‖ ≤ (3 + log 2 * (m - k) / (k + 1)) ^ (k + 1)`. -/
theorem cylinder_fourier_l1_le {m k : ℕ} (fixed : Finset ℕ) (hfixed : fixed ⊆ range m)
    (hk : fixed.card = k) (val : ℕ → Bool) :
    (∑ d ∈ range (2 ^ m), ‖cylinderFourierCoeff m fixed val d‖) ≤
      (3 + Real.log 2 * ((m - k : ℕ) : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) := by
  let bs : List ℕ := fixed.sort
  let runs : List (ℕ × ℕ) := gapsFrom 0 m bs
  have hpw : bs.Pairwise (· < ·) := (fixed.sortedLT_sort).pairwise
  have hmem : ∀ b ∈ bs, 0 ≤ b ∧ b < m := fun b hb =>
    ⟨Nat.zero_le b, mem_range.mp (hfixed ((Finset.mem_sort (· ≤ ·)).mp hb))⟩
  have hvalid : ValidRunsFrom 0 m runs := gapsFrom_valid bs 0 m (Nat.zero_le m) hpw hmem
  have hcover : runsFinset runs = range m \ fixed := by
    rw [gapsFrom_runsFinset bs 0 m (Nat.zero_le m) hpw hmem, Nat.Ico_zero_eq_range]
    simp [bs]
  have hlen : runs.length = k + 1 := by
    rw [gapsFrom_length, Finset.length_sort, hk]
  have hsum_t : (runs.map Prod.snd).sum = m - k := by
    rw [← card_runsFinset hvalid, hcover, Finset.card_sdiff_of_subset hfixed,
      Finset.card_range, hk]
  have hrun_le := cylinder_fourier_l1_le_run_prod fixed hfixed val runs hvalid hcover
  let xs : List ℝ := runs.map fun p => 3 + (p.2 : ℝ) * Real.log 2
  have hxs_len : xs.length = k + 1 := by simp [xs, hlen]
  have hxs_ne : xs ≠ [] := by
    intro h
    have : xs.length = 0 := by simp [h]
    omega
  have hxs_pos : ∀ x ∈ xs, 0 < x := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hxs_sum : xs.sum = 3 * ((k : ℝ) + 1) + Real.log 2 * ((m - k : ℕ) : ℝ) := by
    have hlin : ∀ l : List (ℕ × ℕ),
        (l.map fun p => 3 + (p.2 : ℝ) * Real.log 2).sum =
          3 * (l.length : ℝ) + Real.log 2 * ((l.map Prod.snd).sum : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [ih]
        ring
    dsimp only [xs]
    rw [hlin, hlen, hsum_t]
    push_cast
    ring
  have hamgm := list_prod_le_pow_avg xs hxs_ne hxs_pos
  have havg : xs.sum / (xs.length : ℝ) = 3 + Real.log 2 * ((m - k : ℕ) : ℝ) / ((k : ℝ) + 1) := by
    rw [hxs_sum, hxs_len]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hk1]
  rw [havg, hxs_len] at hamgm
  exact hrun_le.trans hamgm

/-! ### Section 4: Pattern Discrepancy and Adaptive Tree TV Bounds -/

/-- Discrete Fourier inversion on `range Q`: every function `g : ℕ → ℂ` on
`range Q` equals the inverse DFT of its normalized DFT. -/
private theorem discrete_fourier_inversion {Q : ℕ} (hQ : 0 < Q) (g : ℕ → ℂ)
    {y : ℕ} (hy : y ∈ range Q) :
    g y =
      ∑ d ∈ range Q,
        ((∑ y' ∈ range Q,
          g y' * Complex.exp (-(2 * Real.pi * Complex.I * ((d * y' : ℕ) : ℂ) / (Q : ℂ)))) /
          (Q : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (Q : ℂ)) := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y' ∈ range Q,
      (∑ d ∈ range Q,
        g y' * Complex.exp (-(2 * Real.pi * Complex.I * ((d * y' : ℕ) : ℂ) / (Q : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (Q : ℂ))) =
        if y' = y then g y' * (Q : ℂ) else 0 := by
    intro y' hy'
    have hmul : ∀ d : ℕ,
        g y' * Complex.exp (-(2 * Real.pi * Complex.I * ((d * y' : ℕ) : ℂ) / (Q : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (Q : ℂ)) =
        g y' * Complex.exp (2 * Real.pi * Complex.I * ((((y : ℤ) - (y' : ℤ)) * (d : ℤ) : ℤ) : ℂ) / (Q : ℂ)) := by
      intro d
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hmul, ← Finset.mul_sum, sum_exp_int_div_eq hQ ((y : ℤ) - (y' : ℤ))]
    have hylt : y < Q := mem_range.mp hy
    have hy'lt : y' < Q := mem_range.mp hy'
    have hiff : ((Q : ℤ) ∣ (y : ℤ) - (y' : ℤ)) ↔ y' = y := by
      constructor
      · intro ⟨q, hq⟩
        have hq0 : q = 0 := by nlinarith
        subst hq0
        omega
      · rintro rfl
        simp
    by_cases heq : y' = y
    · simp [heq]
    · have hnd : ¬ ((Q : ℤ) ∣ (y : ℤ) - (y' : ℤ)) := fun h => heq (hiff.mp h)
      simp [heq, hnd]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (range Q) y]
  simp [hy, hQ0]

/-- Fourier discrepancy bound for any `k`-bit binary cylinder under Shor's
readout distribution `shorProb a (2 ^ m)`:
`|P_Shor(cylinder) - 2^(-k)| ≤ ∑_{d ≠ 0} ‖ghat(d)‖ * ‖C(d)‖`. -/
theorem pattern_discrepancy_le {G : Type*} [Group G] [DecidableEq G]
    (a : G) {m k : ℕ} (fixed : Finset ℕ) (hfixed : fixed ⊆ range m)
    (hk : fixed.card = k) (val : ℕ → Bool) :
    |∑ y ∈ range (2 ^ m), shorProb a (2 ^ m) y * cylinderIndicator m fixed val y -
      (2 : ℝ)⁻¹ ^ k| ≤
      ∑ d ∈ (range (2 ^ m)).erase 0,
        ‖cylinderFourierCoeff m fixed val d‖ * ‖shorCharFunc a (2 ^ m) d‖ := by
  have hQ : 0 < 2 ^ m := by positivity
  have hparseval :
      ((∑ y ∈ range (2 ^ m), shorProb a (2 ^ m) y * cylinderIndicator m fixed val y : ℝ) : ℂ) =
        ∑ d ∈ range (2 ^ m), cylinderFourierCoeff m fixed val d * shorCharFunc a (2 ^ m) d := by
    push_cast
    have hinv : ∀ y ∈ range (2 ^ m),
        (shorProb a (2 ^ m) y : ℂ) * (cylinderIndicator m fixed val y : ℂ) =
          ∑ d ∈ range (2 ^ m),
            cylinderFourierCoeff m fixed val d *
              ((shorProb a (2 ^ m) y : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (2 ^ m : ℂ))) := by
      intro y hy
      conv_lhs => rw [discrete_fourier_inversion hQ (fun z => (cylinderIndicator m fixed val z : ℂ)) hy]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      unfold cylinderFourierCoeff
      push_cast
      ring
    rw [Finset.sum_congr rfl hinv, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.mul_sum]
    unfold shorCharFunc
    push_cast
    rfl
  have h0mem : 0 ∈ range (2 ^ m) := mem_range.mpr hQ
  have hC0 : shorCharFunc a (2 ^ m) 0 = 1 := by
    have h := shor_char_func_eq a hQ (Nat.zero_le (2 ^ m))
    have hQ0 : ((2 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    simpa [hQ0] using h
  have hdiff :
      ((∑ y ∈ range (2 ^ m), shorProb a (2 ^ m) y * cylinderIndicator m fixed val y -
        (2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) =
        ∑ d ∈ (range (2 ^ m)).erase 0,
          cylinderFourierCoeff m fixed val d * shorCharFunc a (2 ^ m) d := by
    rw [Complex.ofReal_sub, hparseval, ← Finset.add_sum_erase _ _ h0mem,
      cylinderFourierCoeff_zero fixed hfixed hk val, hC0, mul_one, add_sub_cancel_left]
  calc
    |∑ y ∈ range (2 ^ m), shorProb a (2 ^ m) y * cylinderIndicator m fixed val y -
        (2 : ℝ)⁻¹ ^ k|
      = ‖((∑ y ∈ range (2 ^ m), shorProb a (2 ^ m) y * cylinderIndicator m fixed val y -
          (2 : ℝ)⁻¹ ^ k : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
    _ = ‖∑ d ∈ (range (2 ^ m)).erase 0,
          cylinderFourierCoeff m fixed val d * shorCharFunc a (2 ^ m) d‖ := by rw [hdiff]
    _ ≤ ∑ d ∈ (range (2 ^ m)).erase 0,
          ‖cylinderFourierCoeff m fixed val d * shorCharFunc a (2 ^ m) d‖ := norm_sum_le _ _
    _ = ∑ d ∈ (range (2 ^ m)).erase 0,
          ‖cylinderFourierCoeff m fixed val d‖ * ‖shorCharFunc a (2 ^ m) d‖ := by
        simp_rw [norm_mul]

/-- The finset of all canonical `k`-bit cylinder specifications `(fixed, trues)` on
`range m`, where `fixed ⊆ range m`, `fixed.card = k`, and `trues ⊆ fixed`. -/
def allPatterns (m k : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((range m).powersetCard k).biUnion fun fixed =>
    fixed.powerset.map ⟨fun trues => (fixed, trues), fun _ _ h => (Prod.mk.inj h).2⟩

/-- There are exactly `Nat.choose m k * 2 ^ k` canonical `k`-bit cylinders on `m` bits. -/
theorem allPatterns_card (m k : ℕ) :
    (allPatterns m k).card = Nat.choose m k * 2 ^ k := by
  unfold allPatterns
  rw [Finset.card_biUnion]
  · have hterm : ∀ fixed ∈ (range m).powersetCard k,
        (fixed.powerset.map ⟨fun trues => (fixed, trues), fun _ _ h => (Prod.mk.inj h).2⟩).card =
          2 ^ k := by
      intro fixed hf
      rw [Finset.card_map, Finset.card_powerset, (mem_powersetCard.mp hf).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_range, smul_eq_mul]
  · intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_map] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁
    obtain ⟨_, _, heq⟩ := hp₂
    exact hne (Prod.mk.inj heq).1.symm

/-- An adaptive decision tree making `k` sequential bit queries on `Fin (2 ^ m)`,
choosing each next bit position `pos : Fin m` as an arbitrary function of the
previous answers. -/
inductive AdaptiveTree (m : ℕ) : ℕ → Type
  | leaf : AdaptiveTree m 0
  | branch {k : ℕ} (pos : Fin m)
      (onFalse : AdaptiveTree m k) (onTrue : AdaptiveTree m k) :
      AdaptiveTree m (k + 1)

/-- Predicate asserting that no root-to-leaf path of `T` queries any bit position
in `S` or repeats a bit position along the path. -/
def AdaptiveTree.Distinct {m : ℕ} : {k : ℕ} → Finset ℕ → AdaptiveTree m k → Prop
  | 0, _, .leaf => True
  | _ + 1, S, .branch pos onFalse onTrue =>
    pos.val ∉ S ∧ onFalse.Distinct (insert pos.val S) ∧ onTrue.Distinct (insert pos.val S)

/-- Predicate asserting that every root-to-leaf path of `T` queries `k` pairwise
distinct bit positions in `range m`. -/
def AdaptiveTree.IsDistinct {m k : ℕ} (T : AdaptiveTree m k) : Prop :=
  T.Distinct ∅

/-- Evaluate an adaptive decision tree on an input `y : Fin (2 ^ m)`, returning the
`k`-bit answer transcript `Fin k → Bool`. -/
def AdaptiveTree.eval {m : ℕ} : {k : ℕ} → AdaptiveTree m k → Fin (2 ^ m) → (Fin k → Bool)
  | 0, .leaf, _ => Fin.elim0
  | _ + 1, .branch pos onFalse onTrue, y =>
    if y.val.testBit pos.val then
      Fin.cons true (onTrue.eval y)
    else
      Fin.cons false (onFalse.eval y)

/-- The canonical `(fixed, trues)` cylinder specification reached by following
transcript `ℓ : Fin k → Bool` from the root of `T`. -/
def AdaptiveTree.leafPattern {m : ℕ} :
    {k : ℕ} → AdaptiveTree m k → (Fin k → Bool) → Finset ℕ × Finset ℕ
  | 0, .leaf, _ => (∅, ∅)
  | _ + 1, .branch pos onFalse onTrue, ℓ =>
    let rest :=
      if ℓ 0 then onTrue.leafPattern (Fin.tail ℓ) else onFalse.leafPattern (Fin.tail ℓ)
    (insert pos.val rest.1, if ℓ 0 then insert pos.val rest.2 else rest.2)

/-- Probability of reaching transcript `ℓ` under a distribution `p` on `range (2 ^ m)`. -/
def AdaptiveTree.leafProb {m k : ℕ} (p : ℕ → ℝ) (T : AdaptiveTree m k) (ℓ : Fin k → Bool) : ℝ :=
  ∑ y : Fin (2 ^ m), if T.eval y = ℓ then p y.val else 0

/-- Total variation distance `(1 / 2) ∑_ℓ |P(ℓ) - 2^(-k)|` between the leaf
transcript distribution of `T` under `p` and the uniform distribution on `Fin k → Bool`. -/
noncomputable def AdaptiveTree.leafTV {m k : ℕ} (p : ℕ → ℝ) (T : AdaptiveTree m k) : ℝ :=
  (1 / 2 : ℝ) * ∑ ℓ : Fin k → Bool, |T.leafProb p ℓ - (2 : ℝ)⁻¹ ^ k|

private theorem AdaptiveTree.leafPattern_disjoint {m : ℕ} :
    ∀ {k : ℕ} {S : Finset ℕ} (T : AdaptiveTree m k), T.Distinct S →
      ∀ ℓ : Fin k → Bool, Disjoint (T.leafPattern ℓ).1 S
  | 0, _, .leaf, _, _ => Finset.disjoint_empty_left _
  | _ + 1, S, .branch pos onFalse onTrue, hdist, ℓ => by
    obtain ⟨hnot, hF, hT⟩ := hdist
    have hrest :
        Disjoint
          (if ℓ 0 then onTrue.leafPattern (Fin.tail ℓ) else onFalse.leafPattern (Fin.tail ℓ)).1
          (insert pos.val S) := by
      split_ifs
      · exact leafPattern_disjoint onTrue hT (Fin.tail ℓ)
      · exact leafPattern_disjoint onFalse hF (Fin.tail ℓ)
    simp only [AdaptiveTree.leafPattern, Finset.disjoint_insert_left]
    exact ⟨hnot, hrest.mono_right (Finset.subset_insert _ _)⟩

private theorem AdaptiveTree.leafPattern_trues_subset {m : ℕ} :
    ∀ {k : ℕ} (T : AdaptiveTree m k) (ℓ : Fin k → Bool),
      (T.leafPattern ℓ).2 ⊆ (T.leafPattern ℓ).1
  | 0, .leaf, _ => Finset.Subset.refl _
  | _ + 1, .branch pos onFalse onTrue, ℓ => by
    simp only [AdaptiveTree.leafPattern]
    split_ifs
    · exact Finset.insert_subset_insert pos.val (leafPattern_trues_subset onTrue (Fin.tail ℓ))
    · exact (leafPattern_trues_subset onFalse (Fin.tail ℓ)).trans (Finset.subset_insert _ _)

private theorem AdaptiveTree.leafPattern_subset_range {m : ℕ} :
    ∀ {k : ℕ} (T : AdaptiveTree m k) (ℓ : Fin k → Bool),
      (T.leafPattern ℓ).1 ⊆ range m
  | 0, .leaf, _ => Finset.empty_subset _
  | _ + 1, .branch pos onFalse onTrue, ℓ => by
    simp only [AdaptiveTree.leafPattern]
    apply Finset.insert_subset (mem_range.mpr pos.isLt)
    split_ifs
    · exact leafPattern_subset_range onTrue (Fin.tail ℓ)
    · exact leafPattern_subset_range onFalse (Fin.tail ℓ)

private theorem AdaptiveTree.leafPattern_card {m : ℕ} :
    ∀ {k : ℕ} {S : Finset ℕ} (T : AdaptiveTree m k), T.Distinct S →
      ∀ ℓ : Fin k → Bool, (T.leafPattern ℓ).1.card = k
  | 0, _, .leaf, _, _ => rfl
  | k + 1, S, .branch pos onFalse onTrue, hdist, ℓ => by
    obtain ⟨_, hF, hT⟩ := hdist
    simp only [AdaptiveTree.leafPattern]
    have hnot :
        pos.val ∉
          (if ℓ 0 then onTrue.leafPattern (Fin.tail ℓ) else onFalse.leafPattern (Fin.tail ℓ)).1 := by
      split_ifs
      · exact (Finset.disjoint_right.mp (leafPattern_disjoint onTrue hT (Fin.tail ℓ)))
          (mem_insert_self _ _)
      · exact (Finset.disjoint_right.mp (leafPattern_disjoint onFalse hF (Fin.tail ℓ)))
          (mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hnot]
    split_ifs
    · rw [leafPattern_card onTrue hT (Fin.tail ℓ)]
    · rw [leafPattern_card onFalse hF (Fin.tail ℓ)]

/-- Every leaf of a distinct-query `AdaptiveTree m k` yields a valid canonical
pattern in `allPatterns m k`. -/
theorem AdaptiveTree.leafPattern_mem_allPatterns {m k : ℕ}
    (T : AdaptiveTree m k) (hT : T.IsDistinct) (ℓ : Fin k → Bool) :
    T.leafPattern ℓ ∈ allPatterns m k := by
  unfold allPatterns
  rw [mem_biUnion]
  refine ⟨(T.leafPattern ℓ).1, mem_powersetCard.mpr
    ⟨T.leafPattern_subset_range ℓ, T.leafPattern_card hT ℓ⟩, ?_⟩
  rw [mem_map]
  exact ⟨(T.leafPattern ℓ).2, mem_powerset.mpr (T.leafPattern_trues_subset ℓ), rfl⟩

/-- Distinct leaves of a distinct-query `AdaptiveTree m k` produce distinct
`(fixed, trues)` cylinder specifications. -/
theorem AdaptiveTree.leafPattern_injective {m : ℕ} :
    ∀ {k : ℕ} {S : Finset ℕ} (T : AdaptiveTree m k), T.Distinct S →
      Function.Injective T.leafPattern
  | 0, _, .leaf, _, ℓ₁, ℓ₂, _ => by
    funext i
    exact Fin.elim0 i
  | _ + 1, S, .branch pos onFalse onTrue, hdist, ℓ₁, ℓ₂, heq => by
    obtain ⟨_, hF, hT⟩ := hdist
    have hnot1 :
        pos.val ∉
          (if ℓ₁ 0 then onTrue.leafPattern (Fin.tail ℓ₁) else onFalse.leafPattern (Fin.tail ℓ₁)).1 := by
      split_ifs
      · exact (Finset.disjoint_right.mp (leafPattern_disjoint onTrue hT (Fin.tail ℓ₁)))
          (mem_insert_self _ _)
      · exact (Finset.disjoint_right.mp (leafPattern_disjoint onFalse hF (Fin.tail ℓ₁)))
          (mem_insert_self _ _)
    have hnot2 :
        pos.val ∉
          (if ℓ₂ 0 then onTrue.leafPattern (Fin.tail ℓ₂) else onFalse.leafPattern (Fin.tail ℓ₂)).1 := by
      split_ifs
      · exact (Finset.disjoint_right.mp (leafPattern_disjoint onTrue hT (Fin.tail ℓ₂)))
          (mem_insert_self _ _)
      · exact (Finset.disjoint_right.mp (leafPattern_disjoint onFalse hF (Fin.tail ℓ₂)))
          (mem_insert_self _ _)
    have hnot1_trues :
        pos.val ∉
          (if ℓ₁ 0 then onTrue.leafPattern (Fin.tail ℓ₁) else onFalse.leafPattern (Fin.tail ℓ₁)).2 := by
      intro hmem
      apply hnot1
      split_ifs at hmem ⊢
      · exact leafPattern_trues_subset onTrue (Fin.tail ℓ₁) hmem
      · exact leafPattern_trues_subset onFalse (Fin.tail ℓ₁) hmem
    have hnot2_trues :
        pos.val ∉
          (if ℓ₂ 0 then onTrue.leafPattern (Fin.tail ℓ₂) else onFalse.leafPattern (Fin.tail ℓ₂)).2 := by
      intro hmem
      apply hnot2
      split_ifs at hmem ⊢
      · exact leafPattern_trues_subset onTrue (Fin.tail ℓ₂) hmem
      · exact leafPattern_trues_subset onFalse (Fin.tail ℓ₂) hmem
    have hmem_iff : ∀ (b : Bool) (A : Finset ℕ), pos.val ∉ A →
        ((pos.val ∈ if b then insert pos.val A else A) ↔ b = true) := by
      intro b A hA
      cases b <;> simp [hA]
    have h2eq :
        ((AdaptiveTree.branch pos onFalse onTrue).leafPattern ℓ₁).2 =
          ((AdaptiveTree.branch pos onFalse onTrue).leafPattern ℓ₂).2 := congrArg Prod.snd heq
    have h0eq : ℓ₁ 0 = ℓ₂ 0 := by
      have hiff :
          (pos.val ∈ ((AdaptiveTree.branch pos onFalse onTrue).leafPattern ℓ₁).2) ↔
            (pos.val ∈ ((AdaptiveTree.branch pos onFalse onTrue).leafPattern ℓ₂).2) := by
        rw [h2eq]
      simp only [AdaptiveTree.leafPattern] at hiff
      rw [hmem_iff (ℓ₁ 0) _ hnot1_trues, hmem_iff (ℓ₂ 0) _ hnot2_trues] at hiff
      cases h1 : ℓ₁ 0 <;> cases h2 : ℓ₂ 0 <;> simp_all
    have h1eq :
        ((AdaptiveTree.branch pos onFalse onTrue).leafPattern ℓ₁).1 =
          ((AdaptiveTree.branch pos onFalse onTrue).leafPattern ℓ₂).1 := congrArg Prod.fst heq
    simp only [AdaptiveTree.leafPattern] at h1eq h2eq
    have hrest1 :
        (if ℓ₁ 0 then onTrue.leafPattern (Fin.tail ℓ₁) else onFalse.leafPattern (Fin.tail ℓ₁)).1 =
          (if ℓ₂ 0 then onTrue.leafPattern (Fin.tail ℓ₂) else onFalse.leafPattern (Fin.tail ℓ₂)).1 := by
      have := congrArg (fun A => A.erase pos.val) h1eq
      simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
    have hrest2 :
        (if ℓ₁ 0 then onTrue.leafPattern (Fin.tail ℓ₁) else onFalse.leafPattern (Fin.tail ℓ₁)).2 =
          (if ℓ₂ 0 then onTrue.leafPattern (Fin.tail ℓ₂) else onFalse.leafPattern (Fin.tail ℓ₂)).2 := by
      rw [h0eq] at h2eq
      cases h2 : ℓ₂ 0
      · simpa [h0eq, h2] using h2eq
      · have := congrArg (fun A => A.erase pos.val) h2eq
        have hn1 : pos.val ∉ (onTrue.leafPattern (Fin.tail ℓ₁)).2 := by
          simpa [h0eq, h2] using hnot1_trues
        have hn2 : pos.val ∉ (onTrue.leafPattern (Fin.tail ℓ₂)).2 := by
          simpa [h2] using hnot2_trues
        simpa [h0eq, h2, Finset.erase_insert hn1, Finset.erase_insert hn2] using this
    have htail : Fin.tail ℓ₁ = Fin.tail ℓ₂ := by
      rw [h0eq] at hrest1 hrest2
      cases h2 : ℓ₂ 0
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrest1 hrest2
        exact leafPattern_injective onFalse hF (Prod.ext hrest1 hrest2)
      · simp only [h2, ↓reduceIte] at hrest1 hrest2
        exact leafPattern_injective onTrue hT (Prod.ext hrest1 hrest2)
    funext i
    refine Fin.cases ?_ ?_ i
    · exact h0eq
    · intro j
      exact congrFun htail j

/-- Reaching leaf `ℓ` of `T` on input `y` is equivalent to `y` lying in the
cylinder `T.leafPattern ℓ`. -/
theorem AdaptiveTree.eval_eq_iff_cylinder {m : ℕ} :
    ∀ {k : ℕ} {S : Finset ℕ} (T : AdaptiveTree m k), T.Distinct S →
      ∀ (y : Fin (2 ^ m)) (ℓ : Fin k → Bool),
        T.eval y = ℓ ↔
          ∀ j ∈ (T.leafPattern ℓ).1, y.val.testBit j = decide (j ∈ (T.leafPattern ℓ).2)
  | 0, _, .leaf, _, _, ℓ => by
    constructor
    · intro _ j hj
      simp [AdaptiveTree.leafPattern] at hj
    · intro _
      funext i
      exact Fin.elim0 i
  | _ + 1, S, .branch pos onFalse onTrue, hdist, y, ℓ => by
    obtain ⟨_, hF, hT⟩ := hdist
    have hnot :
        pos.val ∉
          (if ℓ 0 then onTrue.leafPattern (Fin.tail ℓ) else onFalse.leafPattern (Fin.tail ℓ)).1 := by
      split_ifs
      · exact (Finset.disjoint_right.mp (leafPattern_disjoint onTrue hT (Fin.tail ℓ)))
          (mem_insert_self _ _)
      · exact (Finset.disjoint_right.mp (leafPattern_disjoint onFalse hF (Fin.tail ℓ)))
          (mem_insert_self _ _)
    have hnot_trues :
        pos.val ∉
          (if ℓ 0 then onTrue.leafPattern (Fin.tail ℓ) else onFalse.leafPattern (Fin.tail ℓ)).2 := by
      intro hmem
      apply hnot
      split_ifs at hmem ⊢
      · exact leafPattern_trues_subset onTrue (Fin.tail ℓ) hmem
      · exact leafPattern_trues_subset onFalse (Fin.tail ℓ) hmem
    have hcons_iff : ∀ (b : Bool) (t : Fin _ → Bool),
        Fin.cons b t = ℓ ↔ b = ℓ 0 ∧ t = Fin.tail ℓ := by
      intro b t
      constructor
      · intro h
        refine ⟨by simpa using congrFun h 0, ?_⟩
        funext j
        simpa [Fin.tail] using congrFun h j.succ
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simpa using h0
        · intro j
          simpa [Fin.tail] using congrFun ht j
    simp only [AdaptiveTree.eval, AdaptiveTree.leafPattern]
    cases hb : y.val.testBit pos.val
    · simp only [Bool.false_eq_true, ↓reduceIte, hcons_iff]
      constructor
      · rintro ⟨h0, htail⟩ j hj
        have h0f : ℓ 0 = false := h0.symm
        simp only [h0f, Bool.false_eq_true, ↓reduceIte, mem_insert] at hj ⊢
        rcases hj with rfl | hjr
        · have hn : pos.val ∉ (onFalse.leafPattern (Fin.tail ℓ)).2 := by
            simpa [h0f] using hnot_trues
          simp [hb, hn]
        · exact (eval_eq_iff_cylinder onFalse hF y (Fin.tail ℓ)).mp htail j hjr
      · intro hall
        have hpos := hall pos.val (mem_insert_self _ _)
        have h0f : ℓ 0 = false := by
          cases hℓ0 : ℓ 0
          · rfl
          · simp [hℓ0, hb] at hpos
        refine ⟨h0f.symm, (eval_eq_iff_cylinder onFalse hF y (Fin.tail ℓ)).mpr ?_⟩
        intro j hj
        have hjn : j ≠ pos.val := by
          intro heq
          subst heq
          exact hnot (by simpa [h0f] using hj)
        have h := hall j (mem_insert_of_mem (by simpa [h0f] using hj))
        simpa [h0f] using h
    · simp only [↓reduceIte, hcons_iff]
      constructor
      · rintro ⟨h0, htail⟩ j hj
        have h0t : ℓ 0 = true := h0.symm
        simp only [h0t, ↓reduceIte, mem_insert] at hj ⊢
        rcases hj with rfl | hjr
        · simp [hb]
        · have hjn : j ≠ pos.val := by
            intro heq
            subst heq
            exact hnot (by simpa [h0t] using hjr)
          have h := (eval_eq_iff_cylinder onTrue hT y (Fin.tail ℓ)).mp htail j hjr
          simpa [hjn] using h
      · intro hall
        have hpos := hall pos.val (mem_insert_self _ _)
        have h0t : ℓ 0 = true := by
          cases hℓ0 : ℓ 0
          · have hn : pos.val ∉ (onFalse.leafPattern (Fin.tail ℓ)).2 := by
              simpa [hℓ0] using hnot_trues
            simp [hℓ0, hb, hn] at hpos
          · rfl
        refine ⟨h0t.symm, (eval_eq_iff_cylinder onTrue hT y (Fin.tail ℓ)).mpr ?_⟩
        intro j hj
        have hjn : j ≠ pos.val := by
          intro heq
          subst heq
          exact hnot (by simpa [h0t] using hj)
        have h := hall j (mem_insert_of_mem (by simpa [h0t] using hj))
        simpa [h0t, hjn] using h

/-- Each leaf probability equals the probability of its corresponding `k`-bit
cylinder. -/
theorem AdaptiveTree.leafProb_eq_cylinder_sum {m k : ℕ} (p : ℕ → ℝ)
    (T : AdaptiveTree m k) (hT : T.IsDistinct) (ℓ : Fin k → Bool) :
    T.leafProb p ℓ =
      ∑ y ∈ range (2 ^ m),
        p y * cylinderIndicator m (T.leafPattern ℓ).1 (fun j => decide (j ∈ (T.leafPattern ℓ).2)) y := by
  unfold AdaptiveTree.leafProb
  have h1 :
      (∑ y : Fin (2 ^ m), if T.eval y = ℓ then p y.val else 0) =
        ∑ y : Fin (2 ^ m),
          (fun n : ℕ => if h : n < 2 ^ m then (if T.eval ⟨n, h⟩ = ℓ then p n else 0) else 0) y.val := by
    apply Finset.sum_congr rfl
    intro y _
    simp [y.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    if h : n < 2 ^ m then (if T.eval ⟨n, h⟩ = ℓ then p n else 0) else 0)]
  apply Finset.sum_congr rfl
  intro y hy
  have hylt : y < 2 ^ m := mem_range.mp hy
  simp only [hylt, ↓reduceDIte, T.eval_eq_iff_cylinder hT ⟨y, hylt⟩ ℓ, cylinderIndicator, true_and]
  split_ifs <;> simp

/-- Under any distribution summing to `1` on `range (2 ^ m)`, the leaf
probabilities of `T` sum to `1`. -/
theorem AdaptiveTree.leafProb_sum_eq_one {m k : ℕ} (p : ℕ → ℝ)
    (hp : (∑ y ∈ range (2 ^ m), p y) = 1) (T : AdaptiveTree m k) :
    (∑ ℓ : Fin k → Bool, T.leafProb p ℓ) = 1 := by
  unfold AdaptiveTree.leafProb
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin (2 ^ m),
      (∑ ℓ : Fin k → Bool, if T.eval y = ℓ then p y.val else 0) = p y.val := by
    intro y
    rw [Finset.sum_ite_eq Finset.univ (T.eval y)]
    simp
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range p]
  exact hp

/-- Event-distinguishing characterization of TV distance: for any event `S` on
transcripts, `|P_Shor(S) - P_Unif(S)| ≤ T.leafTV (shorProb a (2 ^ m))`. -/
theorem AdaptiveTree.event_distinguish_le_leafTV {G : Type*} [Group G] [DecidableEq G]
    (a : G) {m k : ℕ} (T : AdaptiveTree m k) (S : Finset (Fin k → Bool)) :
    |∑ ℓ ∈ S, T.leafProb (shorProb a (2 ^ m)) ℓ - (S.card : ℝ) * (2 : ℝ)⁻¹ ^ k| ≤
      T.leafTV (shorProb a (2 ^ m)) := by
  let δ : (Fin k → Bool) → ℝ := fun ℓ => T.leafProb (shorProb a (2 ^ m)) ℓ - (2 : ℝ)⁻¹ ^ k
  have hsum_unif : (∑ _ℓ : Fin k → Bool, ((2 : ℝ)⁻¹ ^ k)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, inv_pow]
    push_cast
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    exact mul_inv_cancel₀ h2
  have hsum_zero : (∑ ℓ : Fin k → Bool, δ ℓ) = 0 := by
    dsimp only [δ]
    rw [Finset.sum_sub_distrib, T.leafProb_sum_eq_one (shorProb a (2 ^ m))
      (shorProb_sum_eq_one a (by positivity)), hsum_unif, sub_self]
  have hsplit : (∑ ℓ ∈ S, δ ℓ) + (∑ ℓ ∈ Sᶜ, δ ℓ) = 0 := by
    rw [Finset.sum_add_sum_compl, hsum_zero]
  have hcompl : (∑ ℓ ∈ Sᶜ, δ ℓ) = -(∑ ℓ ∈ S, δ ℓ) := by linarith
  have h2abs : 2 * |∑ ℓ ∈ S, δ ℓ| ≤ ∑ ℓ : Fin k → Bool, |δ ℓ| := by
    calc
      2 * |∑ ℓ ∈ S, δ ℓ| = |∑ ℓ ∈ S, δ ℓ| + |-(∑ ℓ ∈ S, δ ℓ)| := by rw [abs_neg]; ring
      _ = |∑ ℓ ∈ S, δ ℓ| + |∑ ℓ ∈ Sᶜ, δ ℓ| := by rw [hcompl]
      _ ≤ (∑ ℓ ∈ S, |δ ℓ|) + (∑ ℓ ∈ Sᶜ, |δ ℓ|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ ℓ : Fin k → Bool, |δ ℓ| := Finset.sum_add_sum_compl S _
  have hLHS :
      (∑ ℓ ∈ S, T.leafProb (shorProb a (2 ^ m)) ℓ) - (S.card : ℝ) * (2 : ℝ)⁻¹ ^ k =
        ∑ ℓ ∈ S, δ ℓ := by
    dsimp only [δ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hLHS]
  unfold AdaptiveTree.leafTV
  dsimp only [δ] at h2abs ⊢
  linarith

/-- Adaptive tree TV-distance bound (`scattered_fourier.py` lines 106–108):
for any distinct-query `k`-bit adaptive tree `T`, its leaf TV distance from the
uniform distribution `2^(-k)` is bounded by half the pooled discrepancy over all
`Nat.choose m k * 2 ^ k` canonical `k`-bit cylinders. -/
theorem adaptive_tree_tv_le {G : Type*} [Group G] [DecidableEq G]
    (a : G) {m k : ℕ} (T : AdaptiveTree m k) (hT : T.IsDistinct) :
    T.leafTV (shorProb a (2 ^ m)) ≤
      (1 / 2 : ℝ) * ∑ pat ∈ allPatterns m k,
        |∑ y ∈ range (2 ^ m),
          shorProb a (2 ^ m) y *
            cylinderIndicator m pat.1 (fun j => decide (j ∈ pat.2)) y -
          (2 : ℝ)⁻¹ ^ k| := by
  unfold AdaptiveTree.leafTV
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let disc : Finset ℕ × Finset ℕ → ℝ := fun pat =>
    |∑ y ∈ range (2 ^ m),
      shorProb a (2 ^ m) y *
        cylinderIndicator m pat.1 (fun j => decide (j ∈ pat.2)) y -
      (2 : ℝ)⁻¹ ^ k|
  calc
    (∑ ℓ : Fin k → Bool, |T.leafProb (shorProb a (2 ^ m)) ℓ - (2 : ℝ)⁻¹ ^ k|)
      = ∑ ℓ : Fin k → Bool, disc (T.leafPattern ℓ) := by
          apply Finset.sum_congr rfl
          intro ℓ _
          rw [T.leafProb_eq_cylinder_sum (shorProb a (2 ^ m)) hT ℓ]
    _ = ∑ pat ∈ Finset.univ.image T.leafPattern, disc pat :=
          (Finset.sum_image fun _ _ _ _ h => T.leafPattern_injective hT h).symm
    _ ≤ ∑ pat ∈ allPatterns m k, disc pat := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro pat hpat
            obtain ⟨ℓ, _, rfl⟩ := mem_image.mp hpat
            exact T.leafPattern_mem_allPatterns hT ℓ
          · intro _ _ _
            exact abs_nonneg _

/-- Pooled Fourier discrepancy bound for any distinct-query `k`-bit adaptive tree
`T`, independent of the tree itself (`scattered_fourier.py` lines 105–108). -/
theorem adaptive_tree_tv_le_pooled_fourier {G : Type*} [Group G] [DecidableEq G]
    (a : G) {m k : ℕ} (T : AdaptiveTree m k) (hT : T.IsDistinct) :
    T.leafTV (shorProb a (2 ^ m)) ≤
      (1 / 2 : ℝ) * ∑ pat ∈ allPatterns m k,
        ∑ d ∈ (range (2 ^ m)).erase 0,
          ‖cylinderFourierCoeff m pat.1 (fun j => decide (j ∈ pat.2)) d‖ *
            ‖shorCharFunc a (2 ^ m) d‖ := by
  refine (adaptive_tree_tv_le a T hT).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro pat hpat
  unfold allPatterns at hpat
  rw [mem_biUnion] at hpat
  obtain ⟨fixed, hfixed, hmap⟩ := hpat
  rw [mem_map] at hmap
  obtain ⟨trues, _, rfl⟩ := hmap
  have hsub : fixed ⊆ range m := (mem_powersetCard.mp hfixed).1
  have hcard : fixed.card = k := (mem_powersetCard.mp hfixed).2
  exact pattern_discrepancy_le a fixed hsub hcard (fun j => decide (j ∈ trues))

/-- Combining `adaptive_tree_tv_le`, `pattern_discrepancy_le`, and
`cylinder_fourier_l1_le`: if every nonzero Shor characteristic function value has
modulus at most `B`, then every distinct-query `k`-bit adaptive tree has leaf TV
distance at most `(1 / 2) * 2 ^ k * B * (3 + log 2 * (m - k) / (k + 1)) ^ (k + 1)`. -/
theorem adaptive_tree_tv_le_of_charFunc_bound {G : Type*} [Group G] [DecidableEq G]
    (a : G) {m k : ℕ} (T : AdaptiveTree m k) (hT : T.IsDistinct) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ d ∈ (range (2 ^ m)).erase 0, ‖shorCharFunc a (2 ^ m) d‖ ≤ B) :
    T.leafTV (shorProb a (2 ^ m)) ≤
      (1 / 2 : ℝ) * (2 ^ k : ℝ) * B *
        (3 + Real.log 2 * ((m - k : ℕ) : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) := by
  unfold AdaptiveTree.leafTV
  have hleaf : ∀ ℓ : Fin k → Bool,
      |T.leafProb (shorProb a (2 ^ m)) ℓ - (2 : ℝ)⁻¹ ^ k| ≤
        B * (3 + Real.log 2 * ((m - k : ℕ) : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) := by
    intro ℓ
    rw [T.leafProb_eq_cylinder_sum (shorProb a (2 ^ m)) hT ℓ]
    have hsub := T.leafPattern_subset_range ℓ
    have hcard := T.leafPattern_card hT ℓ
    let val : ℕ → Bool := fun j => decide (j ∈ (T.leafPattern ℓ).2)
    have hdisc := pattern_discrepancy_le a (T.leafPattern ℓ).1 hsub hcard val
    have hsum1 :
        (∑ d ∈ (range (2 ^ m)).erase 0,
          ‖cylinderFourierCoeff m (T.leafPattern ℓ).1 val d‖ * ‖shorCharFunc a (2 ^ m) d‖) ≤
          B * ∑ d ∈ (range (2 ^ m)).erase 0,
            ‖cylinderFourierCoeff m (T.leafPattern ℓ).1 val d‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB d hd) (norm_nonneg _)
    have hsum2 :
        (∑ d ∈ (range (2 ^ m)).erase 0, ‖cylinderFourierCoeff m (T.leafPattern ℓ).1 val d‖) ≤
          ∑ d ∈ range (2 ^ m), ‖cylinderFourierCoeff m (T.leafPattern ℓ).1 val d‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => norm_nonneg _
    have hl1 := cylinder_fourier_l1_le (T.leafPattern ℓ).1 hsub hcard val
    exact hdisc.trans (hsum1.trans (mul_le_mul_of_nonneg_left (hsum2.trans hl1) hB0))
  calc
    (1 / 2 : ℝ) * ∑ ℓ : Fin k → Bool, |T.leafProb (shorProb a (2 ^ m)) ℓ - (2 : ℝ)⁻¹ ^ k|
      ≤ (1 / 2 : ℝ) * ∑ _ℓ : Fin k → Bool,
          (B * (3 + Real.log 2 * ((m - k : ℕ) : ℝ) / ((k : ℝ) + 1)) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => hleaf ℓ) (by norm_num)
    _ = (1 / 2 : ℝ) * (2 ^ k : ℝ) * B *
          (3 + Real.log 2 * ((m - k : ℕ) : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

#print axioms shorProb_eq_sum_fiber_normSq
#print axioms shorProb_nonneg
#print axioms shor_char_func_eq
#print axioms shorProb_sum_eq_one
#print axioms norm_shorCharFunc_le_one
#print axioms dirichlet_avg_abs_le
#print axioms cylinderFourierCoeff_eq_prod
#print axioms cylinderFourierCoeff_zero
#print axioms norm_cylinderFourierCoeff_eq_run_prod
#print axioms cylinder_fourier_l1_le_run_prod
#print axioms cylinder_fourier_l1_le
#print axioms pattern_discrepancy_le
#print axioms allPatterns_card
#print axioms AdaptiveTree.leafPattern_mem_allPatterns
#print axioms AdaptiveTree.leafPattern_injective
#print axioms AdaptiveTree.eval_eq_iff_cylinder
#print axioms AdaptiveTree.event_distinguish_le_leafTV
#print axioms adaptive_tree_tv_le
#print axioms adaptive_tree_tv_le_pooled_fourier
#print axioms adaptive_tree_tv_le_of_charFunc_bound

end ShorResearch.ScatteredReadout
