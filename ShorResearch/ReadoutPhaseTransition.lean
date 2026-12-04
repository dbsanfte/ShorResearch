import ShorResearch.ScatteredReadout
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Upper bounds for scattered QFT readout

The translated Dirichlet averages control the Fourier cost of each free run.
Pairing a run with its adjacent fixed bit gives `cylinder_fourier_l1_le_paired`.
For adaptive queries, `adaptive_tree_tv_le_certified` uses a positive step function
on 64 bins. For a prescribed mask, `cylinder_chiSq_le_return_convolution` keeps both
returning frequencies on the same order lattice before applying discrete Young.
-/

namespace ShorResearch.ReadoutPhaseTransition

open Finset ShorResearch.ScatteredReadout

/-- Product of the cosine magnitudes at all unqueried bit positions. -/
noncomputable def freqCosProd (m : ℕ) (fixed : Finset ℕ) (d : ℕ) : ℝ :=
  ∏ j ∈ range m \ fixed, |Real.cos (Real.pi * d / 2 ^ (m - j))|

private theorem norm_pair (x : ℝ) :
    ‖1 + Complex.exp (-2 * (x : ℂ) * Complex.I)‖ = 2 * |Real.cos x| := by
  have h : 1 + Complex.exp (-2 * (x : ℂ) * Complex.I) =
      (2 * Complex.cos x) * Complex.exp (-(x : ℂ) * Complex.I) := by
    rw [Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
    rw [Complex.exp_zero, add_comm]
  rw [h, norm_mul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
    ← Complex.ofReal_cos, Complex.norm_real]
  norm_num

/-- The magnitude of a cylinder coefficient is independent of its assignment. -/
theorem scaled_norm_cylinderFourierCoeff {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m)
    (val : ℕ → Bool) (d : ℕ) :
    (2 : ℝ) ^ F.card * ‖cylinderFourierCoeff m F val d‖ = freqCosProd m F d := by
  rw [cylinderFourierCoeff_eq_prod F hF val d]
  let z := Complex.exp (-(2 * Real.pi * Complex.I * (d : ℂ) / ((2 ^ m : ℕ) : ℂ)))
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    convert Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * d / 2 ^ m)) using 3
    push_cast
    ring
  have hterm (j : ℕ) (hj : j ∈ range m \ F) :
      ‖1 + z ^ (2 ^ j)‖ = 2 * |Real.cos (Real.pi * d / 2 ^ (m - j))| := by
    rw [← norm_pair]
    congr 2
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    have he := Nat.sub_add_cancel (Nat.le_of_lt (mem_range.mp (mem_sdiff.mp hj).1))
    push_cast
    rw [show (2 : ℂ) ^ m = 2 ^ (m - j) * 2 ^ j by rw [← pow_add, he]]
    field_simp
  change (2 : ℝ) ^ F.card * ‖(z ^ _ * ∏ j ∈ range m \ F, (1 + z ^ (2 ^ j))) /
    ((2 ^ m : ℕ) : ℂ)‖ = _
  simp only [norm_div, norm_mul, norm_pow, hz, one_pow, one_mul, norm_prod,
    Complex.norm_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, card_sdiff_of_subset hF, card_range]
  change 2 ^ F.card * (2 ^ (m - F.card) * freqCosProd m F d / 2 ^ m) = _
  have hcard : F.card ≤ m := (card_le_card hF).trans_eq (card_range m)
  field_simp
  rw [← pow_add, Nat.add_sub_of_le hcard, mul_comm]

/-! ## Sharp Dirichlet averages -/

/-- Mean modulus of the unnormalized Dirichlet kernel on a translated dyadic grid. -/
noncomputable def dirichletAvg (t : ℕ) (θ : ℝ) : ℝ :=
  ((2 ^ t : ℕ) : ℝ)⁻¹ * ∑ h ∈ range (2 ^ t), ‖dirichletSum (2 ^ t) ((h + θ) / 2 ^ t)‖

/-- Pairing two half-angle cosecants cancels the poles of the original cosecant. -/
theorem cosecant_increment {x : ℝ} (hx : 0 < x) (hx' : x < Real.pi / 2) :
    1 / Real.sin x + 1 / Real.cos x - 2 / Real.sin (2 * x) =
      2 / (1 + Real.sin x + Real.cos x) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx'⟩
  rw [Real.sin_two_mul]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- Normalized sum on a grid of arbitrary positive size. -/
private noncomputable def gridAvg (N : ℕ) (θ : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ h ∈ range N, ‖dirichletSum N ((h + θ) / N)‖

private theorem avg_eq_grid (t : ℕ) : dirichletAvg t = gridAvg (2^t) := by
  funext θ
  simp [dirichletAvg, gridAvg]

/-- Angular frequency of the centered geometric progression. -/
noncomputable def modeAngle (N j : ℕ) : ℝ := Real.pi * ((2 * (j : ℝ) + 1) / N - 1)

private theorem mode_range {N j : ℕ} (hj : j ∈ range N) :
    -Real.pi < modeAngle N j ∧ modeAngle N j < Real.pi := by
  have h : (j : ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hj
  have hN : (0 : ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlo : 0 < (2*(j : ℝ)+1)/N := by positivity
  have hhi : (2*(j : ℝ)+1)/N < 2 := (div_lt_iff₀ hN).mpr (by linarith)
  unfold modeAngle
  constructor <;> nlinarith [mul_pos Real.pi_pos hlo, mul_lt_mul_of_pos_left hhi Real.pi_pos]

private theorem grid_norm {N h : ℕ} (hh : h ∈ range N) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ‖dirichletSum N ((h+θ)/N)‖ = Real.sin (Real.pi*θ) / Real.sin (Real.pi*((h+θ)/N)) := by
  let x := Real.pi * ((h+θ)/N)
  have hlt : (h : ℝ) + 1 ≤ N := by exact_mod_cast mem_range.mp hh
  have hN : (0 : ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (div_pos (by linarith [hθ.1, Nat.cast_nonneg (α := ℝ) h]) hN))
    (mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hN).mpr (by linarith [hθ.2])))
  let z := Complex.exp (Complex.I * (↑(2*x) : ℂ))
  have hsum : dirichletSum N ((h+θ)/N) = ∑ j ∈ range N, z^j := by
    apply sum_congr rfl
    intro j _
    dsimp only [z, x]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnorm (u : ℝ) : ‖Complex.exp (Complex.I * (↑(2*u) : ℂ)) - 1‖ = 2 * |Real.sin u| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, show 2*u/2 = u by ring, Real.norm_eq_abs, abs_mul]
    norm_num
  have hz : z^N = Complex.exp (Complex.I * (↑(2*(Real.pi*θ + h*Real.pi)) : ℂ)) := by
    dsimp only [z,x]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := mem_range.mp hh; omega)
    field_simp
    ring
  have hg := congrArg (fun w : ℂ => ‖w‖) (geom_sum_mul z N)
  change ‖(∑ j ∈ range N, z^j) * (z-1)‖ = ‖z^N-1‖ at hg
  rw [norm_mul, hz, hnorm (Real.pi*θ + h*Real.pi), Real.sin_add_nat_mul_pi, abs_mul, abs_pow] at hg
  have hsz : 0 < Real.sin (Real.pi*θ) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hθ.1) (mul_lt_of_lt_one_right Real.pi_pos hθ.2)
  rw [show ‖z-1‖ = 2*|Real.sin x| from hnorm x, abs_of_pos hx, abs_of_pos hsz] at hg
  norm_num at hg
  rw [hsum, eq_div_iff hx.ne']
  change _ * Real.sin x = _
  linarith

private theorem grid_row {N h : ℕ} (hh : h ∈ range N) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ‖dirichletSum N ((h+θ)/N)‖ =
      ∑ j ∈ range N, Real.cos ((modeAngle N j + Real.pi)*h + modeAngle N j*θ) := by
  let x := Real.pi*((h+θ)/N)
  have hlt : (h : ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hh
  have hN : (0 : ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (div_pos (by linarith [hθ.1, Nat.cast_nonneg (α := ℝ) h]) hN))
    (mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hN).mpr (by linarith [hθ.2])))
  have hterm (j : ℕ) : Real.cos ((modeAngle N j+Real.pi)*h+modeAngle N j*θ) =
      (-1 : ℝ)^h * Real.cos ((2*x)*j - ((N:ℝ)-1)*x) := by
    rw [← Real.cos_add_nat_mul_pi]
    congr 1
    dsimp [modeAngle, x]
    field_simp
    ring
  rw [sum_congr rfl (fun j _ => hterm j), ← mul_sum, grid_norm hh hθ]
  change _ / Real.sin x = _
  rw [div_eq_iff hx.ne']
  have H := Real.sin_mul_sum_cos N (2*x) (-((N:ℝ)-1)*x)
  rw [show 2*x/2 = x by ring, show ((N : ℝ)-1)*(2*x)/2 + -((N:ℝ)-1)*x = 0 by ring,
    Real.cos_zero, mul_one, show (N:ℝ)*(2*x)/2 = Real.pi*θ+h*Real.pi by dsimp [x]; field_simp; ring,
    Real.sin_add_nat_mul_pi] at H
  simp only [neg_mul, ← sub_eq_add_neg] at H
  calc
    Real.sin (Real.pi*θ) = (-1:ℝ)^h * ((-1:ℝ)^h * Real.sin (Real.pi*θ)) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    _ = _ := by rw [← H]; ring

private theorem grid_column {N j : ℕ} (hj : j ∈ range N) (θ : ℝ) :
    (∑ h ∈ range N, Real.cos ((modeAngle N j+Real.pi)*h+modeAngle N j*θ)) =
      Real.cos (modeAngle N j*(θ-1/2)) / Real.cos (modeAngle N j/2) := by
  let u := modeAngle N j
  obtain ⟨hl, hu⟩ := mode_range hj
  have hc : 0 < Real.cos (u/2) := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := mem_range.mp hj; omega)
  have he : (N:ℝ)*(u+Real.pi)/2 = Real.pi/2+j*Real.pi := by
    dsimp [u, modeAngle]; field_simp; ring
  have H := Real.sin_mul_sum_cos N (u+Real.pi) (u*θ)
  rw [show (u+Real.pi)/2 = u/2 + Real.pi/2 by ring, Real.sin_add_pi_div_two, he,
    Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one,
    show ((N:ℝ)-1)*(u+Real.pi)/2+u*θ = u*(θ-1/2)+j*Real.pi by linarith only [he],
    Real.cos_add_nat_mul_pi, ← mul_assoc, ← mul_pow] at H
  norm_num at H
  exact (eq_div_iff hc.ne').mpr (by simpa only [mul_comm (Real.cos (u/2))] using H)

/-- Centered cosine expansion of the translated Dirichlet grid on its fundamental interval. -/
theorem dirichlet_avg_cosine_series (t : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    dirichletAvg t θ = ((2 ^ t : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (2 ^ t),
      Real.cos (modeAngle (2 ^ t) j * (θ - 1 / 2)) / Real.cos (modeAngle (2 ^ t) j / 2) := by
  let N := 2^t
  let f (x : ℝ) := (N:ℝ)⁻¹ * ∑ j ∈ range N,
    Real.cos (modeAngle N j*(x-1/2)) / Real.cos (modeAngle N j/2)
  have he : Set.EqOn (gridAvg N) f (Set.Ioo 0 1) := by
    intro x hx
    unfold gridAvg f
    congr 1
    rw [sum_congr rfl (fun h hh => grid_row hh hx), sum_comm]
    exact sum_congr rfl fun j hj => grid_column hj x
  have hc : Continuous (gridAvg N) := by unfold gridAvg dirichletSum; fun_prop
  have hf : Continuous f := by dsimp [f]; fun_prop
  rw [avg_eq_grid]
  exact he.closure hc hf (by rwa [closure_Ioo zero_ne_one])

/-- Concavity of the centered cosine expansion on a full grid interval. -/
theorem dirichlet_avg_concave (t : ℕ) : ConcaveOn ℝ (Set.Icc 0 1) (dirichletAvg t) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Icc (0:ℝ) 1) hx hy ha hb hab
  simp only [smul_eq_mul] at hz ⊢
  rw [dirichlet_avg_cosine_series t hx, dirichlet_avg_cosine_series t hy, dirichlet_avg_cosine_series t hz]
  simp only [← mul_assoc]
  rw [mul_comm a ((↑(2^t : ℕ):ℝ)⁻¹), mul_comm b ((↑(2^t : ℕ):ℝ)⁻¹), mul_assoc, mul_assoc,
    ← mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro j hj
  let u := modeAngle (2^t) j
  obtain ⟨hl,hu⟩ := mode_range hj
  change -Real.pi < u at hl
  change u < Real.pi at hu
  have hh (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) : u*(v-1/2) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    have H := abs_mul u (v-1/2)
    have h₁ : |u| ≤ Real.pi := abs_le.mpr ⟨hl.le,hu.le⟩
    have h₂ : |v-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
    exact abs_le.mp (H.trans_le (by simpa [div_eq_mul_inv] using mul_le_mul h₁ h₂ (abs_nonneg _) Real.pi_pos.le))
  have H := strictConcaveOn_cos_Icc.concaveOn.2 (hh x hx) (hh y hy) ha hb hab
  simp only [smul_eq_mul] at H
  change a*(_/Real.cos (u/2))+b*(_/Real.cos (u/2)) ≤ _/Real.cos (u/2)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩)
  convert H using 2
  linear_combination (u/2)*hab

private theorem kernel_periodic (n : ℕ) : Function.Periodic (dirichletSum n) 1 := by
  intro x
  apply sum_congr rfl
  intro j _
  have he : 2 * (Real.pi : ℂ) * Complex.I * (j : ℝ) * (↑(x+1) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (j : ℝ) * x + j * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private theorem avg_periodic (t : ℕ) : Function.Periodic (dirichletAvg t) 1 := by
  rw [avg_eq_grid]
  let N := 2^t
  have hn : (N : ℝ) ≠ 0 := by dsimp [N]; positivity
  intro θ
  unfold gridAvg
  congr 1
  let f (i : ℕ) := ‖dirichletSum N ((i+θ)/N)‖
  change (∑ i ∈ range N, ‖dirichletSum N ((i+(θ+1))/N)‖) = ∑ i ∈ range N, f i
  have hlast : f N = f 0 := by
    dsimp [f]
    rw [show ((N:ℝ)+θ)/N = θ/N + 1 by field_simp; ring, kernel_periodic N, Nat.cast_zero, zero_add]
  have H := sum_range_succ' f N
  rw [sum_range_succ, hlast] at H
  calc
    _ = ∑ i ∈ range N, f (i+1) := by
      apply sum_congr rfl; intro i _
      dsimp [f]; push_cast; ring_nf
    _ = _ := by linarith

/-- Reflection symmetry of the Dirichlet average about the half-integer. -/
theorem dirichlet_avg_symm (t : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    dirichletAvg t (1 - θ) = dirichletAvg t θ := by
  rw [dirichlet_avg_cosine_series t ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
    dirichlet_avg_cosine_series t hθ]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show 1-θ-1/2 = -(θ-1/2) by ring, mul_neg, Real.cos_neg]

/-- The translated grid attains its maximum at a half-integer. -/
theorem dirichlet_avg_le_midpoint (t : ℕ) (θ : ℝ) :
    dirichletAvg t θ ≤ dirichletAvg t (1 / 2) := by
  have he := (avg_periodic t).sub_int_mul_eq (x := θ) ⌊θ⌋
  rw [mul_one, ← Int.fract] at he
  rw [← he, dirichlet_avg_cosine_series t ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    dirichlet_avg_cosine_series t (show (1/2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro j hj
  obtain ⟨hl, hu⟩ := mode_range hj
  simp only [sub_self, mul_zero, Real.cos_zero]
  exact div_le_div_of_nonneg_right (Real.cos_le_one _)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)

private theorem paired_quarter (t : ℕ) (θ : ℝ) :
    (dirichletAvg t θ + dirichletAvg t (θ+1/2))/2 ≤ dirichletAvg t (1/4) := by
  let f (x : ℝ) := (dirichletAvg t x + dirichletAvg t (x+1/2))/2
  have hp : Function.Periodic f (1/2) := by
    intro x
    dsimp [f]
    rw [show x+1/2+1/2 = x+1 by ring, avg_periodic]
    ring
  let x := θ - (⌊2*θ⌋:ℤ)*(1/2 : ℝ)
  have hx : 0 ≤ x ∧ x ≤ 1/2 := by
    dsimp [x]
    constructor <;> linarith [Int.floor_le (2*θ), Int.lt_floor_add_one (2*θ)]
  change f θ ≤ _
  rw [← hp.sub_int_mul_eq (x := θ) ⌊2*θ⌋]
  change (dirichletAvg t x + dirichletAvg t (x+1/2))/2 ≤ _
  rw [dirichlet_avg_cosine_series t ⟨hx.1, by linarith [hx.2]⟩,
    dirichlet_avg_cosine_series t ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    dirichlet_avg_cosine_series t (show (1/4 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num),
    ← mul_add, mul_div_assoc, ← sum_add_distrib, sum_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro j hj
  let u := modeAngle (2^t) j
  change (Real.cos (u*(x-1/2))/Real.cos (u/2) +
    Real.cos (u*(x+1/2-1/2))/Real.cos (u/2))/2 ≤ Real.cos (u*(1/4-1/2))/Real.cos (u/2)
  obtain ⟨hl, hu⟩ := mode_range hj
  change -Real.pi < u at hl
  change u < Real.pi at hu
  have hcos : 0 ≤ Real.cos (u/4) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hd : 0 < Real.cos (u/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [← add_div, Real.cos_add_cos,
    show (u*(x-1/2)-u*(x+1/2-1/2))/2 = -(u/4) by ring,
    show u*(1/4-1/2) = -(u/4) by ring, Real.cos_neg]
  field_simp
  exact mul_le_of_le_one_left hcos (Real.cos_le_one _)

private theorem sum_parity (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (2*N), f j) = ∑ j ∈ range N, (f (2*j)+f (2*j+1)) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

private theorem quarter_doubling (t : ℕ) :
    dirichletAvg t (1/4) = dirichletAvg (t+1) (1/2) / Real.sqrt 2 := by
  let N := 2^t
  have hN : (0:ℝ) < N := by dsimp [N]; positivity
  have hroot := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs := dirichlet_avg_symm t (show (1/4:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  norm_num only [show (1-1/4:ℝ)=3/4 by norm_num] at hs
  have hrow (i : ℕ) (hi : i ∈ range N) (e : ℕ) (he : e ≤ 1) :
      ‖dirichletSum (2*N) (((2*i+e:ℕ)+(1/2:ℝ))/(2*N))‖ =
      Real.sqrt 2 * ‖dirichletSum N ((i+(2*(e:ℝ)+1)/4)/N)‖ := by
    have hj : 2*i+e ∈ range (2*N) := mem_range.mpr (by have := mem_range.mp hi; omega)
    have hsθ : (2*(e:ℝ)+1)/4 ∈ Set.Ioo (0:ℝ) 1 := by interval_cases e <;> constructor <;> norm_num
    have hθ : (1/2:ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
    have hbig := grid_norm hj hθ
    push_cast at hbig
    push_cast
    rw [hbig, grid_norm hi hsθ]
    rw [show (2*(i:ℝ)+e+1/2)/(2*N) = (i+(2*(e:ℝ)+1)/4)/N by ring,
      show Real.pi*(1/2) = Real.pi/2 by ring, Real.sin_pi_div_two]
    have hangle : Real.sin (Real.pi*((2*(e:ℝ)+1)/4)) = Real.sqrt 2 / 2 := by
      interval_cases e
      · convert Real.sin_pi_div_four using 2; push_cast; ring
      · rw [show Real.pi*((2*(↑(1:ℕ):ℝ)+1)/4) = Real.pi - Real.pi/4 by push_cast; ring,
          Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [hangle, ← mul_div_assoc (Real.sqrt 2) (Real.sqrt 2/2), show Real.sqrt 2 * (Real.sqrt 2/2) = 1 by nlinarith]
  have hb : gridAvg (2*N) (1/2) =
      Real.sqrt 2 / 2 * (gridAvg N (1/4) + gridAvg N (3/4)) := by
    unfold gridAvg
    push_cast
    rw [sum_parity]
    have hh (i : ℕ) (hi : i ∈ range N) := And.intro (hrow i hi 0 (by decide)) (hrow i hi 1 (by decide))
    simp only [Nat.add_zero, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one] at hh
    -- Both residue classes have the same sine numerator.
    have hsums : (∑ i ∈ range N,
        (‖dirichletSum (2*N) ((↑(2*i:ℕ)+1/2)/(2*N))‖ +
         ‖dirichletSum (2*N) ((↑(2*i+1:ℕ)+1/2)/(2*N))‖)) =
        Real.sqrt 2 * ∑ i ∈ range N,
          (‖dirichletSum N ((i+1/4)/N)‖ + ‖dirichletSum N ((i+3/4)/N)‖) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      obtain ⟨h₀, h₁⟩ := hh i hi
      rw [mul_add, h₀]
      convert congrArg (fun z => Real.sqrt 2 * ‖dirichletSum N ((i+1/4)/N)‖ + z) h₁ using 1
      norm_num
    rw [hsums, sum_add_distrib, mul_inv_rev]; ring
  simp only [avg_eq_grid] at hs ⊢
  change gridAvg N (3/4) = gridAvg N (1/4) at hs
  rw [pow_succ']
  change gridAvg N (1/4) = gridAvg (2*N) (1/2) / _
  rw [hb, hs]
  field_simp
  ring

/-- Increment of the midpoint Dirichlet average on doubling the grid. -/
theorem dirichlet_avg_increment (t : ℕ) :
    dirichletAvg (t + 1) (1 / 2) - dirichletAvg t (1 / 2) =
      (2 ^ t : ℝ)⁻¹ * ∑ h ∈ range (2 ^ t),
        1 / (1 + Real.sin (Real.pi * (h + 1 / 2) / (2 * 2 ^ t)) + Real.cos (Real.pi * (h + 1 / 2) / (2 * 2 ^ t))) := by
  let N := 2^t
  have hn : (0 : ℝ) < N := by dsimp [N]; positivity
  let x (h : ℕ) := Real.pi*(h+1/2)/(2*N)
  let g (z : ℝ) := 1 / (1+Real.sin z+Real.cos z)
  let f (n h : ℕ) := ‖dirichletSum n ((h+1/2)/n)‖
  have hf {n h : ℕ} (hh : h ∈ range n) :
      f n h = 1 / Real.sin (Real.pi*((h+1/2)/n)) := by
    dsimp only [f]
    rw [grid_norm hh (show (1/2:ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num),
      show Real.pi*(1/2) = Real.pi/2 by ring, Real.sin_pi_div_two]
  have hpair (h : ℕ) (hh : h ∈ range N) :
      f (N+N) h + f (N+N) (N+h) = 2 * f N h + 2*g (x h) := by
    have hlt : (h:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hh
    have hpos : 0 < x h := by dsimp [x]; positivity
    have hxlt : x h < Real.pi/2 := by
      dsimp [x]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hlt Real.pi_pos.le, Real.pi_pos]
    have H := cosecant_increment hpos hxlt
    rw [hf (mem_range.mpr (by have := mem_range.mp hh; omega)),
      hf (mem_range.mpr (by have := mem_range.mp hh; omega)), hf hh]
    push_cast
    rw [show Real.pi*((h+1/2)/((N:ℝ)+N)) = x h by dsimp [x]; ring,
      show Real.pi*(((N:ℝ)+h+1/2)/(N+N)) = x h + Real.pi/2 by dsimp [x]; field_simp; ring,
      Real.sin_add_pi_div_two, show Real.pi*((h+1/2)/N) = 2*x h by dsimp [x]; ring]
    dsimp [g]
    linear_combination H
  simp only [avg_eq_grid]
  rw [show 2^(t+1) = N+N by dsimp [N]; rw [pow_succ, mul_two]]
  change (↑(N+N : ℕ) : ℝ)⁻¹ * (∑ h ∈ range (N+N), f (N+N) h) -
    (N:ℝ)⁻¹ * (∑ h ∈ range N, f N h) = _
  rw [sum_range_add, ← sum_add_distrib, sum_congr rfl hpair, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hn' : (N:ℝ) = 2^t := by simp [N]
  change _ = (2^t:ℝ)⁻¹ * ∑ h ∈ range N, g (Real.pi*(h+1/2)/(2*2^t))
  rw [← hn']
  push_cast
  dsimp only [x]
  field_simp
  ring

/-- Primitive of the positive reciprocal trigonometric weight on the first quadrant. -/
private noncomputable def primitive (x : ℝ) : ℝ :=
  Real.log (Real.cos (x/2) + Real.sin (x/2)) - Real.log (Real.cos (x/2))

/-- Reciprocal weight averaged in the midpoint increment. -/
private noncomputable def incrementWeight (x : ℝ) : ℝ := 1 / (1 + Real.sin x + Real.cos x)

private theorem quadrant_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi/2)) :
    0 ≤ Real.sin x ∧ 0 ≤ Real.cos x :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, Real.pi_pos]),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩⟩

private theorem primitive_deriv {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi/2)) :
    HasDerivAt primitive (incrementWeight x) x := by
  have hc : 0 < Real.cos (x/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
  have hs : 0 ≤ Real.sin (x/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  have hhalf := (hasDerivAt_id x).div_const 2
  have hcos := hhalf.cos
  have hsin := hhalf.sin
  have hd := ((hcos.add hsin).log (by dsimp; positivity)).sub (hcos.log (by simpa using hc.ne'))
  convert hd using 1
  · rfl
  dsimp [incrementWeight]
  have h := Real.sin_sq_add_cos_sq (x/2)
  have h₁ := Real.sin_two_mul (x/2)
  have h₂ := Real.cos_two_mul (x/2)
  rw [show 2*(x/2) = x by ring] at h₁ h₂
  obtain ⟨hx₁,hx₂⟩ := quadrant_nonneg hx
  field_simp
  rw [h₁,h₂]
  linear_combination -2 * Real.cos (x/2) * (Real.sin (x/2) + Real.cos (x/2)) * h

private theorem midpoint_weights {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi/2))
    (hy : y ∈ Set.Icc (0 : ℝ) (Real.pi/2)) :
    2*incrementWeight ((x+y)/2) ≤ incrementWeight x + incrementWeight y := by
  obtain ⟨hsx,hcx⟩ := quadrant_nonneg hx
  obtain ⟨hsy,hcy⟩ := quadrant_nonneg hy
  obtain ⟨hsm,hcm⟩ := quadrant_nonneg (x := (x+y)/2)
    ⟨by linarith [hx.1,hy.1], by linarith [hx.2,hy.2]⟩
  let A := 1+Real.sin x+Real.cos x
  let B := 1+Real.sin y+Real.cos y
  let M := 1+Real.sin ((x+y)/2)+Real.cos ((x+y)/2)
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < B := by dsimp [B]; positivity
  have hm : 0 < M := by dsimp [M]; positivity
  have hs : A+B ≤ 2*M := by
    dsimp only [A,B,M]
    linarith [Real.sin_add_sin x y, Real.cos_add_cos x y,
      mul_le_mul_of_nonneg_left (Real.cos_le_one ((x-y)/2)) hsm,
      mul_le_mul_of_nonneg_left (Real.cos_le_one ((x-y)/2)) hcm]
  change 2*(1/M) ≤ 1/A + 1/B
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ A+B by positivity), sq_nonneg (A-B)]

private theorem midpoint_primitive {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi/2) :
    (b-a)*incrementWeight ((a+b)/2) ≤ primitive b - primitive a := by
  let m := (a+b)/2
  let r := (b-a)/2
  let f (s : ℝ) := primitive (m+s) - primitive (m-s) - (2*incrementWeight m)*s
  let df (s : ℝ) := incrementWeight (m+s) + incrementWeight (m-s) - 2*incrementWeight m
  have hmem (s : ℝ) (hs : s ∈ Set.Icc 0 r) :
      m+s ∈ Set.Icc 0 (Real.pi/2) ∧ m-s ∈ Set.Icc 0 (Real.pi/2) := by
    dsimp only [Set.mem_Icc, m,r] at *
    constructor <;> constructor <;> linarith [hs.1,hs.2]
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 r) : HasDerivAt f (df s) s := by
    obtain ⟨hl,hu⟩ := hmem s hs
    have h₁ := (primitive_deriv hl).comp s ((hasDerivAt_id s).const_add m)
    have h₂ := (primitive_deriv hu).comp s ((hasDerivAt_id s).const_sub m)
    convert (h₁.sub h₂).sub ((hasDerivAt_id s).const_mul (2*incrementWeight m)) using 1
    · rfl
    dsimp [df]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 r) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc _ _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) (by
      intro s hs
      obtain ⟨h₁,h₂⟩ := hmem s (interior_subset hs)
      have h := midpoint_weights h₁ h₂
      rw [show (m+s+(m-s))/2 = m by ring] at h
      dsimp only [df]; linarith)
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have h := hmono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
  dsimp [f] at h
  rw [add_zero, sub_zero, show m+r = b by dsimp [m,r]; ring,
    show m-r = a by dsimp [m,r]; ring] at h
  dsimp [m,r] at h
  linarith

private theorem increment_bound (t : ℕ) :
    dirichletAvg (t+1) (1/2) - dirichletAvg t (1/2) ≤ 2*Real.log 2 / Real.pi := by
  rw [dirichlet_avg_increment]
  let N := 2^t
  let δ := Real.pi/(2*2^t)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN : (N:ℝ)*δ = Real.pi/2 := by dsimp [N,δ]; push_cast; field_simp
  have hrow (i : ℕ) (hi : i ∈ range N) :
      δ * incrementWeight (Real.pi*(i+1/2)/(2*2^t)) ≤
        primitive (((i+1 : ℕ):ℝ)*δ) - primitive (i*δ) := by
    have hle : ((i+1 : ℕ):ℝ) ≤ N := by exact_mod_cast mem_range.mp hi
    have h := midpoint_primitive (a := i*δ) (b := ((i+1 : ℕ):ℝ)*δ) (by positivity)
      (by push_cast; linarith) ((mul_le_mul_of_nonneg_right hle hδ.le).trans_eq hN)
    push_cast at h ⊢
    rw [show (↑i + 1) * δ - ↑i * δ = δ by ring] at h
    convert h using 3
    dsimp [δ]
    ring
  have H := sum_le_sum hrow
  rw [← mul_sum, sum_range_sub (fun i : ℕ => primitive (i*δ)), hN] at H
  have hs : 0 < Real.sqrt 2 := by positivity
  have hlog : primitive (Real.pi/2) = Real.log 2 := by
    rw [primitive, show Real.pi/2/2 = Real.pi/4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four,
      ← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp; norm_num
  rw [Nat.cast_zero, zero_mul, hlog, show primitive 0 = 0 by simp [primitive], sub_zero] at H
  change (2^t : ℝ)⁻¹ * (∑ h ∈ range N, incrementWeight (Real.pi*(h+1/2)/(2*2^t))) ≤ _
  dsimp only [δ] at H
  calc
    _ = (2/Real.pi) * (Real.pi/(2*2^t) * ∑ h ∈ range N,
      incrementWeight (Real.pi*(h+1/2)/(2*2^t))) := by rw [← mul_assoc]; congr 1; field_simp
    _ ≤ _ := by convert mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 2/Real.pi) using 1; ring

private theorem midpoint_growth (t n : ℕ) :
    dirichletAvg (n+t) (1/2) ≤ dirichletAvg n (1/2) + (2*Real.log 2/Real.pi)*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith [increment_bound (n+t)]

private theorem avg_zero (θ : ℝ) : dirichletAvg 0 θ = 1 := by simp [dirichletAvg, dirichletSum]

/-- Sharp elementary uniform single-run bound with logarithmic slope. -/
theorem dirichlet_avg_abs_le_sharp (t : ℕ) (θ : ℝ) :
    dirichletAvg t θ ≤ 1 + (2 * Real.log 2 / Real.pi) * (t : ℝ) := by
  exact (dirichlet_avg_le_midpoint t θ).trans (by simpa [avg_zero] using midpoint_growth t 0)

/-- Pairing one fixed frequency bit attains its maximum at a quarter shift. -/
theorem dirichlet_avg_paired_max (t : ℕ) (θ : ℝ) :
    (dirichletAvg t θ + dirichletAvg t (θ + 1 / 2)) / 2 ≤ dirichletAvg t (1 / 4) ∧
      dirichletAvg t (1 / 4) = dirichletAvg (t + 1) (1 / 2) / Real.sqrt 2 :=
  ⟨paired_quarter t θ, quarter_doubling t⟩

/-- Uniform paired-bit bound with the improved slope for free runs below fixed positions. -/
theorem dirichlet_avg_paired_le (t : ℕ) (θ : ℝ) :
    (dirichletAvg t θ + dirichletAvg t (θ + 1 / 2)) / 2 ≤ 1 + (Real.sqrt 2 * Real.log 2 / Real.pi) * t := by
  refine (paired_quarter t θ).trans ?_
  rw [quarter_doubling, div_le_iff₀ (by positivity)]
  have h₀ := quarter_doubling 0
  rw [avg_zero, eq_div_iff (by positivity), one_mul] at h₀
  have H := midpoint_growth t 1
  rw [Nat.add_comm, ← h₀] at H
  refine H.trans_eq ?_
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  field_simp
  linear_combination -(Real.log 2 * t)*hs

/-! ## Pairing free runs with the preceding frequency digit -/

private theorem norm_kernel_double (N : ℕ) (x : ℝ) :
    ‖dirichletSum (2*N) x‖ = 2*|Real.cos (Real.pi*N*x)| * ‖dirichletSum N x‖ := by
  let z := Complex.exp (2*(Real.pi : ℂ)*Complex.I*x)
  have he (n : ℕ) : dirichletSum n x = ∑ j ∈ range n, z^j := by
    apply sum_congr rfl; intro j _
    dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz : ‖1+z^N‖ = 2*|Real.cos (Real.pi*N*x)| := by
    have h := norm_pair (-(Real.pi*N*x))
    rw [Real.cos_neg] at h
    convert h using 3
    dsimp only [z]
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [he, he, two_mul, sum_range_add]
  simp_rw [pow_add, ← mul_sum]
  rw [← one_add_mul, norm_mul, hz]

private theorem avg_step (n : ℕ) (θ : ℝ) :
    dirichletAvg (n+1) θ =
      |Real.cos (Real.pi*θ/2)| * dirichletAvg n (θ/2) +
      |Real.sin (Real.pi*θ/2)| * dirichletAvg n ((θ+1)/2) := by
  let N := 2^n
  let f (e : ℕ) (i : ℕ) := ‖dirichletSum N ((i+(θ+e)/2)/N)‖
  have hn : (N : ℝ) ≠ 0 := by dsimp [N]; positivity
  have step (i e : ℕ) :
      ‖dirichletSum (2*N) ((↑(2*i+e : ℕ)+θ)/(2*N))‖ =
        2 * |Real.cos (Real.pi*(θ+e)/2)| * f e i := by
    rw [norm_kernel_double]
    push_cast
    rw [show Real.pi*N*((2*i+e+θ)/(2*N)) = Real.pi*(θ+e)/2+i*Real.pi by field_simp; ring,
      Real.cos_add_nat_mul_pi, abs_mul, abs_pow]
    dsimp only [f]
    rw [show ((2*(i:ℝ)+e+θ)/(2*N)) = ((i+(θ+e)/2)/N) by ring]
    norm_num
  simp only [avg_eq_grid, pow_succ']
  change gridAvg (2*N) θ = _ * gridAvg N (θ/2) + _ * gridAvg N ((θ+1)/2)
  unfold gridAvg
  push_cast
  rw [sum_parity]
  have hstep (i : ℕ) := And.intro (step i 0) (step i 1)
  simp only [Nat.cast_zero, Nat.cast_one, add_zero] at hstep
  have hs : Real.pi*(θ+1)/2 = Real.pi*θ/2 + Real.pi/2 := by ring
  simp only [hs, Real.cos_add_pi_div_two, abs_neg] at hstep
  rw [sum_congr rfl (fun i _ => congrArg₂ (·+·) (hstep i).1 (hstep i).2),
    sum_add_distrib, ← mul_sum, ← mul_sum]
  dsimp only [f]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, mul_inv_rev]
  ring

private theorem avg_at_integer (t : ℕ) : dirichletAvg t 0 = 1 := by
  induction t with
  | zero => exact avg_zero _
  | succ n ih => simp [avg_step n, ih]

/-- Weight for a single frequency digit, including the normalization of a fixed bit. -/
private noncomputable def digitWeight (b : Bool) (x : ℝ) : ℝ :=
  if b then 1/2 else |Real.cos (Real.pi*x/2)|

/-- Product of digit weights along one frequency word. -/
private noncomputable def wordWeight : List Bool → ℝ → ℝ
  | [], _ => 1
  | b::bs, x => digitWeight b x * wordWeight bs (x/2)

/-- Sum over the dyadic grid for the given word of fixed and free bits. -/
private noncomputable def wordMass (w : List Bool) (θ : ℝ) : ℝ :=
  ∑ d ∈ range (2^w.length), wordWeight w (d+θ)

private theorem word_step (b : Bool) (w : List Bool) (θ : ℝ) :
    wordMass (b::w) θ = digitWeight b θ * wordMass w (θ/2) +
      digitWeight b (θ+1) * wordMass w ((θ+1)/2) := by
  simp only [wordMass, List.length_cons, pow_succ', sum_parity, wordWeight, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he (e : ℕ) : digitWeight b ((2*i : ℝ)+e+θ) = digitWeight b (θ+e) := by
    unfold digitWeight
    rw [show Real.pi*(2*i+e+θ)/2 = Real.pi*(θ+e)/2+i*Real.pi by ring,
      Real.cos_add_nat_mul_pi, abs_mul, abs_pow]
    norm_num
  have h₀ := he 0
  have h₁ := he 1
  push_cast at *
  simp only [add_zero] at h₀
  rw [h₀,h₁, show (2*(i:ℝ)+θ)/2 = i+θ/2 by ring,
    show (2*(i:ℝ)+1+θ)/2 = i+(θ+1)/2 by ring]

/-- Slope of the linear bound on a paired run. -/
private noncomputable def pairedSlope : ℝ := Real.sqrt 2 * Real.log 2 / Real.pi

private theorem slope_nonneg : 0 ≤ pairedSlope := by
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold pairedSlope; positivity

private theorem run_bounds (w : List Bool) :
    ∃ t : ℕ, ∃ L : List ℕ, L.length = w.count true ∧ t + L.sum + L.length = w.length ∧
      ∀ θ, wordMass w θ ≤ dirichletAvg t θ * (L.map (fun n : ℕ => 1+pairedSlope*n)).prod := by
  induction w with
  | nil => exact ⟨0, [], by simp, by simp, by simp [wordMass,wordWeight,avg_zero]⟩
  | cons b w ih =>
    obtain ⟨t,L,hl,hs,h⟩ := ih
    let C := (L.map (fun n : ℕ => 1+pairedSlope*n)).prod
    have hC : 0 ≤ C := List.prod_nonneg fun x hx => by
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
      have := slope_nonneg
      positivity
    cases b with
    | false =>
      refine ⟨t+1,L,by simpa using hl, by simp only [List.length_cons]; omega, ?_⟩
      intro θ
      rw [word_step, avg_step, add_mul]
      simp only [digitWeight, Bool.false_eq_true, ↓reduceIte,
        show Real.pi*(θ+1)/2 = Real.pi*θ/2+Real.pi/2 by ring, Real.cos_add_pi_div_two, abs_neg,
        mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))
    | true =>
      refine ⟨0,t::L,by simp [hl], by simp only [List.length_cons,List.sum_cons]; omega, ?_⟩
      intro θ
      rw [word_step, avg_zero, one_mul, List.map_cons, List.prod_cons]
      change (1/2) * wordMass w (θ/2) + (1/2)*wordMass w ((θ+1)/2) ≤ (1+pairedSlope*t)*C
      have hp := dirichlet_avg_paired_le t (θ/2)
      rw [show θ/2+1/2 = (θ+1)/2 by ring] at hp
      have H := mul_le_mul_of_nonneg_right hp hC
      change ((dirichletAvg t (θ/2) + dirichletAvg t ((θ+1)/2))/2)*C ≤ (1+pairedSlope*t)*C at H
      linarith [h (θ/2), h ((θ+1)/2)]

/-- Mask positions ordered from the most significant output bit downwards. -/
private def maskWord (F : Finset ℕ) : ℕ → List Bool
  | 0 => []
  | m+1 => decide (m ∈ F) :: maskWord F m

private theorem mask_length (F : Finset ℕ) (m : ℕ) : (maskWord F m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [maskWord, ih]

private theorem mask_count (F : Finset ℕ) (m : ℕ) :
    (maskWord F m).count true = ((range m).filter (· ∈ F)).card := by
  induction m with
  | zero => simp [maskWord]
  | succ m ih =>
    by_cases hm : m ∈ F <;> simp [maskWord, range_add_one, filter_insert, hm, ih]

private theorem word_as_prod (m : ℕ) (F : Finset ℕ) (x : ℝ) :
    wordWeight (maskWord F m) x = ∏ j ∈ range m,
      if j ∈ F then 1/2 else |Real.cos (Real.pi*x/2^(m-j))| := by
  induction m generalizing x with
  | zero => simp [maskWord,wordWeight]
  | succ m ih =>
    rw [maskWord, wordWeight, ih, prod_range_succ]
    simp only [digitWeight, decide_eq_true_eq, Nat.add_sub_cancel_left, pow_one]
    rw [mul_comm]
    congr 1
    apply prod_congr rfl
    intro j hj
    have he : m+1-j = (m-j)+1 := by have := mem_range.mp hj; omega
    rw [he, pow_succ, show Real.pi*(x/2)/2^(m-j) = Real.pi*x/(2^(m-j)*2) by ring]

private theorem word_as_norm (m : ℕ) (F : Finset ℕ) (hF : F ⊆ range m) (val : ℕ → Bool) (d : ℕ) :
    wordWeight (maskWord F m) d = ‖cylinderFourierCoeff m F val d‖ := by
  rw [word_as_prod, ← prod_sdiff hF]
  have he : (∏ j ∈ range m \ F, if j ∈ F then (1/2 : ℝ) else
        |Real.cos (Real.pi*(d:ℝ)/2^(m-j))|) = freqCosProd m F d := by
    apply prod_congr rfl
    intro j hj
    rw [ite_eq_right (mem_sdiff.mp hj).2]
  rw [he]
  simp +contextual only [ite_true, prod_const]
  rw [← scaled_norm_cylinderFourierCoeff F hF val d, one_div, inv_pow]
  field_simp

private theorem list_amgm (L : List ℝ) (hl : 0 < L.length) (hpos : ∀ x ∈ L, 0 ≤ x) :
    L.prod ≤ (L.sum / L.length)^L.length := by
  let f (i : Fin L.length) := L.get i
  have he : List.ofFn f = L := List.ofFn_get L
  have hp : (∏ i, f i) = L.prod := by rw [← List.prod_ofFn, he]
  have hs : (∑ i, f i) = L.sum := by rw [← List.sum_ofFn, he]
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin L.length => 1) f
    (by intros; norm_num) (by simpa using hl) (fun i _ => hpos _ (List.get_mem ..))
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, hp, hs] at h
  have hn : (0:ℝ) < L.length := by exact_mod_cast hl
  have H := pow_le_pow_left₀ (Real.rpow_nonneg (List.prod_nonneg hpos) _) h L.length
  rwa [← Real.rpow_mul_natCast (List.prod_nonneg hpos), inv_mul_cancel₀ hn.ne', Real.rpow_one] at H

/-- Paired-run Fourier norm bound for every prescribed set of queried bits. -/
theorem cylinder_fourier_l1_le_paired {m k : ℕ} (F : Finset ℕ) (hF : F ⊆ range m)
    (hk : F.card = k) (val : ℕ → Bool) :
    (∑ d ∈ range (2 ^ m), ‖cylinderFourierCoeff m F val d‖) ≤
      (1 + (Real.sqrt 2 * Real.log 2 / Real.pi) * ((m - k : ℕ) : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) := by
  obtain ⟨t,L,hl,hs,h⟩ := run_bounds (maskWord F m)
  rw [mask_length] at hs
  rw [mask_count, filter_mem_eq_inter, inter_eq_right.mpr hF, hk] at hl
  have hm := h 0
  simp only [wordMass, mask_length, add_zero, word_as_norm m F hF val, avg_at_integer, one_mul] at hm
  let ns := t::L
  let v (n : ℕ) := 1+pairedSlope*n
  have hlen : ns.length = k+1 := by simp [ns, hl]
  have hsum : ns.sum = m-k := by dsimp [ns]; omega
  have h₁ : (L.map v).prod ≤ (ns.map v).prod := by
    change _ ≤ v t * (L.map v).prod
    have hpos : 0 ≤ (L.map v).prod := List.prod_nonneg fun x hx => by
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
      dsimp [v]; have := slope_nonneg; positivity
    exact le_mul_of_one_le_left hpos (by dsimp [v]; linarith [mul_nonneg slope_nonneg (Nat.cast_nonneg (α := ℝ) t)])
  have h₂ := list_amgm (ns.map v) (by simp [hlen]) (by
    intro x hx
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hx
    dsimp [v]; have := slope_nonneg; positivity)
  have hv (l : List ℕ) : (l.map v).sum = (l.length:ℝ)+pairedSlope*(l.sum:ℝ) := by
    induction l with
    | nil => simp
    | cons n l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one, ih, v]; ring
  rw [hv, List.length_map, hlen, hsum, Nat.cast_succ] at h₂
  refine hm.trans (h₁.trans (h₂.trans_eq ?_))
  congr 1
  change ((k:ℝ)+1+pairedSlope*↑(m-k))/((k:ℝ)+1) = 1+pairedSlope*↑(m-k)/((k:ℝ)+1)
  field_simp

/-! ## Adaptive frequency maxima and the clipped transfer operator -/

/-- Maximum unqueried cosine product over masks of the given size, with empty maximum zero. -/
noncomputable def maxFreqCosProd (m k d : ℕ) : ℝ :=
  if h : ((range m).powersetCard k).Nonempty then
    ((range m).powersetCard k).sup' h (fun F => freqCosProd m F d)
  else 0

private theorem pattern_mem {m k : ℕ} (T : AdaptiveTree m k) (hT : T.IsDistinct)
    (ℓ : Fin k → Bool) : (T.leafPattern ℓ).1 ∈ (range m).powersetCard k := by
  obtain ⟨F, hF, hp⟩ := mem_biUnion.mp (T.leafPattern_mem_allPatterns hT ℓ)
  obtain ⟨v, _, hv⟩ := mem_map.mp hp
  exact congrArg Prod.fst hv ▸ hF

/-- All leaves are bounded using the same frequency-wise maximum over masks. -/
theorem adaptive_tree_tv_le_frequency_max {G : Type*} [Group G] [DecidableEq G] (a : G)
    {m k : ℕ} (T : AdaptiveTree m k) (hT : T.IsDistinct) (hk : k ≤ m) :
    T.leafTV (shorProb a (2 ^ m)) ≤ (1 / 2 : ℝ) * ∑ d ∈ (range (2 ^ m)).erase 0,
      maxFreqCosProd m k d * ‖shorCharFunc a (2 ^ m) d‖ := by
  have hne : ((range m).powersetCard k).Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  unfold AdaptiveTree.leafTV
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let M := ∑ d ∈ (range (2 ^ m)).erase 0, maxFreqCosProd m k d * ‖shorCharFunc a (2 ^ m) d‖
  calc
    _ ≤ ∑ _ℓ : Fin k → Bool, (M / 2 ^ k) := by
      apply sum_le_sum
      intro ℓ _
      have hmem := pattern_mem T hT ℓ
      obtain ⟨hf, hc⟩ := mem_powersetCard.mp hmem
      rw [T.leafProb_eq_cylinder_sum _ hT ℓ]
      refine (pattern_discrepancy_le a _ hf hc _).trans ?_
      rw [le_div_iff₀ (by positivity), mul_comm, mul_sum]
      apply sum_le_sum
      intro d _
      have he := scaled_norm_cylinderFourierCoeff _ hf (fun j => decide (j ∈ (T.leafPattern ℓ).2)) d
      rw [hc] at he
      rw [← mul_assoc, he]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [maxFreqCosProd, dite_eq_left hne]
      exact le_sup' (fun F => freqCosProd m F d) hmem
    _ = M := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp

private theorem prod_reflect (m : ℕ) (f : ℕ → ℝ) :
    (∏ j ∈ range m, f (m - j)) = ∏ s ∈ Icc 1 m, f s := by
  apply prod_bij' (fun j _ => m - j) (fun s _ => m - s)
  all_goals simp_all <;> omega

/-- Clipping all factors pays a uniform inverse power for the omitted bits. -/
theorem maxFreqCosProd_le_clipped {τ : ℝ} (hτ : 0 < τ) {m k : ℕ} (hk : k ≤ m) (d : ℕ) :
    maxFreqCosProd m k d ≤ τ⁻¹ ^ k * ∏ s ∈ Icc 1 m, max |Real.cos (Real.pi * d / 2 ^ s)| τ := by
  have hne : ((range m).powersetCard k).Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  rw [maxFreqCosProd, dite_eq_left hne, ← prod_reflect]
  apply sup'_le
  intro F hF
  obtain ⟨hf, hc⟩ := mem_powersetCard.mp hF
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hτ _), ← prod_sdiff hf, ← hc,
    ← prod_const]
  apply mul_le_mul
  · exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => le_max_left _ _)
  · exact prod_le_prod₀ (fun _ _ => hτ.le) (fun _ _ => le_max_right _ _)
  · exact prod_nonneg fun _ _ => hτ.le
  · exact prod_nonneg fun _ _ => (abs_nonneg _).trans (le_max_left _ _)

/-- Positive dyadic transfer operator with both trigonometric weights clipped from below. -/
noncomputable def transferOp (τ : ℝ) (v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  max |Real.cos (Real.pi * θ / 2)| τ * v (θ / 2) +
    max |Real.sin (Real.pi * θ / 2)| τ * v ((θ + 1) / 2)

private theorem abs_cos_shift {s m : ℕ} (hs : s ≤ m) (d : ℕ) :
    |Real.cos (Real.pi * (↑(2 ^ m + d : ℕ) : ℝ) / 2 ^ s)| =
      |Real.cos (Real.pi * d / 2 ^ s)| := by
  have he : (2 : ℝ) ^ m = 2 ^ (m - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
  have ha : Real.pi * (↑(2 ^ m + d : ℕ) : ℝ) / 2 ^ s =
      Real.pi * d / 2 ^ s + (↑(2 ^ (m - s) : ℕ) : ℝ) * Real.pi := by
    push_cast
    rw [he]
    field_simp
    ring
  rw [ha, Real.cos_add_nat_mul_pi, abs_mul, abs_pow]
  simp

/-- A positive super-eigenfunction bounds the sum over all binary frequency words. -/
theorem transferOp_sum_le {τ cmin cmax Λ : ℝ} {v : ℝ → ℝ} (hc : 0 < cmin)
    (hv : ∀ θ ∈ Set.Ico (0 : ℝ) 1, cmin ≤ v θ ∧ v θ ≤ cmax)
    (hΛ : 0 ≤ Λ) (hstep : ∀ θ ∈ Set.Ico (0 : ℝ) 1, transferOp τ v θ ≤ Λ * v θ)
    (m : ℕ) : (∑ d ∈ range (2 ^ m), ∏ s ∈ Icc 1 m,
      max |Real.cos (Real.pi * d / 2 ^ s)| τ) ≤ cmax / cmin * Λ ^ m := by
  let W (n d : ℕ) := ∏ s ∈ Icc 1 n, max |Real.cos (Real.pi * d / 2 ^ s)| τ
  have hW (n d : ℕ) : 0 ≤ W n d := prod_nonneg fun _ _ => (abs_nonneg _).trans (le_max_left _ _)
  have hθ {n d : ℕ} (hd : d ∈ range (2 ^ n)) : (d : ℝ) / 2 ^ n ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast mem_range.mp hd
  have H (n : ℕ) :
      (∑ d ∈ range (2 ^ n), W n d * v (d / 2 ^ n)) ≤ Λ ^ n * v 0 := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      have hshift (d : ℕ) : W n (2 ^ n + d) = W n d :=
        prod_congr rfl fun s hs => congrArg (fun x => max x τ) (abs_cos_shift (mem_Icc.mp hs).2 d)
      have hrow (d : ℕ) : W (n+1) d * v (d / 2 ^ (n+1)) +
          W (n+1) (2^n+d) * v (↑(2^n+d : ℕ) / 2 ^ (n+1)) =
          W n d * transferOp τ v (d / 2 ^ n) := by
        have hchild : (↑(2^n+d : ℕ) : ℝ) / 2 ^ (n+1) = (d / 2 ^ n + 1) / 2 := by
          push_cast
          rw [pow_succ]
          field_simp
          ring
        have hang : Real.pi * (↑(2^n+d : ℕ) : ℝ) / 2 ^ (n+1) =
            Real.pi * (d / 2 ^ n) / 2 + Real.pi / 2 := by
          rw [mul_div_assoc, hchild]
          ring
        have hw (i : ℕ) : W (n+1) i = W n i * max |Real.cos (Real.pi * i / 2^(n+1))| τ :=
          prod_Icc_succ_top (by omega) _
        rw [hw, hw, hshift, hang, Real.cos_add_pi_div_two, abs_neg, hchild]
        simp only [transferOp, pow_succ, ← div_div, mul_div_assoc]
        ring
      rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ, mul_two], sum_range_add, ← sum_add_distrib]
      simp_rw [hrow]
      calc
        _ ≤ ∑ d ∈ range (2 ^ n), W n d * (Λ * v (d / 2 ^ n)) :=
          sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hstep _ (hθ hd)) (hW n d)
        _ = Λ * ∑ d ∈ range (2 ^ n), W n d * v (d / 2 ^ n) := by
          rw [mul_sum]; apply sum_congr rfl; intros; ring
        _ ≤ _ := by simpa [pow_succ, mul_left_comm, mul_assoc, mul_comm] using
            mul_le_mul_of_nonneg_left ih hΛ
  change (∑ d ∈ range (2 ^ m), W m d) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, sum_mul]
  calc
    _ ≤ ∑ d ∈ range (2 ^ m), W m d * v (d / 2 ^ m) :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hv _ (hθ hd)).1 (hW m d)
    _ ≤ _ := (H m).trans (by rw [mul_comm cmax]; exact
      mul_le_mul_of_nonneg_left (hv 0 ⟨le_rfl, zero_lt_one⟩).2 (pow_nonneg hΛ _))

/-- A uniform characteristic-function estimate transfers to any distinct adaptive tree. -/
theorem adaptive_tree_tv_le_of_superEigen {G : Type*} [Group G] [DecidableEq G] (a : G)
    {m k : ℕ} (T : AdaptiveTree m k) (hT : T.IsDistinct) (hk : k ≤ m)
    {τ cmin cmax Λ B : ℝ} {v : ℝ → ℝ} (hτ : 0 < τ) (hc : 0 < cmin)
    (hv : ∀ θ ∈ Set.Ico (0 : ℝ) 1, cmin ≤ v θ ∧ v θ ≤ cmax)
    (hΛ : 0 ≤ Λ) (hstep : ∀ θ ∈ Set.Ico (0 : ℝ) 1, transferOp τ v θ ≤ Λ * v θ)
    (hB0 : 0 ≤ B) (hB : ∀ d ∈ (range (2 ^ m)).erase 0, ‖shorCharFunc a (2 ^ m) d‖ ≤ B) :
    T.leafTV (shorProb a (2 ^ m)) ≤ (1 / 2 : ℝ) * (B * τ⁻¹ ^ k) * (cmax / cmin * Λ ^ m) := by
  refine (adaptive_tree_tv_le_frequency_max a T hT hk).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let W (d : ℕ) := ∏ s ∈ Icc 1 m, max |Real.cos (Real.pi * d / 2 ^ s)| τ
  have hW (d : ℕ) : 0 ≤ W d := prod_nonneg fun _ _ => (abs_nonneg _).trans (le_max_left _ _)
  calc
    _ ≤ ∑ d ∈ (range (2 ^ m)).erase 0, B * τ⁻¹ ^ k * W d := by
      apply sum_le_sum
      intro d hd
      have h := mul_le_mul (maxFreqCosProd_le_clipped hτ hk d) (hB d hd) (norm_nonneg _)
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr hτ.le) _) (hW d))
      exact h.trans_eq (by dsimp only [W]; ring)
    _ ≤ ∑ d ∈ range (2 ^ m), B * τ⁻¹ ^ k * W d := sum_le_sum_of_subset_of_nonneg
      (erase_subset _ _) fun d _ _ => mul_nonneg (by positivity) (hW d)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (transferOp_sum_le hc hv hΛ hstep m) (by positivity)

/-! ### The 64-bin certificate

Entry `j` of the endpoint tables encloses `cos (π j / 128)` after scaling by 10¹².
Doubling the angle and reflecting it into the first quadrant reduces its depth.
The two squared integer inequalities in `endpoint_rows` propagate the enclosure
back to the original angle. The rows of `weight_rows` then bound the clipped
cosine at the left endpoint and the clipped sine at the right endpoint of each bin.
-/

/-- Lower cosine endpoints in units of one trillionth. -/
private def cosLo (j : ℕ) : ℕ :=
  (#[1000000000000, 999698818696, 998795456205, 997290456678, 995184726672, 992479534598,
    989176509964, 985277642388, 980785280403, 975702130038, 970031253194, 963776065795,
    956940335732, 949528180592, 941544065182, 932992798834, 923879532511, 914209755703,
    903989293123, 893224301195, 881921264348, 870086991108, 857728609999, 844853565249,
    831469612302, 817584813151, 803207531480, 788346427626, 773010453362, 757208846506,
    740951125354, 724247082949, 707106781186, 689540544736, 671558954846, 653172842953,
    634393284163, 615231590580, 595699304492, 575808191417, 555570233019, 534997619886,
    514102744192, 492898192229, 471396736825, 449611329654, 427555093429, 405241314004,
    382683432364, 359895036534, 336889853391, 313681740398, 290284677254, 266712757474,
    242980179902, 219101240156, 195090322015, 170961888758, 146730474454, 122410675198,
    98017140327, 73564563598, 49067674323, 24541228514, 0] : Array ℕ).getD j 0

/-- Upper cosine endpoints in units of one trillionth. -/
private def cosHi (j : ℕ) : ℕ :=
  (#[1000000000000, 999698818697, 998795456206, 997290456679, 995184726673, 992479534599,
    989176509965, 985277642390, 980785280404, 975702130039, 970031253195, 963776065796,
    956940335733, 949528180594, 941544065184, 932992798836, 923879532512, 914209755704,
    903989293124, 893224301196, 881921264349, 870086991109, 857728610001, 844853565250,
    831469612303, 817584813152, 803207531481, 788346427627, 773010453364, 757208846507,
    740951125356, 724247082953, 707106781187, 689540544739, 671558954848, 653172842955,
    634393284165, 615231590582, 595699304493, 575808191419, 555570233021, 534997619888,
    514102744194, 492898192231, 471396736827, 449611329655, 427555093431, 405241314006,
    382683432366, 359895036536, 336889853393, 313681740400, 290284677255, 266712757477,
    242980179904, 219101240158, 195090322017, 170961888762, 146730474456, 122410675201,
    98017140331, 73564563603, 49067674329, 24541228525, 0] : Array ℕ).getD j 0

/-- Positive integer weights of the 64 half-open bins. -/
private def binWeight (j : ℕ) : ℕ :=
  (#[1000000, 999748, 998631, 997372, 1000218, 1031445,
    1060418, 1090305, 1119063, 1147300, 1198583, 1225115,
    1269916, 1294467, 1338849, 1361427, 1397993, 1418275,
    1454208, 1472281, 1516352, 1531661, 1558238, 1571143,
    1593039, 1602791, 1618774, 1625994, 1641304, 1645421,
    1650844, 1652363, 1652363, 1650844, 1645421, 1641304,
    1625994, 1618774, 1602791, 1593039, 1571143, 1558238,
    1531661, 1516352, 1472281, 1454208, 1418275, 1397993,
    1361427, 1338849, 1294467, 1269916, 1225115, 1198583,
    1147300, 1119063, 1090305, 1060418, 1031445, 1000218,
    997372, 998631, 999748, 1000000] : Array ℕ).getD j 0

/-- Number of doublings before reaching a quadrant endpoint. -/
private def depth (j : ℕ) : ℕ :=
  (#[0, 6, 5, 6, 4, 6,
    5, 6, 3, 6, 5, 6,
    4, 6, 5, 6, 2, 6,
    5, 6, 4, 6, 5, 6,
    3, 6, 5, 6, 4, 6,
    5, 6, 1, 6, 5, 6,
    4, 6, 5, 6, 3, 6,
    5, 6, 4, 6, 5, 6,
    2, 6, 5, 6, 4, 6,
    5, 6, 3, 6, 5, 6,
    4, 6, 5, 6, 0] : Array ℕ).getD j 0

/-- Index of the doubled angle after reflection into the first quadrant. -/
private def doubled (j : ℕ) : ℕ := if j ≤ 32 then 2*j else 128-2*j

private theorem endpoint_rows : ∀ i : Fin 65, let j := i.val
    j ≠ 0 → j ≠ 64 →
    depth (doubled j) < depth j ∧
    2 * (cosLo j : ℤ)^2 ≤ 10^12 * (10^12 +
      (if j ≤ 32 then (cosLo (doubled j) : ℤ) else -(cosHi (doubled j) : ℤ))) ∧
    10^12 * (10^12 + (if j ≤ 32 then (cosHi (doubled j) : ℤ) else -(cosLo (doubled j) : ℤ)))
      ≤ 2 * (cosHi j : ℤ)^2 := by decide

private theorem endpoint_bounds (j : ℕ) (hj : j ≤ 64) :
    (cosLo j : ℝ) ≤ 10^12 * Real.cos (Real.pi * j / 128) ∧
      10^12 * Real.cos (Real.pi * j / 128) ≤ (cosHi j : ℝ) := by
  by_cases hz : j = 0
  · subst j
    change (1000000000000 : ℝ) ≤ _ ∧ _ ≤ 1000000000000
    norm_num
  by_cases he : j = 64
  · subst j
    rw [show cosLo 64 = 0 by decide, show cosHi 64 = 0 by decide]
    rw [show Real.pi * (↑(64 : ℕ) : ℝ) / 128 = Real.pi / 2 by norm_num; ring,
      Real.cos_pi_div_two]
    norm_num
  obtain ⟨hrank, hlo, hhi⟩ := endpoint_rows ⟨j, by omega⟩ hz he
  let x := Real.pi * j / 128
  have hjr : (j : ℝ) ≤ 64 := by exact_mod_cast hj
  have hx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc
    ⟨by dsimp [x]; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) j)],
      by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left hjr Real.pi_pos.le]⟩
  have hdb : doubled j ≤ 64 := by unfold doubled; split <;> omega
  obtain ⟨hl, hu⟩ := endpoint_bounds (doubled j) hdb
  have hdouble := Real.cos_two_mul x
  have hnn : (0 : ℝ) ≤ cosHi j := by positivity
  by_cases hhalf : j ≤ 32
  · simp only [ite_eq_left hhalf] at hlo hhi
    have hxe : Real.pi * (doubled j : ℝ) / 128 = 2 * x := by simp [doubled, hhalf, x]; ring
    rw [hxe, hdouble] at hl hu
    have h₁ : 2 * (cosLo j : ℝ)^2 ≤ 10^12 * (10^12 + (cosLo (doubled j) : ℝ)) := by
      exact_mod_cast hlo
    have h₂ : 10^12 * (10^12 + (cosHi (doubled j) : ℝ)) ≤ 2 * (cosHi j : ℝ)^2 := by
      exact_mod_cast hhi
    change _ ≤ 10^12 * Real.cos x ∧ 10^12 * Real.cos x ≤ _
    constructor <;> nlinarith only [h₁, h₂, hx, hl, hu, hnn]
  · simp only [ite_eq_right hhalf] at hlo hhi
    have hxe : Real.pi * (doubled j : ℝ) / 128 = Real.pi - 2 * x := by
      simp only [doubled, ite_eq_right hhalf, Nat.cast_sub (show 2*j ≤ 128 by omega), Nat.cast_mul,
        Nat.cast_ofNat, x]
      ring
    rw [hxe, Real.cos_pi_sub, hdouble] at hl hu
    have h₁ : 2 * (cosLo j : ℝ)^2 ≤ 10^12 * (10^12 + -(cosHi (doubled j) : ℝ)) := by
      exact_mod_cast hlo
    have h₂ : 10^12 * (10^12 + -(cosLo (doubled j) : ℝ)) ≤ 2 * (cosHi j : ℝ)^2 := by
      exact_mod_cast hhi
    change _ ≤ 10^12 * Real.cos x ∧ 10^12 * Real.cos x ≤ _
    constructor <;> nlinarith only [h₁, h₂, hx, hl, hu, hnn]
termination_by depth j

private theorem weight_rows : ∀ i : Fin 64, let j := i.val
    997372 ≤ binWeight j ∧ binWeight j ≤ 1652363 ∧
    max (cosHi j) 118000000000 * binWeight (j/2) +
      max (cosHi (63-j)) 118000000000 * binWeight ((j+64)/2) ≤
        1194979490000 * binWeight j := by decide

/-- Piecewise constant super-eigenfunction for the clipped binary transfer operator. -/
private noncomputable def certWeight (θ : ℝ) : ℝ := binWeight ⌊64 * θ⌋₊

private theorem bin_lt {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) : ⌊64*θ⌋₊ < 64 :=
  (Nat.floor_lt (by linarith [hθ.1])).mpr (by push_cast; linarith [hθ.2])

private theorem cert_bounds (θ : ℝ) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    997372 ≤ certWeight θ ∧ certWeight θ ≤ 1652363 := by
  obtain ⟨hl, hu, _⟩ := weight_rows ⟨_, bin_lt hθ⟩
  unfold certWeight
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

private theorem cert_step (θ : ℝ) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    transferOp (59/500) certWeight θ ≤ (119497949/100000000) * certWeight θ := by
  let j := ⌊64 * θ⌋₊
  have hj : j < 64 := bin_lt hθ
  have hleft : (j : ℝ) ≤ 64*θ := Nat.floor_le (by linarith [hθ.1])
  have hright : 64*θ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have angle (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
      Real.cos (Real.pi*y/2) ≤ Real.cos (Real.pi*x/2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le, Real.pi_pos])
      (by nlinarith [mul_le_mul_of_nonneg_left hxy Real.pi_pos.le])
  have nonneg (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) : 0 ≤ Real.cos (Real.pi*x/2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hx],
      by nlinarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]⟩
  have cosBound (i : ℕ) (hi : i ≤ 64) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
      (hb : (i : ℝ) ≤ 64*x) :
      max |Real.cos (Real.pi*x/2)| (59/500) ≤
        (↑(max (cosHi i) 118000000000) : ℝ) / 10^12 := by
    have h₁ := angle (i/64) x (by positivity) hx' (by linarith)
    rw [show Real.pi*(i/64)/2 = Real.pi*i/128 by ring] at h₁
    have h₂ := (endpoint_bounds i hi).2
    rw [abs_of_nonneg (nonneg x hx hx'), Nat.cast_max]
    apply max_le
    · rw [le_div_iff₀ (by norm_num), mul_comm]
      exact ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans h₂).trans (le_max_left _ _)
    · rw [le_div_iff₀ (by norm_num)]
      exact le_trans (by norm_num : (59/500 : ℝ)*10^12 ≤ (↑(118000000000 : ℕ) : ℝ)) (le_max_right _ _)
  have hcos := cosBound j (by omega) θ hθ.1 hθ.2.le hleft
  have hsin := cosBound (63-j) (by omega) (1-θ) (by linarith [hθ.2]) (by linarith [hθ.1])
    (by rw [Nat.cast_sub (by omega : j ≤ 63)]; push_cast; linarith)
  rw [show Real.pi*(1-θ)/2 = Real.pi/2 - Real.pi*θ/2 by ring, Real.cos_pi_div_two_sub] at hsin
  have hchild₀ : ⌊64*(θ/2)⌋₊ = j/2 := by
    apply (Nat.floor_eq_iff (by linarith [hθ.1])).mpr
    have h₁ : 2 * (j/2) ≤ j := by omega
    have h₂ : j+1 ≤ 2*(j/2+1) := by omega
    exact_mod_cast (show ((j/2 : ℕ) : ℝ) ≤ 64*(θ/2) ∧ 64*(θ/2) < ((j/2 : ℕ) : ℝ)+1 by
      constructor <;> linarith [show 2*((j/2 : ℕ) : ℝ) ≤ j by exact_mod_cast h₁,
        show (j : ℝ)+1 ≤ 2*(((j/2 : ℕ) : ℝ)+1) by exact_mod_cast h₂])
  have hchild₁ : ⌊64*((θ+1)/2)⌋₊ = (j+64)/2 := by
    rw [show 64*((θ+1)/2) = 64*(θ/2)+(32 : ℕ) by push_cast; ring,
      Nat.floor_add_natCast (by linarith [hθ.1]), hchild₀]
    omega
  have hr := (weight_rows ⟨j, hj⟩).2.2
  have hr' : (↑(max (cosHi j) 118000000000) : ℝ) * binWeight (j/2) +
      (↑(max (cosHi (63-j)) 118000000000) : ℝ) * binWeight ((j+64)/2) ≤
        1194979490000 * (binWeight j : ℝ) := by exact_mod_cast hr
  unfold transferOp certWeight
  rw [hchild₀, hchild₁]
  change _ ≤ (119497949/100000000) * (binWeight j : ℝ)
  have h₀ := mul_le_mul_of_nonneg_right hcos (Nat.cast_nonneg (α := ℝ) (binWeight (j/2)))
  have h₁ := mul_le_mul_of_nonneg_right hsin (Nat.cast_nonneg (α := ℝ) (binWeight ((j+64)/2)))
  linarith

/-- Kernel-checked 64-bin certificate for the adaptive readout bound. -/
theorem adaptive_tree_tv_le_certified {G : Type*} [Group G] [DecidableEq G] (a : G)
    {m k : ℕ} (T : AdaptiveTree m k) (hT : T.IsDistinct) (hk : k ≤ m)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ d ∈ (range (2 ^ m)).erase 0, ‖shorCharFunc a (2 ^ m) d‖ ≤ B) :
    T.leafTV (shorProb a (2 ^ m)) ≤ (1 / 2 : ℝ) * (B * (59 / 500 : ℝ)⁻¹ ^ k) *
      (1652363 / 997372 * (119497949 / 100000000) ^ m) :=
  adaptive_tree_tv_le_of_superEigen a T hT hk (by norm_num) (by norm_num)
    cert_bounds (by norm_num) cert_step hB0 hB

/-- The certified rate at density one thirteenth is strictly below the square-root scale. -/
theorem adaptive_certificate_gt_one_thirteenth :
    (119497949 / 100000000 : ℝ) ^ 26 < 2 ^ 13 * (59 / 500 : ℝ) ^ 2 := by norm_num

/-! ## Fixed-mask marginals and Walsh orthogonality -/

/-- The subset of the queried positions whose bits in the outcome are one. -/
def readBits (F : Finset ℕ) (y : ℕ) : Finset ℕ := F.filter fun j => y.testBit j

/-- Mass of the assignment whose ones occupy precisely the positions in `val`. -/
noncomputable def marginalProb (m : ℕ) (p : ℕ → ℝ) (F val : Finset ℕ) : ℝ :=
  ∑ y ∈ range (2^m), if readBits F y = val then p y else 0

/-- Total variation of the fixed-mask marginal against independent fair bits. -/
noncomputable def marginalTV (m : ℕ) (p : ℕ → ℝ) (F : Finset ℕ) : ℝ :=
  (1/2) * ∑ v ∈ F.powerset, |marginalProb m p F v - (2 : ℝ)⁻¹ ^ F.card|

/-- Pearson chi-square divergence of the fixed-mask marginal against uniform. -/
noncomputable def marginalChiSq (m : ℕ) (p : ℕ → ℝ) (F : Finset ℕ) : ℝ :=
  2 ^ F.card * ∑ v ∈ F.powerset, (marginalProb m p F v - (2 : ℝ)⁻¹ ^ F.card)^2

/-- Parity character of a subset of coordinates, evaluated at a subset of ones. -/
def walshSign (S V : Finset ℕ) : ℝ := ∏ j ∈ S, if j ∈ V then -1 else 1

/-- Expectation of the Walsh character supported on `S` under the full law. -/
noncomputable def walshBias (m : ℕ) (p : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ y ∈ range (2^m), p y * walshSign S (readBits S y)

private theorem sum_marginal_mul (m : ℕ) (p : ℕ → ℝ) (F : Finset ℕ) (g : Finset ℕ → ℝ) :
    (∑ v ∈ F.powerset, marginalProb m p F v * g v) =
      ∑ y ∈ range (2^m), p y * g (readBits F y) := by
  simp only [marginalProb, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_ite_eq]
  simp [mem_powerset, readBits]

private theorem marginal_sum (m : ℕ) (p : ℕ → ℝ) (F : Finset ℕ) :
    (∑ v ∈ F.powerset, marginalProb m p F v) = ∑ y ∈ range (2^m), p y := by
  simpa using sum_marginal_mul m p F (fun _ => 1)

private theorem marginal_cylinder (m : ℕ) (p : ℕ → ℝ) {F V : Finset ℕ} (hV : V ⊆ F) :
    marginalProb m p F V = ∑ y ∈ range (2^m),
      p y * cylinderIndicator m F (fun j => decide (j ∈ V)) y := by
  apply sum_congr rfl
  intro y hy
  have he : readBits F y = V ↔ ∀ j ∈ F, y.testBit j = decide (j ∈ V) := by
    constructor
    · intro h j hj
      have hh : j ∈ V ↔ y.testBit j = true := by rw [← h]; simp [readBits, hj]
      cases hbit : y.testBit j <;> simp_all
    · intro h
      ext j
      by_cases hj : j ∈ F
      · simp [readBits, hj, h j hj]
      · simp [readBits, hj, show j ∉ V from fun hv => hj (hV hv)]
  simp only [cylinderIndicator, mem_range.mp hy, true_and, he, mul_ite, mul_one, mul_zero]

/-- The square root of chi-square controls twice the total variation for any real masses. -/
theorem marginalTV_le_half_sqrt_chiSq (m : ℕ) (p : ℕ → ℝ) (F : Finset ℕ) :
    marginalTV m p F ≤ (1 / 2) * Real.sqrt (marginalChiSq m p F) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.le_sqrt_of_sq_le
  simpa [marginalChiSq, sq_abs] using
    (sq_sum_le_card_mul_sum_sq (s := F.powerset)
      (f := fun v => |marginalProb m p F v - (2 : ℝ)⁻¹ ^ F.card|))

private theorem chi_eq (m : ℕ) (p : ℕ → ℝ) (hp : ∑ y ∈ range (2^m), p y = 1) (F : Finset ℕ) :
    marginalChiSq m p F = 2 ^ F.card * (∑ v ∈ F.powerset, marginalProb m p F v ^ 2) - 1 := by
  have hs := (marginal_sum m p F).trans hp
  have ht : (2 : ℝ) ^ F.card ≠ 0 := by positivity
  unfold marginalChiSq
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hs, sum_const,
    card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  field_simp
  ring

/-- A mass-weighted cylinder discrepancy bounds chi-square by one frequency sum. -/
theorem marginalChiSq_le_l1 {G : Type*} [Group G] [DecidableEq G] (a : G) {m : ℕ}
    (F : Finset ℕ) (hF : F ⊆ range m) :
    marginalChiSq m (shorProb a (2 ^ m)) F ≤
      ∑ d ∈ (range (2 ^ m)).erase 0, freqCosProd m F d * ‖shorCharFunc a (2 ^ m) d‖ := by
  let p := shorProb a (2^m)
  let M := ∑ d ∈ (range (2^m)).erase 0, freqCosProd m F d * ‖shorCharFunc a (2^m) d‖
  have hp : ∑ y ∈ range (2^m), p y = 1 := shorProb_sum_eq_one a (by positivity)
  have hs := (marginal_sum m p F).trans hp
  have hv (V : Finset ℕ) (hV : V ∈ F.powerset) : 2^F.card * marginalProb m p F V ≤ M + 1 := by
    have h := pattern_discrepancy_le a F hF rfl (fun j => decide (j ∈ V))
    rw [← marginal_cylinder m p (mem_powerset.mp hV)] at h
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity : 0 ≤ (2:ℝ)^F.card)
    rw [mul_sum] at hh
    simp_rw [← mul_assoc, scaled_norm_cylinderFourierCoeff F hF] at hh
    rw [mul_sub, inv_pow, mul_inv_cancel₀ (by positivity)] at hh
    linarith
  have hsum : (∑ V ∈ F.powerset, 2^F.card * (marginalProb m p F V)^2) ≤
      ∑ V ∈ F.powerset, (M+1) * marginalProb m p F V := by
    apply sum_le_sum
    intro V hV
    rw [sq, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right (hv V hV)
    exact sum_nonneg fun y _ => ite_nonneg (shorProb_nonneg a _ _) le_rfl
  rw [← mul_sum, ← mul_sum, hs, mul_one] at hsum
  rw [chi_eq m p hp]
  linarith

private theorem walsh_orthogonal {F V W : Finset ℕ} (hV : V ⊆ F) (hW : W ⊆ F) :
    (∑ S ∈ F.powerset, walshSign S V * walshSign S W) = if V = W then 2 ^ F.card else 0 := by
  simp only [walshSign, ← prod_mul_distrib, ← prod_one_add]
  split_ifs with h
  · subst W
    convert (prod_const (s := F) (b := (2 : ℝ))) using 1
    apply prod_congr rfl
    intro i _
    split_ifs <;> norm_num
  · have hn : ¬ ∀ j, j ∈ V ↔ j ∈ W := fun he => h (Finset.ext he)
    obtain ⟨j, hj⟩ := not_forall.mp hn
    apply prod_eq_zero (i := j)
    · by_cases hv : j ∈ V
      · exact hV hv
      · exact hW (by tauto)
    · split_ifs <;> norm_num <;> tauto

private theorem marginal_walsh (m : ℕ) (p : ℕ → ℝ) {F S : Finset ℕ} (hS : S ⊆ F) :
    (∑ V ∈ F.powerset, marginalProb m p F V * walshSign S V) = walshBias m p S := by
  rw [sum_marginal_mul]
  apply sum_congr rfl
  intro y _
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [readBits, hj, hS hj]

/-- Walsh Parseval for a marginal of a normalized law, with the constant character removed. -/
theorem marginalChiSq_eq_walsh_sum (m : ℕ) (p : ℕ → ℝ) (hp : ∑ y ∈ range (2 ^ m), p y = 1)
    (F : Finset ℕ) : marginalChiSq m p F = ∑ S ∈ F.powerset.erase ∅, (walshBias m p S) ^ 2 := by
  let P := marginalProb m p F
  have hexp (S : Finset ℕ) (hS : S ∈ F.powerset) :
      (walshBias m p S)^2 = ∑ V ∈ F.powerset, ∑ W ∈ F.powerset,
        P V * P W * (walshSign S V * walshSign S W) := by
    rw [← marginal_walsh m p (mem_powerset.mp hS), sq, sum_mul]
    apply sum_congr rfl
    intro V _
    rw [mul_sum]
    apply sum_congr rfl
    intro W _
    dsimp [P]
    ring
  have hall : (∑ S ∈ F.powerset, (walshBias m p S)^2) =
      2^F.card * ∑ V ∈ F.powerset, (P V)^2 := by
    rw [sum_congr rfl hexp, sum_comm, mul_sum]
    apply sum_congr rfl
    intro V hV
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc
      _ = ∑ W ∈ F.powerset, if V = W then (P V * P W * 2 ^ F.card) else 0 := by
        apply sum_congr rfl
        intro W hW
        rw [walsh_orthogonal (mem_powerset.mp hV) (mem_powerset.mp hW), mul_ite, mul_zero]
      _ = _ := by rw [sum_ite_eq, ite_eq_left hV]; ring
  have h0 : walshBias m p ∅ = 1 := by simpa [walshBias, walshSign] using hp
  rw [← add_sum_erase _ _ (empty_mem_powerset F), h0, one_pow] at hall
  rw [chi_eq m p hp]
  change 2^F.card * (∑ V ∈ F.powerset, P V ^ 2) - 1 = _
  linarith

/-- Summing fixed-mask chi-square weights each nonempty Walsh level by its extension count. -/
theorem randomMask_chiSq_eq_levelSum (m k : ℕ) (p : ℕ → ℝ)
    (hp : ∑ y ∈ range (2 ^ m), p y = 1) :
    (∑ F ∈ (range m).powersetCard k, marginalChiSq m p F) =
    ∑ s ∈ Icc 1 k, (Nat.choose (m - s) (k - s) : ℝ) *
      ∑ S ∈ (range m).powersetCard s, (walshBias m p S) ^ 2 := by
  let w (S : Finset ℕ) := (walshBias m p S)^2
  have hlevel {F : Finset ℕ} (hF : F ∈ (range m).powersetCard k) :
      marginalChiSq m p F = ∑ s ∈ Icc 1 k, ∑ S ∈ (range m).powersetCard s,
        if S ⊆ F then w S else 0 := by
    rw [marginalChiSq_eq_walsh_sum m p hp]
    have hmap : ∀ S ∈ F.powerset.erase ∅, S.card ∈ Icc 1 k := by
      intro S hS
      obtain ⟨hne, hsub⟩ := mem_erase.mp hS
      exact mem_Icc.mpr ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr hne),
        (card_le_card (mem_powerset.mp hsub)).trans_eq (mem_powersetCard.mp hF).2⟩
    rw [← sum_fiberwise_of_maps_to hmap w]
    apply sum_congr rfl
    intro s hs
    rw [← sum_filter]
    congr 1
    ext S
    simp only [mem_filter, mem_erase, mem_powerset, mem_powersetCard]
    have hf := (mem_powersetCard.mp hF).1
    have hpos := (mem_Icc.mp hs).1
    constructor
    · rintro ⟨⟨_, hSF⟩, hcard⟩
      exact ⟨⟨hSF.trans hf, hcard⟩, hSF⟩
    · rintro ⟨⟨_, hcard⟩, hSF⟩
      exact ⟨⟨by rintro rfl; simp at hcard; omega, hSF⟩, hcard⟩
  rw [sum_congr rfl (fun F hF => hlevel hF), sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro S hS
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
  rw [← sum_filter, sum_const, nsmul_eq_mul,
    card_filter_powersetCard_subset S (range m) k hsub (hcard.trans_le (mem_Icc.mp hs).2),
    card_range, hcard]

private theorem square_word_sum (fixed : ℕ → Bool) (m : ℕ) :
    (∑ d ∈ range (2^m), ∏ s ∈ Icc 1 m,
      (if fixed s then 1 else |Real.cos (Real.pi*d/2^s)|^2)) =
    ∏ s ∈ Icc 1 m, (if fixed s then (2 : ℝ) else 1) := by
  let W (n d : ℕ) := ∏ s ∈ Icc 1 n, (if fixed s then 1 else |Real.cos (Real.pi*d/2^s)|^2)
  change (∑ d ∈ range (2^m), W m d) = _
  induction m with
  | zero => simp [W]
  | succ n ih =>
    have hw (i : ℕ) : W (n+1) i = W n i *
        (if fixed (n+1) then 1 else |Real.cos (Real.pi*i/2^(n+1))|^2) :=
      prod_Icc_succ_top (by omega) _
    have hper (d : ℕ) : W n (2^n+d) = W n d := by
      apply prod_congr rfl
      intro s hs
      rw [abs_cos_shift (mem_Icc.mp hs).2]
    rw [show 2^(n+1) = 2^n + 2^n by rw [pow_succ, mul_two], sum_range_add, ← sum_add_distrib,
      prod_Icc_succ_top (by omega), ← ih, sum_mul]
    apply sum_congr rfl
    intro d _
    rw [hw, hw, hper, ← mul_add]
    congr 1
    have ha : Real.pi * (↑(2^n+d : ℕ) : ℝ) / 2^(n+1) =
        Real.pi * d / 2^(n+1) + Real.pi/2 := by
      push_cast
      rw [pow_succ]
      field_simp
      ring
    rw [ha, Real.cos_add_pi_div_two, abs_neg]
    cases fixed (n+1) <;> simp [sq_abs, Real.cos_sq_add_sin_sq, one_add_one_eq_two]

/-- Exact cylinder Parseval identity, obtained by summing over the high frequency bit. -/
theorem freqCosProd_sq_sum (m : ℕ) (F : Finset ℕ) (hF : F ⊆ range m) :
    (∑ d ∈ range (2 ^ m), (freqCosProd m F d) ^ 2) = (2 : ℝ) ^ F.card := by
  have h := square_word_sum (fun s => decide (m-s ∈ F)) m
  simp only [decide_eq_true_eq] at h
  rw [← prod_reflect] at h
  have hj (j : ℕ) (hj : j ∈ range m) : m-(m-j) = j := by have := mem_range.mp hj; omega
  have hr : (∏ j ∈ range m, if m-(m-j) ∈ F then (2 : ℝ) else 1) = 2^F.card := by
    calc
      _ = ∏ j ∈ range m, if j ∈ F then (2 : ℝ) else 1 :=
        prod_congr rfl fun j hmem => by rw [hj j hmem]
      _ = _ := by rw [prod_ite_mem, inter_eq_right.mpr hF, prod_const]
  rw [hr] at h
  refine Eq.trans (sum_congr rfl fun d _ => ?_) h
  rw [← prod_reflect, freqCosProd, ← prod_pow]
  symm
  calc
    _ = ∏ j ∈ range m, if j ∈ F then 1 else |Real.cos (Real.pi*d/2^(m-j))|^2 :=
      prod_congr rfl fun j hmem => by rw [hj j hmem]
    _ = _ := by rw [← prod_sdiff hF]; simp +contextual [prod_congr rfl]

/-! ## Discrete convolution on signed return indices -/

private theorem rpow_split (x : ℝ) (hx : 0 ≤ x) :
    x ^ (4/5 : ℝ) * x ^ (1/5 : ℝ) = x := by
  rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
  norm_num

/-- Discrete convolution Young inequality for the difference of two signed indices. -/
theorem return_convolution_young (H U : Finset ℤ) (a b : ℤ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ u, 0 ≤ b u) (hd : ∀ i ∈ H, ∀ j ∈ H, i - j ∈ U) :
    (∑ i ∈ H, ∑ j ∈ H, a i * a j * b (i - j)) ≤
      (∑ i ∈ H, a i ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) *
      (∑ u ∈ U, b u ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
  let A (i : ℤ) := a i ^ (6/5 : ℝ)
  let B (u : ℤ) := b u ^ (3 : ℝ)
  let X := ∑ i ∈ H, A i
  let Y := ∑ u ∈ U, B u
  let P := H ×ˢ H
  let f (ij : ℤ × ℤ) := (a ij.1 * a ij.2) ^ (4/5 : ℝ)
  let g (ij : ℤ × ℤ) := (a ij.1 * a ij.2) ^ (1/5 : ℝ) * b (ij.1-ij.2)
  have hA (i : ℤ) : 0 ≤ A i := Real.rpow_nonneg (ha _) _
  have hB (i : ℤ) : 0 ≤ B i := Real.rpow_nonneg (hb _) _
  have hX : 0 ≤ X := sum_nonneg fun i _ => hA i
  have hY : 0 ≤ Y := sum_nonneg fun i _ => hB i
  have hfg (ij : ℤ × ℤ) : f ij * g ij = a ij.1 * a ij.2 * b (ij.1-ij.2) := by
    dsimp only [f,g]
    rw [← mul_assoc, rpow_split _ (mul_nonneg (ha _) (ha _))]
  have h₁ (ij : ℤ × ℤ) : (f ij)^(3/2 : ℝ) = A ij.1 * A ij.2 := by
    dsimp [f,A]
    rw [← Real.rpow_mul (mul_nonneg (ha _) (ha _)), show (4/5:ℝ)*(3/2) = 6/5 by norm_num,
      Real.mul_rpow (ha _) (ha _)]
  have h₂ (ij : ℤ × ℤ) : (g ij)^(3 : ℝ) ≤ ((A ij.1 + A ij.2)/2) * B (ij.1-ij.2) := by
    dsimp only [g]
    rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg (ha _) (ha _)) _) (hb _),
      ← Real.rpow_mul (mul_nonneg (ha _) (ha _)), Real.mul_rpow (ha _) (ha _)]
    apply mul_le_mul_of_nonneg_right _ (hB _)
    have hs (i : ℤ) : (a i ^ ((1/5:ℝ)*3))^2 = A i := by
      rw [← Real.rpow_mul_natCast (ha _)]
      norm_num [A]
    nlinarith [sq_nonneg (a ij.1 ^ ((1/5:ℝ)*3) - a ij.2 ^ ((1/5:ℝ)*3)), hs ij.1, hs ij.2]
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
  have hf : (∑ ij ∈ P, f ij ^ (3/2:ℝ)) = X*X := by
    simp only [h₁, P, X, sum_product, mul_sum, sum_mul]
    rw [sum_comm]
  have hg : (∑ ij ∈ P, g ij ^ (3:ℝ)) ≤ X*Y := by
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
    (p := 3/2) (q := 3) (by rw [Real.holderConjugate_iff]; norm_num)
    (fun ij _ => Real.rpow_nonneg (mul_nonneg (ha _) (ha _)) _)
    (fun ij _ => mul_nonneg (Real.rpow_nonneg (mul_nonneg (ha _) (ha _)) _) (hb _))
  rw [hf] at HH
  simp only [hfg, P, sum_product] at HH
  refine HH.trans ?_
  calc
    _ ≤ (X*X)^(1/(3/2):ℝ) * (X*Y)^(1/3:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (mul_nonneg hX hX) _)
      apply Real.rpow_le_rpow _ (by simpa only [P,sum_product] using hg) (by norm_num)
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg (mul_nonneg (ha _) (ha _)) _) (hb _)) _
    _ = _ := by
      rw [Real.mul_rpow hX hX, Real.mul_rpow hX hY, ← mul_assoc,
        ← Real.rpow_add_of_nonneg hX (by norm_num) (by norm_num),
        ← Real.rpow_add_of_nonneg hX (by norm_num) (by norm_num)]
      norm_num [X,Y,A,B]

/-! ## Signed triangular returns and the cylinder second moment -/

/-- Unwrapped signed indices whose order multiples lie strictly within the window. -/
def returnWindow (Q r : ℕ) : Finset ℤ :=
  (Ioo (-(Q:ℤ)) Q).filter fun h => |h*(r:ℤ)| < Q

private theorem window_mem {Q r : ℕ} (hr : 0 < r) {h : ℤ} (hQ : |h*(r:ℤ)| < Q) :
    h ∈ returnWindow Q r := by
  have hle : |h| ≤ |h*(r:ℤ)| := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg r)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hr)
  exact mem_filter.mpr ⟨mem_Ioo.mpr (abs_lt.mp (hle.trans_lt hQ)), hQ⟩

/-- Triangular coefficient of a returning signed frequency. -/
private noncomputable def tri (Q r : ℕ) (h : ℤ) : ℝ :=
  1 - ((h * (r:ℤ)).natAbs:ℝ)/Q

/-- Weighted nonzero return amplitude of the free positions. -/
noncomputable def aSeq (m r : ℕ) (F : Finset ℕ) (h : ℤ) : ℝ :=
  if h ∈ (returnWindow (2^m) r).erase 0 then
    tri (2^m) r h * freqCosProd m F (h*(r:ℤ)).natAbs else 0

/-- Nonzero signed difference amplitude of the complementary mask. -/
noncomputable def bSeq (m r : ℕ) (F : Finset ℕ) (u : ℤ) : ℝ :=
  if u ∈ (returnWindow (2*2^m) r).erase 0 then
    freqCosProd m (range m \ F) (u*(r:ℤ)).natAbs else 0

private theorem tri_nonneg {Q r : ℕ} {h : ℤ} (hh : h ∈ returnWindow Q r) : 0 ≤ tri Q r h := by
  have H := (mem_filter.mp hh).2
  rw [← Int.natCast_natAbs] at H
  have hQ : 0 < Q := by omega
  have ht : ((h*(r:ℤ)).natAbs:ℝ) < Q := by exact_mod_cast H
  exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hQ)).mpr ht.le)

private theorem aSeq_nonneg (m r : ℕ) (F : Finset ℕ) (h : ℤ) : 0 ≤ aSeq m r F h := by
  unfold aSeq
  split_ifs with hh
  · exact mul_nonneg (tri_nonneg (mem_erase.mp hh).2) (prod_nonneg fun _ _ => abs_nonneg _)
  · exact le_rfl

private theorem bSeq_nonneg (m r : ℕ) (F : Finset ℕ) (u : ℤ) : 0 ≤ bSeq m r F u := by
  unfold bSeq
  split_ifs
  · exact prod_nonneg fun _ _ => abs_nonneg _
  · exact le_rfl

/-- Fourier phase of a signed frequency at outcome one. -/
private noncomputable def wave (m : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * z / 2^m)

private theorem wave_sub (m : ℕ) (i j : ℤ) :
    wave m (i-j) = wave m i * (starRingEnd ℂ) (wave m j) := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    Int.cast_sub]
  ring

/-- Uniform character average over all subsets of the indicated bits. -/
private noncomputable def bitAverage (S : Finset ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ S, ((1+z^(2^j))/2)

private theorem avg_sum_phase (F : Finset ℕ) (z : ℂ) :
    (∑ V ∈ F.powerset, z ^ (∑ j ∈ V, 2^j)) = 2^F.card * bitAverage F z := by
  have h := ShorResearch.cylinder_character_product z 0 F
  simp only [zero_add, pow_zero, one_mul] at h
  rw [h, bitAverage, prod_div_distrib, prod_const]
  field_simp

private theorem norm_bitAverage {m : ℕ} (F : Finset ℕ) (e : ℤ) :
    ‖bitAverage (range m \ F) (wave m e)‖ = freqCosProd m F e.natAbs := by
  unfold bitAverage freqCosProd
  rw [norm_prod]
  apply prod_congr rfl
  intro j hj
  have he := Nat.sub_add_cancel (Nat.le_of_lt (mem_range.mp (mem_sdiff.mp hj).1))
  have ha : wave m e ^ (2^j) = Complex.exp (-2 * (↑(-(Real.pi*e/2^(m-j))) : ℂ) * Complex.I) := by
    rw [wave, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    rw [show (2:ℂ)^m = 2^(m-j)*2^j by rw [← pow_add, he]]
    field_simp
  rw [norm_div, ha, norm_pair, Real.cos_neg, Complex.norm_ofNat]
  rw [show (↑e.natAbs:ℝ) = |(e:ℝ)| by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
  rw [show Real.pi*|(e:ℝ)|/2^(m-j) = |Real.pi*e/2^(m-j)| by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < (2:ℝ)^(m-j))],
    Real.cos_abs]
  ring

private theorem lag_sum (Q : ℕ) (z : ℤ) (c : ℂ) :
    (∑ i ∈ range Q, ∑ j ∈ range Q, if (i:ℤ)-j = z then c else 0) =
      ((Q-z.natAbs : ℕ):ℂ)*c := by
  have step (s : ℕ) : (∑ i ∈ range Q, ∑ j ∈ range Q, if i+s = j then c else 0) =
      ((Q-s : ℕ):ℂ)*c := by
    simp only [sum_ite_eq, mem_range]
    rw [← sum_filter]
    have hf : (range Q).filter (fun i => i+s < Q) = range (Q-s) := by ext i; simp; omega
    rw [hf, sum_const, card_range, nsmul_eq_mul]
  obtain ⟨s, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [sum_comm]
    simpa only [Int.natAbs_natCast, show ∀ i j : ℕ, ((i:ℤ)-j = (s:ℤ)) ↔ j+s = i by
      intro i j; omega] using step s
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast, show ∀ i j : ℕ, ((i:ℤ)-j = -(s:ℤ)) ↔ i+s = j by
      intro i j; omega] using step s

private theorem shor_signed {G : Type*} [Group G] [DecidableEq G] (a : G) (hr : 0 < orderOf a)
    (m y : ℕ) :
    shorProb a (2^m) y = (∑ h ∈ returnWindow (2^m) (orderOf a),
      (tri (2^m) (orderOf a) h : ℂ) * wave m (h*(orderOf a:ℤ))^y).re / 2^m := by
  let Q := 2^m
  let r := orderOf a
  let H := returnWindow Q r
  have hQ : (0:ℝ) < Q := by dsimp [Q]; positivity
  have hrz : (0:ℤ) < r := by exact_mod_cast hr
  have pair (i : ℕ) (hi : i ∈ range Q) (j : ℕ) (hj : j ∈ range Q) :
      (if a^i = a^j then Complex.exp (2*Real.pi*Complex.I*
        (↑((y:ℤ)*((i:ℤ)-j)) : ℂ)/(Q:ℂ)) else 0) =
        ∑ h ∈ H, if (i:ℤ)-j = h*r then (wave m (h*r))^y else 0 := by
    have he : a^i = a^j ↔ (r:ℤ) ∣ (i:ℤ)-j := by
      rw [show r = orderOf a by rfl, orderOf_dvd_sub_iff_zpow_eq_zpow, zpow_natCast, zpow_natCast]
    by_cases hc : a^i = a^j
    · obtain ⟨h, hh⟩ := he.mp hc
      rw [mul_comm] at hh
      have hmem : h ∈ H := window_mem hr (by
        rw [← hh, abs_lt]
        have := mem_range.mp hi
        have := mem_range.mp hj
        constructor <;> omega)
      rw [ite_eq_left hc, sum_eq_single h, ite_eq_left hh]
      · rw [wave, ← Complex.exp_nat_mul, ← hh]
        congr 1
        dsimp [Q]; push_cast; ring
      · intro u _ hu
        rw [ite_eq_right]
        exact fun h' => hu (mul_right_cancel₀ hrz.ne' (h'.symm.trans hh))
      · exact fun h => (h hmem).elim
    · rw [ite_eq_right hc]
      symm
      apply sum_eq_zero
      intro h _
      apply ite_eq_right
      exact fun h' => hc (he.mpr ⟨h, h'.trans (mul_comm _ _)⟩)
  have hsum : (∑ i ∈ range Q, ∑ j ∈ range Q,
      if a^i = a^j then Complex.exp (2*Real.pi*Complex.I*
        (↑((y:ℤ)*((i:ℤ)-j)) : ℂ)/(Q:ℂ)) else 0) =
      (Q:ℂ) * ∑ h ∈ H, (tri Q r h : ℂ) * wave m (h*r)^y := by
    rw [sum_congr rfl fun i hi => sum_congr rfl (pair i hi)]
    simp_rw [sum_comm (s := range Q) (t := H)]
    rw [mul_sum]
    apply sum_congr rfl
    intro h hh
    rw [lag_sum]
    have hlt := (mem_filter.mp hh).2
    rw [← Int.natCast_natAbs] at hlt
    have hle : (h*(r:ℤ)).natAbs ≤ Q := by omega
    rw [Nat.cast_sub hle]
    dsimp [tri]
    push_cast
    have hn : (Q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [Q]; positivity)
    field_simp
  unfold shorProb
  rw [hsum, Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  change (Q:ℝ) * _ / (Q:ℝ)^2 = _ / 2^m
  rw [show (2:ℝ)^m = Q by simp [Q]]
  field_simp
  rfl

private theorem wave_residue (m : ℕ) (e : ℤ) :
    ∃ d : ℕ, wave m e = Complex.exp (-(2*Real.pi*Complex.I*d/(2^m:ℂ))) := by
  let Q : ℤ := (2:ℤ)^m
  let r := (-e) % Q
  let k := -((-e)/Q)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hr : 0 ≤ r := Int.emod_nonneg _ hQ.ne'
  have he : e = -((r.toNat:ℕ):ℤ) + k*Q := by
    rw [Int.toNat_of_nonneg hr]
    dsimp [r,k]
    linarith only [Int.emod_add_ediv_mul (-e) Q]
  refine ⟨r.toNat, ?_⟩
  have hcast := congrArg (fun z : ℤ => (z:ℂ)) he
  dsimp [Q] at hcast
  push_cast at hcast
  unfold wave
  have he' : 2*(Real.pi:ℂ)*Complex.I*e/2^m =
      -(2*Real.pi*Complex.I*(r.toNat:ℂ)/2^m) + k*(2*Real.pi*Complex.I) := by
    rw [hcast]
    field_simp
  rw [he', Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem cylinder_wave {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m)
    {V : Finset ℕ} (hV : V ⊆ F) (e : ℤ) :
    2^F.card * (∑ y ∈ range (2^m), (cylinderIndicator m F (fun j => decide (j ∈ V)) y : ℂ) *
      (wave m e)^y) / (2^m:ℂ) =
        bitAverage (range m \ F) (wave m e) * (wave m e)^(∑ j ∈ V, 2^j) := by
  obtain ⟨d, hd⟩ := wave_residue m e
  let v (j : ℕ) := decide (j ∈ V)
  have hc := cylinderFourierCoeff_eq_prod F hF v d
  have hcoeff : (∑ y ∈ range (2^m), (cylinderIndicator m F v y : ℂ) * (wave m e)^y) / (2^m:ℂ) =
      cylinderFourierCoeff m F v d := by
    unfold cylinderFourierCoeff
    push_cast
    congr 1
    apply sum_congr rfl
    intro y _
    rw [hd, ← Complex.exp_nat_mul]
    congr 2
    ring
  change 2^F.card * (∑ y ∈ range (2^m), (cylinderIndicator m F v y : ℂ) * (wave m e)^y) /
    (2^m:ℂ) = _
  rw [mul_div_assoc, hcoeff, hc]
  dsimp only
  push_cast
  rw [← hd]
  have hx : (∑ j ∈ F, if v j then 2^j else 0) = ∑ j ∈ V, 2^j := by
    simp only [v, decide_eq_true_eq, ← sum_filter]
    rw [filter_mem_eq_inter, inter_eq_right.mpr hV]
  rw [hx, bitAverage, prod_div_distrib, prod_const, card_sdiff_of_subset hF, card_range]
  have hkm := (card_le_card hF).trans_eq (card_range m)
  rw [show (2:ℂ)^m = 2^F.card * 2^(m-F.card) by rw [← pow_add, Nat.add_sub_of_le hkm]]
  field_simp

/-- Complex coefficient of a single unwrapped return before applying its assignment phase. -/
private noncomputable def returnCoeff (m r : ℕ) (F : Finset ℕ) (h : ℤ) : ℂ :=
  (tri (2^m) r h : ℂ) * bitAverage (range m \ F) (wave m (h*r))

private theorem norm_returnCoeff {m r : ℕ} (F : Finset ℕ) {h : ℤ}
    (hh : h ∈ (returnWindow (2^m) r).erase 0) :
    ‖returnCoeff m r F h‖ = aSeq m r F h := by
  rw [returnCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg (mem_erase.mp hh).2),
    norm_bitAverage, aSeq, ite_eq_left hh]

private theorem marginal_signed {G : Type*} [Group G] [DecidableEq G] (a : G)
    (hr : 0 < orderOf a) {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m)
    {V : Finset ℕ} (hV : V ⊆ F) :
    2^F.card * marginalProb m (shorProb a (2^m)) F V - 1 =
      (∑ h ∈ (returnWindow (2^m) (orderOf a)).erase 0, returnCoeff m (orderOf a) F h *
        wave m (h*(orderOf a:ℤ))^(∑ j ∈ V, 2^j)).re := by
  let r := orderOf a
  let Q := 2^m
  let H := returnWindow Q r
  let g (y : ℕ) := cylinderIndicator m F (fun j => decide (j ∈ V)) y
  let W (h : ℤ) := wave m (h*r)
  let n := ∑ j ∈ V, 2^j
  have hsum : (2:ℂ)^F.card *
      (∑ y ∈ range Q, ∑ h ∈ H, (g y : ℂ) * (tri Q r h : ℂ) * W h^y) / 2^m =
      ∑ h ∈ H, returnCoeff m r F h * W h^n := by
    rw [sum_comm, mul_sum, sum_div]
    apply sum_congr rfl
    intro h _
    have hc := cylinder_wave F hF hV (h*(r:ℤ))
    change 2^F.card * (∑ y ∈ range Q, (g y:ℂ)*W h^y) / (2^m:ℂ) = _ at hc
    rw [returnCoeff, mul_assoc, ← hc]
    simp only [mul_div_assoc, mul_sum, sum_div, mul_assoc]
    apply sum_congr rfl
    intro y _
    dsimp only [Q]; ring
  have hmass : 2^F.card * marginalProb m (shorProb a Q) F V =
      (∑ h ∈ H, returnCoeff m r F h * W h^n).re := by
    rw [← hsum, marginal_cylinder _ _ hV]
    change 2^F.card * (∑ y ∈ range Q, shorProb a (2^m) y * g y) = _
    simp_rw [shor_signed a hr m]
    change 2^F.card * (∑ y ∈ range Q,
      (∑ h ∈ H, (tri Q r h:ℂ)*W h^y).re / (2^m:ℝ) * g y) = _
    have he : (2:ℂ)^m = (↑((2:ℝ)^m) : ℂ) := by push_cast; rfl
    have he' : (2:ℂ)^F.card = (↑((2:ℝ)^F.card) : ℂ) := by push_cast; rfl
    rw [he, he', Complex.div_ofReal_re, Complex.re_ofReal_mul]
    rw [mul_div_assoc, Complex.re_sum, sum_div]
    congr 1
    apply sum_congr rfl
    intro y _
    rw [div_mul_eq_mul_div]
    congr 1
    simp only [mul_assoc, ← mul_sum, Complex.re_ofReal_mul]
    rw [mul_comm]
  have hzero : (0 : ℤ) ∈ H := window_mem hr (by dsimp [Q]; simp)
  rw [hmass, ← add_sum_erase _ _ hzero]
  have hz : returnCoeff m r F 0 * W 0 ^ n = 1 := by
    simp [returnCoeff, W, tri, wave, bitAverage]
  rw [hz, Complex.add_re, Complex.one_re, add_sub_cancel_left]

private theorem character_second_moment (F : Finset ℕ) (H : Finset ℤ) (c z : ℤ → ℂ) :
    (∑ V ∈ F.powerset, (∑ i ∈ H, c i * z i ^ (∑ j ∈ V, 2^j)).re^2) ≤
    2^F.card * ∑ i ∈ H, ∑ j ∈ H, ‖c i‖ * ‖c j‖ * ‖bitAverage F (z i * (starRingEnd ℂ) (z j))‖ := by
  let n (V : Finset ℕ) := ∑ j ∈ V, 2^j
  let Z (V : Finset ℕ) := ∑ i ∈ H, c i * z i ^ n V
  let K (i j : ℤ) := z i * (starRingEnd ℂ) (z j)
  have hexpand (V : Finset ℕ) : Z V * (starRingEnd ℂ) (Z V) =
      ∑ i ∈ H, ∑ j ∈ H, c i * (starRingEnd ℂ) (c j) * K i j ^ n V := by
    simp only [Z, K, map_sum, map_mul, map_pow, sum_mul, mul_sum, mul_pow]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  change (∑ V ∈ F.powerset, (Z V).re^2) ≤ _
  calc
    _ ≤ ∑ V ∈ F.powerset, (Z V * (starRingEnd ℂ) (Z V)).re := by
      apply sum_le_sum
      intro V _
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply]
      nlinarith [sq_nonneg (Z V).im]
    _ = ∑ i ∈ H, ∑ j ∈ H,
        (c i * (starRingEnd ℂ) (c j) * ((2:ℂ)^F.card * bitAverage F (K i j))).re := by
      simp only [hexpand, Complex.re_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← Complex.re_sum, ← mul_sum, ← avg_sum_phase]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      refine (Complex.re_le_norm _).trans_eq ?_
      simp only [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_ofNat, K]
      ring

/-- The deterministic signed-return convolution bound, including triangular weights and aliases. -/
theorem cylinder_chiSq_le_return_convolution {G : Type*} [Group G] [DecidableEq G]
    (a : G) (hr : 0 < orderOf a) {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m) :
    let r := orderOf a
    let H := (returnWindow (2 ^ m) r).erase 0
    let U := returnWindow (2 * 2 ^ m) r
    marginalChiSq m (shorProb a (2 ^ m)) F ≤
      (∑ h ∈ H, aSeq m r F h ^ 2) +
      (∑ h ∈ H, aSeq m r F h ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) *
      (∑ u ∈ U, bSeq m r F u ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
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
  exact hh.trans (add_le_add_right (return_convolution_young H U A B (aSeq_nonneg m r F)
    (bSeq_nonneg m r F) fun _ hi _ hj => hdiff hi hj) _)

/-! ## Rational density thresholds for the fixed-mask criterion -/

private theorem reduce_powers {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n q r : ℕ) (hc : a * b^q ≤ c) :
    a^n * b^(q*n+r) ≤ c^n * b^r := by
  rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ha (pow_nonneg hb _)) hc n)
    (pow_nonneg hb _)

-- Euclidean division of the two exponents keeps every rational comparison small.
-- Each of A through K rounds the next base upwards to a multiple of 10⁻⁹.
private theorem density_arithmetic :
    ((1114/1000 : ℝ)^5/4)^65963 * ((210431/100000 : ℝ)^5/8)^34037 < 1 := by
  let A : ℝ := 428909794/10^9
  let B : ℝ := 5157730053/10^9
  let C : ℝ := 2212200935/10^9
  let D : ℝ := 948834648/10^9
  let E : ℝ := 1006196030/10^9
  let H : ℝ := 996899392/10^9
  let K : ℝ := 972405132/10^9
  calc
    _ ≤ A^65963 * B^34037 := by
      gcongr
      · norm_num [A]
      · norm_num [B]
    _ = B^34037 * A^(1*34037+31926 : ℕ) := by rw [show 1*34037+31926 = 65963 by decide, mul_comm]
    _ ≤ C^34037 * A^31926 := reduce_powers (a := B) (b := A) (by norm_num [B]) (by norm_num [A]) 34037 1 31926
      (by norm_num [B,A,C])
    _ = A^31926 * C^(1*31926+2111 : ℕ) := by rw [show 1*31926+2111 = 34037 by decide, mul_comm]
    _ ≤ D^31926 * C^2111 := reduce_powers (a := A) (b := C) (by norm_num [A]) (by norm_num [C]) 31926 1 2111
      (by norm_num [A,C,D])
    _ = C^2111 * D^(15*2111+261 : ℕ) := by rw [show 15*2111+261 = 31926 by decide, mul_comm]
    _ ≤ E^2111 * D^261 := reduce_powers (a := C) (b := D) (by norm_num [C]) (by norm_num [D]) 2111 15 261
      (by norm_num [C,D,E])
    _ = D^261 * E^(8*261+23 : ℕ) := by rw [show 8*261+23 = 2111 by decide, mul_comm]
    _ ≤ H^261 * E^23 := reduce_powers (a := D) (b := E) (by norm_num [D]) (by norm_num [E]) 261 8 23
      (by norm_num [D,E,H])
    _ = E^23 * H^(11*23+8 : ℕ) := by rw [show 11*23+8 = 261 by decide, mul_comm]
    _ ≤ K^23 * H^8 := reduce_powers (a := E) (b := H) (by norm_num [E]) (by norm_num [H]) 23 11 8
      (by norm_num [E,H,K])
    _ < 1 := by norm_num [K,H]

private theorem density_of_powers (p q : ℕ) (ρ : ℝ) (hn : 0 < p+q)
    (hp : (1-ρ)*(5*(p+q : ℕ)) = (5*p : ℕ))
    (hq : ρ*(5*(p+q : ℕ)) = (5*q : ℕ))
    (he : ((2+ρ)/5)*(5*(p+q : ℕ)) = (2*p+3*q : ℕ))
    (h : ((1114/1000 : ℝ)^5/4)^p * ((210431/100000 : ℝ)^5/8)^q < 1) :
    (1114/1000 : ℝ)^(1-ρ) * (210431/100000 : ℝ)^ρ < (2 : ℝ)^((2+ρ)/5) := by
  let n := 5*(p+q)
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (n := n) (by dsimp [n]; omega)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num)]
  dsimp [n]
  rw [Nat.cast_mul, Nat.cast_ofNat, hp, hq, he]
  simp only [Real.rpow_natCast]
  rw [pow_mul, pow_mul, pow_add, pow_mul, pow_mul]
  rw [div_pow _ 4, div_pow _ 8, div_mul_div_comm, div_lt_one (by positivity)] at h
  simpa only [show (2:ℝ)^2 = 4 by norm_num, show (2:ℝ)^3 = 8 by norm_num] using h

/-- The fixed-mask Young criterion holds at one third and at the larger rational density. -/
theorem fixed_mask_young_beats_one_third :
    ∀ ρ ∈ ({1 / 3, 34037 / 100000} : Finset ℝ),
      (1114 / 1000 : ℝ) ^ (1 - ρ) * (210431 / 100000 : ℝ) ^ ρ < (2 : ℝ) ^ ((2 + ρ) / 5) := by
  intro ρ hρ
  simp only [mem_insert, mem_singleton] at hρ
  rcases hρ with rfl | rfl
  · apply density_of_powers 2 1 <;> norm_num
  · apply density_of_powers 65963 34037 _ (by decide) (by norm_num) (by norm_num) (by norm_num)
    exact density_arithmetic

#print axioms scaled_norm_cylinderFourierCoeff
#print axioms cosecant_increment
#print axioms dirichlet_avg_cosine_series
#print axioms dirichlet_avg_concave
#print axioms dirichlet_avg_symm
#print axioms dirichlet_avg_le_midpoint
#print axioms dirichlet_avg_increment
#print axioms dirichlet_avg_abs_le_sharp
#print axioms dirichlet_avg_paired_max
#print axioms dirichlet_avg_paired_le
#print axioms cylinder_fourier_l1_le_paired
#print axioms adaptive_tree_tv_le_frequency_max
#print axioms maxFreqCosProd_le_clipped
#print axioms transferOp_sum_le
#print axioms adaptive_tree_tv_le_of_superEigen
#print axioms adaptive_tree_tv_le_certified
#print axioms adaptive_certificate_gt_one_thirteenth
#print axioms marginalTV_le_half_sqrt_chiSq
#print axioms marginalChiSq_le_l1
#print axioms marginalChiSq_eq_walsh_sum
#print axioms randomMask_chiSq_eq_levelSum
#print axioms freqCosProd_sq_sum
#print axioms return_convolution_young
#print axioms cylinder_chiSq_le_return_convolution
#print axioms fixed_mask_young_beats_one_third

end ShorResearch.ReadoutPhaseTransition
