import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Square-root SOS degree estimates, wire counts, and NPA moment bounds -/

namespace ShorResearch.SqrtDegreeSosAndNpaBarriers

open Finset

/-! ## H37. Signed masks, the product normal form, and Boolean carries -/

/-- Inserting a fresh index reverses the sign associated with a set of low bits. -/
theorem low_parity_insert {l : ℕ} (w : Finset (Fin l)) (j : Fin l) (hj : j ∉ w) :
    (-1 : ℤ) ^ (insert j w).card = -((-1 : ℤ) ^ w.card) := by
  rw [Finset.card_insert_of_notMem hj, pow_succ]
  ring

/-- Coincident high-bit positions force the offsets to differ by twice the index difference. -/
theorem high_difference_parity {K i j a b : ℤ} (h : K + 2 * i - a = K + 2 * j - b) :
    a - b = 2 * (i - j) := by
  omega

/-- Subtracting the reference product isolates the slice deviation and the quadratic term. -/
theorem sqrt_sos_product_normal_form (C u h H α β ε θ D Q : ℚ)
    (hQ : α * D ^ 2 * Q = α * u ^ 2 - (H - h) * u) :
    (C + u + ε) * (α * C + β + H - α * u + ε) -
      (C * (α * C + β + h) - 1 + ε * ((1 + α) * C + β + h) + ε ^ 2) - θ =
    (C + ε) * (H - h) + 1 - θ + (β + h + ε * (1 - α)) * u - α * D ^ 2 * Q := by
  rw [hQ]
  ring

/-- The reciprocal margin stays positive when the scale exceeds the squared-error budget. -/
theorem sqrt_sos_gap_pos {C M G : ℚ} (hM : 0 < M) (hC : (1 + G ^ 2) * M < C) :
    0 < 1 / M - G ^ 2 / (C - M) := by
  have hCM : 0 < C - M := by
    nlinarith [mul_nonneg (sq_nonneg G) hM.le]
  rw [sub_pos, div_lt_div_iff₀ hCM hM]
  nlinarith

/-- The integer square-root cutoff gives the quadratic degree budget with coefficient 65536. -/
theorem sqrt_degree_budget (n d : ℕ) (h : 256 * (d + 1) ≤ n.sqrt) :
    65536 * (d + 1) ^ 2 ≤ n := by
  calc
    65536 * (d + 1) ^ 2 = (256 * (d + 1)) * (256 * (d + 1)) := by ring
    _ ≤ n.sqrt * n.sqrt := Nat.mul_le_mul h h
    _ ≤ n := Nat.sqrt_le n

/-- The transition incidence bound for single-bit marks gives a quadratic lower bound on span. -/
theorem single_bit_signed_span_lower (m L : ℤ)
    (h : (m - 2) * (m - 1) ≤ 2 * m + 2 * (2 * L + 1)) :
    m ^ 2 - 5 * m ≤ 4 * L := by
  linarith only [h]

/-- In an even column, the squared difference of the two bits equals the carry expression. -/
theorem even_column_carry_identity (x y r : ℚ) (hx : x ^ 2 = x) (hy : y ^ 2 = y)
    (h : x + y = 2 * r) : (x - y) ^ 2 = -4 * r * (r - 1) := by
  linear_combination 2 * hx + 2 * hy - (x + y + 2 * r - 2) * h

/-- For Boolean digits the carry product is twice a sum of three squares. -/
theorem carry_square_sos_identity (t b v : ℚ) (ht : t = 0 ∨ t = 1)
    (hb : b = 0 ∨ b = 1) (hv : v = 0 ∨ v = 1) :
    (b + 2 * v - t) * (b + 2 * v - t - 1) =
      2 * ((t * (1 - b - v) + b * v) ^ 2 + ((1 - t) * v) ^ 2 + (b * v) ^ 2) := by
  rcases ht with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hv with rfl | rfl <;> norm_num

/-- Setting the CRT quotient to zero recovers the raw product residual. -/
theorem crt_zero_quotient_section (a b n q : ℚ) : a * b - n - q * 0 = a * b - n := by
  simp

/-! ## H39. Wire counts and the weight-two path constant -/

/-- A bound on the total endpoint count controls the product of the two local counts. -/
theorem local_collision_am_gm (a b D : ℕ) (h : a + b ≤ D) :
    4 * a * b ≤ D * (a + b) := by
  nlinarith [Nat.mul_le_mul_right (a + b) h, sq_nonneg ((a : ℤ) - b)]

/-- The port and internal-wire counts imply the unrestricted cut inequality. -/
theorem unrestricted_cut_ledger (m I W D g : ℕ) (hw : W = 4 * m + I)
    (hc : m ≤ g + D) (hg : g ≤ 4 * I) : 17 * m ≤ 4 * W + D := by
  omega

/-- Counting both wire ends doubles the strict wire budget. -/
theorem doubled_eth_wire_bound (m W : ℕ) (h : W < 10 * m) : 2 * W < 20 * m := by
  omega

/-- The two scaled wire counts give a strict six-per-bit bound after fixing the product. -/
theorem fixed_product_sub_six_m (m W s u : ℕ) (hw : u * W + 4 * m < 10 * u * m)
    (hd : u * s + 4 * u * m ≤ u * W + 2 * m) : s < 6 * m := by
  by_contra! h
  nlinarith only [Nat.mul_le_mul_left u h, hw, hd]

/-- The nullity per path position as a function of the observation probability. -/
def pathNullRate (s : ℚ) : ℚ := (1 - s) ^ 3 / (1 - s + s ^ 2)

/-- The weight-two path contributes 10/39 beyond the four designated wires per bit. -/
theorem weight_two_path_constant :
    2 * (pathNullRate (1 / 2) - 2 * pathNullRate (3 / 4)) = 10 / 39 ∧
    4 + 10 / 39 = (166 : ℚ) / 39 := by
  norm_num [pathNullRate]

/-! ## H40. Pullback of moment functionals and finite Fourier bounds -/

/-- A star algebra map pulls a normalized moment functional back along the inclusions of
the square tests and equality tests. Taking these sets at the same truncation degree gives
the NPA functional at that degree. -/
theorem npa_star_alg_pullback {A B : Type*} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℝ A] [Algebra ℝ B] (π : A →⋆ₐ[ℝ] B) (P I : Set A) (Q J : Set B)
    (hP : ∀ x ∈ P, π x ∈ Q) (hI : ∀ x ∈ I, π x ∈ J)
    (L : B →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (hQ : ∀ x ∈ Q, 0 ≤ L (star x * x)) (hJ : ∀ x ∈ J, L x = 0) :
    ∃ K : A →ₗ[ℝ] ℝ, K 1 = 1 ∧
      (∀ x ∈ P, 0 ≤ K (star x * x)) ∧ (∀ x ∈ I, K x = 0) := by
  refine ⟨L.comp π.toAlgHom.toLinearMap, ?_, ?_, ?_⟩
  · simpa using h1
  · intro x hx
    change 0 ≤ L (π (star x * x))
    rw [map_mul, StarHomClass.map_star]
    exact hQ (π x) (hP x hx)
  · exact fun x hx => hJ (π x) (hI x hx)

/-- The number of nonzero coefficients bounds both the squared norm ratio and
the effective sparsity defined by the fourth moment. -/
theorem fourier_support_bounds {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    (∑ i ∈ s, ‖c i‖) ^ 2 / (∑ i ∈ s, ‖c i‖ ^ 2) ≤ (s.filter (fun i => c i ≠ 0)).card ∧
    (∑ i ∈ s, ‖c i‖ ^ 2) ^ 2 / (∑ i ∈ s, ‖c i‖ ^ 4) ≤ (s.filter (fun i => c i ≠ 0)).card := by
  classical
  let T := s.filter (fun i => c i ≠ 0)
  have sum_support (j : ℕ) (hj : j ≠ 0) :
      (∑ i ∈ T, ‖c i‖ ^ j) = ∑ i ∈ s, ‖c i‖ ^ j := by
    apply sum_subset (filter_subset _ _)
    intro i hi hiT
    have hz : c i = 0 := by simpa [T, hi] using hiT
    simp [hz, hj]
  have cs (f : ι → ℝ) :
      (∑ i ∈ T, f i) ^ 2 / (∑ i ∈ T, (f i) ^ 2) ≤ T.card := by
    by_cases h : (∑ i ∈ T, (f i) ^ 2) = 0
    · simp [h]
    · have hp : 0 < ∑ i ∈ T, (f i) ^ 2 :=
        lt_of_le_of_ne (sum_nonneg fun i _ => sq_nonneg (f i)) (Ne.symm h)
      exact (div_le_iff₀ hp).2 (sq_sum_le_card_mul_sum_sq (s := T) (f := f))
  have h₁ := sum_support 1 (by decide)
  simp only [pow_one] at h₁
  have h₂ := sum_support 2 (by decide)
  have h₄ := sum_support 4 (by decide)
  constructor
  · simpa only [h₁, h₂] using cs (fun i => ‖c i‖)
  · have hpow (i : ι) : (‖c i‖ ^ 2) ^ 2 = ‖c i‖ ^ 4 := by ring
    have bound := cs (fun i => ‖c i‖ ^ 2)
    change (∑ i ∈ T, ‖c i‖ ^ 2) ^ 2 / (∑ i ∈ T, (‖c i‖ ^ 2) ^ 2) ≤ T.card at bound
    rw [sum_congr rfl (fun i (_ : i ∈ T) => hpow i), h₂, h₄] at bound
    exact bound

/-- A uniform bound on coefficient magnitude gives energy-dependent lower bounds on
the squared sum of magnitudes and the effective sparsity. -/
theorem fourier_flatness_bounds {ι : Type*} (s : Finset ι) (c : ι → ℂ) (M E : ℝ)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ M) (hs : (∑ i ∈ s, ‖c i‖ ^ 2) = E) :
    E ^ 2 / M ^ 2 ≤ (∑ i ∈ s, ‖c i‖) ^ 2 ∧
    E / M ^ 2 ≤ E ^ 2 / (∑ i ∈ s, ‖c i‖ ^ 4) := by
  have hE : 0 ≤ E := hs ▸ sum_nonneg (fun i _ => sq_nonneg ‖c i‖)
  rcases hE.eq_or_lt with rfl | he
  · simp [sq_nonneg]
  have hb : E ≤ M * ∑ i ∈ s, ‖c i‖ := by
    rw [← hs, mul_sum]
    exact sum_le_sum fun i hi => by
      simpa [sq] using mul_le_mul_of_nonneg_right (hc i hi) (norm_nonneg _)
  have hm : 0 < M :=
    pos_of_mul_pos_left (he.trans_le hb) (sum_nonneg fun i _ => norm_nonneg (c i))
  have hd : (∑ i ∈ s, ‖c i‖ ^ 4) ≤ M ^ 2 * E := by
    rw [← hs, mul_sum]
    apply sum_le_sum
    intro i hi
    calc
      ‖c i‖ ^ 4 = ‖c i‖ ^ 2 * ‖c i‖ ^ 2 := by ring
      _ ≤ M ^ 2 * ‖c i‖ ^ 2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2) (sq_nonneg _)
  obtain ⟨i, hi, hp⟩ := (sum_pos_iff_of_nonneg (fun i (_ : i ∈ s) => sq_nonneg ‖c i‖)).mp
    (hs.symm ▸ he)
  have h₄ : 0 < ∑ i ∈ s, ‖c i‖ ^ 4 := by
    apply (sum_pos_iff_of_nonneg (fun i (_ : i ∈ s) => by positivity)).2
    exact ⟨i, hi, by simpa only [← pow_mul] using sq_pos_of_pos hp⟩
  constructor
  · apply (div_le_iff₀ (sq_pos_of_pos hm)).2
    nlinarith [pow_le_pow_left₀ he.le hb 2]
  · apply (div_le_div_iff₀ (sq_pos_of_pos hm) h₄).2
    nlinarith [mul_le_mul_of_nonneg_left hd he.le]

/-- A character whose values square to one repeats after two steps along powers of any element. -/
theorem quadratic_character_period_two {G : Type*} [Monoid G] (χ : G →* ℂ)
    (h : ∀ x, χ x ^ 2 = 1) (a : G) (t : ℕ) : χ (a ^ (t + 2)) = χ (a ^ t) := by
  simp [pow_add, h]

#print axioms low_parity_insert
#print axioms high_difference_parity
#print axioms sqrt_sos_product_normal_form
#print axioms sqrt_sos_gap_pos
#print axioms sqrt_degree_budget
#print axioms single_bit_signed_span_lower
#print axioms even_column_carry_identity
#print axioms carry_square_sos_identity
#print axioms crt_zero_quotient_section
#print axioms local_collision_am_gm
#print axioms unrestricted_cut_ledger
#print axioms doubled_eth_wire_bound
#print axioms fixed_product_sub_six_m
#print axioms weight_two_path_constant
#print axioms npa_star_alg_pullback
#print axioms fourier_support_bounds
#print axioms fourier_flatness_bounds
#print axioms quadratic_character_period_two

end ShorResearch.SqrtDegreeSosAndNpaBarriers
