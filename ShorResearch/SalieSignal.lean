import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace ShorResearch

open Finset

/-- Under the uniform law, subtracting a slope from a signal leaves a
nonnegative correlation if the residual and the centered variable monovary. -/
theorem salie_correlation_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x y : ι → ℝ) (c : ℝ) (hzero : ∑ i ∈ s, x i = 0)
    (hmono : MonovaryOn (fun i ↦ y i - c * x i) x (s : Set ι)) :
    c * (∑ i ∈ s, x i ^ 2) ≤ ∑ i ∈ s, y i * x i := by
  have h := hmono.sum_mul_sum_le_card_mul_sum
  rw [hzero, mul_zero] at h
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hres := nonneg_of_mul_nonneg_right h hcard
  have identity : (∑ i ∈ s, (y i - c * x i) * x i) =
      (∑ i ∈ s, y i * x i) - c * ∑ i ∈ s, x i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [hres, identity]

/-- A variance of one half and a slope of one eighth give the conditional
coefficient lower bound of one sixteenth used for the Salié magnitude. -/
theorem salie_conditional_coefficient {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x y : ι → ℝ) (hzero : ∑ i ∈ s, x i = 0)
    (hvar : (∑ i ∈ s, x i ^ 2) = (s.card : ℝ) / 2)
    (hmono : MonovaryOn (fun i ↦ y i - (1/8 : ℝ) * x i) x (s : Set ι)) :
    (1/16 : ℝ) ≤ (∑ i ∈ s, y i * x i) / s.card := by
  have h := salie_correlation_sum s hs x y (1/8) hzero hmono
  rw [hvar] at h
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  apply (le_div_iff₀ hcard).2
  linarith

/-- If the base-two log magnitude has nonnegative mean and is bounded
above by k-1, its probability of being at least -1 is at least 1/k. -/
theorem salie_threshold_fraction {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (k : ℝ) (hk : 0 < k)
    (hmean : 0 ≤ ∑ i ∈ s, f i) (hbound : ∀ i ∈ s, f i ≤ k - 1) :
    1/k ≤ ((s.filter (fun i ↦ -1 ≤ f i)).card : ℝ) / s.card := by
  classical
  have h : (∑ i ∈ s, (f i + 1)) ≤ ∑ i ∈ s.filter (fun i ↦ -1 ≤ f i), k := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i hi
    split_ifs with hit
    · linarith [hbound i hi]
    · linarith
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  apply (div_le_div_iff₀ hk hcard).2
  linarith

/-- Averaging nonnegative conditional coefficients, with the one-sixteenth
bound on the threshold event, gives the final lower bound one over 16k. -/
theorem salie_average_coefficient {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f coeff : ι → ℝ) (k : ℝ) (hk : 0 < k)
    (hmean : 0 ≤ ∑ i ∈ s, f i) (hbound : ∀ i ∈ s, f i ≤ k - 1)
    (hnonneg : ∀ i ∈ s, 0 ≤ coeff i)
    (hgood : ∀ i ∈ s, -1 ≤ f i → 1/16 ≤ coeff i) :
    1/(16*k) ≤ (∑ i ∈ s, coeff i) / s.card := by
  classical
  have hp := salie_threshold_fraction s hs f k hk hmean hbound
  have h : (∑ i ∈ s.filter (fun i ↦ -1 ≤ f i), (1/16 : ℝ)) ≤ ∑ i ∈ s, coeff i := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i hi
    split_ifs with hit
    · exact hgood i hi hit
    · exact hnonneg i hi
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  calc
    1/(16*k) = (1/k)/16 := by ring
    _ ≤ (((s.filter (fun i ↦ -1 ≤ f i)).card : ℝ) / s.card)/16 := by linarith only [hp]
    _ = (((s.filter (fun i ↦ -1 ≤ f i)).card : ℝ) * (1/16)) / s.card := by ring
    _ ≤ (∑ i ∈ s, coeff i) / s.card := by gcongr

#print axioms salie_correlation_sum
#print axioms salie_conditional_coefficient
#print axioms salie_threshold_fraction
#print axioms salie_average_coefficient

end ShorResearch
