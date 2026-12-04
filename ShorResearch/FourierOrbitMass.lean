import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace ShorResearch

/-- A single phase can combine at most S amplitudes coherently in each
orbit. Using actual supports allows different cardinalities, including zero.
Distinct pairs (orbit,label) contribute separately to the squared norm. -/
theorem orbit_phase_energy {O V : Type*} (orbits : Finset O) (labels : O → Finset V)
    {S : ℕ} (a h : O → V → ℂ) (hS : ∀ o ∈ orbits, (labels o).card ≤ S)
    (hh : ∀ o ∈ orbits, ∀ v ∈ labels o, ‖h o v‖ ≤ 1) :
    (∑ o ∈ orbits, ‖∑ v ∈ labels o, a o v * h o v‖^2) ≤
      S * ∑ o ∈ orbits, ∑ v ∈ labels o, ‖a o v‖^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o ho
  have ht : ‖∑ v ∈ labels o, a o v * h o v‖ ≤ ∑ v ∈ labels o, ‖a o v‖ := by
    apply norm_sum_le_of_le
    intro v hv
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hh o ho v hv)
  calc
    _ ≤ (∑ v ∈ labels o, ‖a o v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) ht _
    _ ≤ ((labels o).card : ℝ) * ∑ v ∈ labels o, ‖a o v‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS o ho) (by positivity)

/-- For a normalized amplitude family and the 1/r Fourier mass
normalization, one latent phase has probability at most S/r. -/
theorem orbit_phase_mass {O V : Type*} (orbits : Finset O) (labels : O → Finset V)
    {S r : ℕ} (hr : 0 < r) (a h : O → V → ℂ)
    (hS : ∀ o ∈ orbits, (labels o).card ≤ S)
    (hh : ∀ o ∈ orbits, ∀ v ∈ labels o, ‖h o v‖ ≤ 1)
    (hn : (∑ o ∈ orbits, ∑ v ∈ labels o, ‖a o v‖^2) ≤ 1) :
    (∑ o ∈ orbits, ‖∑ v ∈ labels o, a o v * h o v‖^2) / r ≤ (S : ℝ)/r := by
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hr.le)
  exact (orbit_phase_energy orbits labels a h hS hh).trans
    (mul_le_of_le_one_right (by positivity) hn)

#print axioms orbit_phase_energy
#print axioms orbit_phase_mass

end ShorResearch
