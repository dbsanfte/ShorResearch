import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

namespace ShorResearch

open scoped BigOperators

/-- The common support of the reduced denominators for orders r and s. -/
theorem common_order_divisors {r s : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) :
    r.divisors ∩ s.divisors = (r.gcd s).divisors := by
  ext d
  simp [Nat.mem_divisors, hr, hs, Nat.dvd_gcd_iff, Nat.gcd_ne_zero_left hr]

/-- The probability that a denominator from a guessed order s divides v. -/
theorem guessed_mass_on_divisors (s v : ℕ) (hs : 0 < s) (hv : 0 < v) :
    (∑ d ∈ s.divisors ∩ v.divisors, (d.totient : ℚ) / s) = (s.gcd v : ℚ) / s := by
  rw [common_order_divisors hs.ne' hv.ne', ← Finset.sum_div]
  congr 1
  exact_mod_cast Nat.sum_totient (s.gcd v)

/-- Overlap of the two denominator laws, evaluated on their common support. -/
theorem order_denominator_overlap (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (∑ d ∈ r.divisors ∩ s.divisors,
      min ((d.totient : ℚ) / r) ((d.totient : ℚ) / s)) =
      (r.gcd s : ℚ) / (max r s : ℕ) := by
  rw [common_order_divisors hr.ne' hs.ne']
  have hsum : (∑ d ∈ (r.gcd s).divisors, (d.totient : ℚ)) = (r.gcd s : ℕ) := by
    exact_mod_cast Nat.sum_totient (r.gcd s)
  rcases le_total r s with h | h
  · have hle (d : ℕ) : (d.totient : ℚ) / s ≤ (d.totient : ℚ) / r :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hr) (by exact_mod_cast h)
    simp_rw [min_eq_right (hle _), max_eq_right h, ← Finset.sum_div, hsum]
  · have hle (d : ℕ) : (d.totient : ℚ) / r ≤ (d.totient : ℚ) / s :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hs) (by exact_mod_cast h)
    simp_rw [min_eq_left (hle _), max_eq_left h, ← Finset.sum_div, hsum]

#print axioms order_denominator_overlap
#print axioms guessed_mass_on_divisors

end ShorResearch
