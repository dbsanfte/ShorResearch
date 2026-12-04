import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

namespace ShorResearch

/-- The sum of the gcds of lags 1,...,D is the divisor sum of their
exact multiple counts, weighted by Euler's totient. -/
theorem lag_gcd_sum_floor {d : ℕ} (hd : d ≠ 0) (D : ℕ) :
    (∑ j ∈ Finset.range D, (j+1).gcd d) =
      ∑ g ∈ d.divisors, (D/g)*g.totient := by
  have per_lag (j : ℕ) : (j+1).gcd d =
      ∑ g ∈ d.divisors, if g ∣ j+1 then g.totient else 0 := by
    have hset : d.divisors.filter (fun g => g ∣ j+1) = ((j+1).gcd d).divisors := by
      ext g
      have hg : (j+1).gcd d ≠ 0 := (Nat.gcd_pos_of_pos_left d (Nat.succ_pos j)).ne'
      simp [Nat.mem_divisors, hd, hg, Nat.dvd_gcd_iff, and_comm]
    rw [← Finset.sum_filter, hset, Nat.sum_totient]
  simp_rw [per_lag]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_filter]
  simp [Nat.card_multiples]

/-- Uniform bound for all ranges, including when D is shorter than d. -/
theorem lag_gcd_sum_le_divisor_count {d : ℕ} (hd : d ≠ 0) (D : ℕ) :
    (∑ j ∈ Finset.range D, (j+1).gcd d) ≤ D*d.divisors.card := by
  rw [lag_gcd_sum_floor hd]
  calc
    _ ≤ ∑ _g ∈ d.divisors, D := by
      apply Finset.sum_le_sum
      intro g _
      exact (Nat.mul_le_mul_left _ (Nat.totient_le g)).trans (Nat.div_mul_le_self D g)
    _ = _ := by simp [Nat.mul_comm]

#print axioms lag_gcd_sum_floor
#print axioms lag_gcd_sum_le_divisor_count

end ShorResearch
