import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

namespace ShorResearch

/-- Before the least prime factor is reached by 2k, the central binomial
coefficient is a unit modulo N. -/
theorem coprime_centralBinom_before {N k : ℕ} (hk : 2*k < N.minFac) :
    N.Coprime k.centralBinom := by
  by_contra h
  obtain ⟨p, hp, hN, hC⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hl := Nat.minFac_le_of_dvd hp.two_le hN
  exact hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt
    (lt_of_lt_of_le hk hl) (by omega : k ≤ 2*k)) hC

/-- Any prime in (k,2k] divides the central binomial coefficient, and its
valuation is exactly one. No squarefreeness assumption is needed. -/
theorem prime_in_centralBinom_once {p k : ℕ} (hp : p.Prime) (hk : k < p)
    (hi : p ≤ 2*k) : p ∣ k.centralBinom ∧ k.centralBinom.factorization p = 1 := by
  have hd : p ∣ k.centralBinom := by
    simpa [Nat.centralBinom, two_mul] using hp.dvd_choose_add hk hk (by omega)
  refine ⟨hd, ?_⟩
  have hlo := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero k) hd
  have hsq : 2*k < p^2 := by nlinarith [hp.two_le, Nat.mul_le_mul_left p hp.two_le]
  exact Nat.le_antisymm (Nat.factorization_choose_le_one hsq) hlo

/-- The exact first transition in coprimality, for all N > 1. -/
theorem centralBinom_first_transition {N k : ℕ} (hN : 1 < N) (hk : k < N.minFac) :
    N.Coprime k.centralBinom ↔ 2*k < N.minFac := by
  refine ⟨fun h => ?_, coprime_centralBinom_before⟩
  by_contra! hi
  have hp := Nat.minFac_prime (by omega : N ≠ 1)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨_, hp, Nat.minFac_dvd N, (prime_in_centralBinom_once hp hk hi).1⟩) h

#print axioms coprime_centralBinom_before
#print axioms prime_in_centralBinom_once
#print axioms centralBinom_first_transition

end ShorResearch
