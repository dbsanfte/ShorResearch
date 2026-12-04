import Mathlib.Data.Nat.Choose.Lucas

namespace ShorResearch

/-- A prime divisor used as a binomial index removes exactly one copy of itself
from the gcd, including when the divisor occurs repeatedly in the modulus. -/
theorem gcd_choose_prime_index {N p : ℕ} (hp : p.Prime) (hd : p ∣ N) :
    N.gcd (N.choose p) = N / p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, rfl⟩ := hd
  cases q with
  | zero => simp [Nat.choose_eq_zero_of_lt hp.pos]
  | succ q =>
    let u := p * q + (p - 1)
    have hpos := hp.pos
    have hpred : p - 1 + 1 = p := by omega
    have hlt : p - 1 < p := by omega
    have hu : u + 1 = p * (q + 1) := by
      dsimp [u]
      rw [Nat.add_assoc, hpred, Nat.mul_add, Nat.mul_one]
    have hmod : u % p = p - 1 := by
      exact (Nat.mul_add_mod p q (p - 1)).trans (Nat.mod_eq_of_lt hlt)
    -- Lucas's lowest digit is p - 1 in both arguments.
    have hlucas : u.choose (p - 1) ≡ 1 [MOD p] := by
      simpa only [hmod, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt,
        Nat.choose_self, Nat.choose_zero_right, Nat.mul_one] using
        (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := u) (k := p - 1) (p := p))
    have hcop : p.gcd (u.choose (p - 1)) = 1 := by
      rw [Nat.gcd_comm]
      simpa using hlucas.gcd_eq
    have hscale : (p * (q + 1)).choose p = (q + 1) * u.choose (p - 1) := by
      apply Nat.mul_right_cancel hpos
      have h := Nat.add_one_mul_choose_eq u (p - 1)
      rw [hu, hpred] at h
      rw [← h]
      ac_rfl
    change (p * (q + 1)).gcd ((p * (q + 1)).choose p) = p * (q + 1) / p
    rw [hscale, Nat.mul_comm p (q + 1), Nat.gcd_mul_left, hcop,
      Nat.mul_one, Nat.mul_div_cancel _ hpos]

#print axioms gcd_choose_prime_index

end ShorResearch
