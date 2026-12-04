import Mathlib.Tactic

namespace ShorResearch

/-- The parity of a positive doubling power modulo an odd integer is the
low bit of the corresponding quotient. -/
theorem parity_doubling_digit (n z i : ℕ) (hodd : n % 2 = 1) :
    ((2^(i+1)*z) % n) % 2 = ((2^(i+1)*z) / n) % 2 := by
  let w := 2^(i+1)*z
  have heven : w % 2 = 0 := by
    dsimp [w]
    rw [show 2^(i+1)*z = (2^i*z)*2 by ring, Nat.mul_mod_left]
  have h := congrArg (fun t : ℕ => t % 2) (Nat.mod_add_div w n)
  change (w%n+n*(w/n)) % 2 = w%2 at h
  rw [Nat.add_mod, Nat.mul_mod n, hodd, one_mul, heven] at h
  change (w%n)%2 = (w/n)%2
  omega

/-- Dropping the newest digit of a binary-scaled quotient restores the
preceding quotient, including when the original quotient is zero. -/
theorem doubling_quotient_drop (n z i : ℕ) :
    (2^(i+1)*z / n)/2 = 2^i*z/n := by
  rw [Nat.div_div_eq_div_mul]
  simpa [pow_succ, mul_comm, mul_assoc, mul_left_comm] using
    (Nat.mul_div_mul_left (2^i*z) n (by decide : 0 < 2))

/-- The first `b` raw LSBs recover the whole scaled quotient for canonical
residues. Induction appends one bit, starting from quotient zero. -/
theorem doubling_digits_determine_quotient (n x y b : ℕ) (hodd : n%2=1)
    (hx : x<n) (hy : y<n)
    (bits : ∀ i < b, ((2^(i+1)*x)%n)%2 = ((2^(i+1)*y)%n)%2) :
    2^b*x/n = 2^b*y/n := by
  induction b with
  | zero => simp [Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]
  | succ b ih =>
    have hq := ih (fun i hi => bits i (by omega))
    have hd := bits b (by omega)
    rw [parity_doubling_digit n x b hodd, parity_doubling_digit n y b hodd] at hd
    have hx' := doubling_quotient_drop n x b
    have hy' := doubling_quotient_drop n y b
    omega

/-- At resolution `2^b ≥ n` the raw doubling parities separate every pair
of canonical residues modulo `n`. No primality or unit condition is needed. -/
theorem doubling_parity_injective (n b x y : ℕ) (hodd : n%2=1) (width : n≤2^b)
    (hx : x<n) (hy : y<n)
    (bits : ∀ i < b, ((2^(i+1)*x)%n)%2 = ((2^(i+1)*y)%n)%2) : x=y := by
  have hn : 0<n := by omega
  have strict (u v : ℕ) (huv : u<v) : 2^b*u/n < 2^b*v/n := by
    have hmul : 2^b*u + n ≤ 2^b*v := calc
      _ ≤ 2^b*(u+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ huv
    have hdiv : (2^b*u+n)/n ≤ (2^b*v)/n := Nat.div_le_div_right hmul
    rw [Nat.add_div_right _ hn] at hdiv
    omega
  have he := doubling_digits_determine_quotient n x y b hodd hx hy bits
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((strict x y h).ne he)
  · exact h
  · exact False.elim ((strict y x h).ne he.symm)

#print axioms parity_doubling_digit
#print axioms doubling_parity_injective

end ShorResearch
