import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic

namespace ShorResearch

/-- Frobenius separates two binomials before expanding an exponent `p * (p + h)`.
The identity also applies directly to elements of a cyclic polynomial quotient. -/
theorem frobenius_product_of_gap {R : Type*} [CommSemiring R] (p h : ℕ)
    [Fact p.Prime] [CharP R p] (c x : R) :
    (c + x) ^ (p * (p + h)) =
      (c ^ (p ^ 2) + x ^ (p ^ 2)) * (c ^ p + x ^ p) ^ h := by
  have hexp : p * (p + h) = p ^ 2 + p * h := by rw [Nat.mul_add, pow_two]
  rw [hexp, pow_add, add_pow_char_pow c x p 2, pow_mul, add_pow_char c x p]

/-- The characteristic-`p` polynomial that is folded modulo `X ^ w - 1`. -/
theorem polynomial_frobenius_product_of_gap (p h : ℕ) [Fact p.Prime] (c : ZMod p) :
    (Polynomial.C c + Polynomial.X) ^ (p * (p + h)) =
      (Polynomial.C c ^ (p ^ 2) + Polynomial.X ^ (p ^ 2)) *
        (Polynomial.C c ^ p + Polynomial.X ^ p) ^ h :=
  frobenius_product_of_gap p h (Polynomial.C c) Polynomial.X

#print axioms frobenius_product_of_gap
#print axioms polynomial_frobenius_product_of_gap

/-- Clearing a denominator of order `h` in the larger characteristic.
Here `p + h = q`, `c` belongs to the prime field, and `(c + x^q) * s = d`.
This identity applies even when `d` vanishes at the chosen offset. -/
theorem cleared_larger_characteristic {R : Type*} [CommSemiring R] (p q h : ℕ)
    [Fact q.Prime] [CharP R q] (gap : p + h = q) (c x s d : R)
    (hc : c ^ q = c) (hd : (c + x ^ q) * s = d) :
    (c + x) ^ (p * q) * d ^ h = (c + x ^ (q ^ 2)) * s ^ h := by
  calc
    _ = (c + x ^ q) ^ p * ((c + x ^ q) * s) ^ h := by
      rw [Nat.mul_comm p q, pow_mul, add_pow_char c x q, hc, hd]
    _ = (c + x ^ q) ^ (p + h) * s ^ h := by rw [mul_pow, pow_add, mul_assoc]
    _ = _ := by rw [gap, add_pow_char c (x ^ q) q, hc, ← pow_mul, pow_two]

#print axioms cleared_larger_characteristic

end ShorResearch
