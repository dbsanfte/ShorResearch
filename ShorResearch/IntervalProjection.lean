import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.GroupTheory.OrderOfElement

namespace ShorResearch

open Polynomial
open scoped BigOperators

/-- Over any commutative ring the block product for exponents `start + j`
is one evaluation of a polynomial independent of `start`. -/
theorem interval_product_eval {R : Type*} [CommRing R]
    (u : R) (start : ℕ) (indices : Finset ℕ) :
    (∏ j ∈ indices, (C (u ^ j) * X - 1 : R[X])).eval (u ^ start) =
      ∏ j ∈ indices, (u ^ (start + j) - 1) := by
  simp [eval_prod, pow_add, mul_comm]

/-- In a prime residue field the product vanishes precisely when a
local multiplicative order divides one of the tested exponents. -/
theorem interval_product_zero {F : Type*} [Field F]
    (u : F) (start : ℕ) (indices : Finset ℕ) :
    (∏ j ∈ indices, (u ^ (start + j) - 1)) = 0 ↔
      ∃ j ∈ indices, orderOf u ∣ start + j := by
  simp only [Finset.prod_eq_zero_iff, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

#print axioms interval_product_eval
#print axioms interval_product_zero

end ShorResearch
