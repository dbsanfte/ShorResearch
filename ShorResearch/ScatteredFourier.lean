import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace ShorResearch

open Finset

/-- A lag on a cyclic grid has two possible signed displacements. The
formula counts their contributions to the sum of any function of the lag. -/
theorem cyclic_lag_sum {A : Type*} [AddCommMonoid A] (f : ℤ → A)
    {Q d : ℕ} (hd : d ≤ Q) :
    (∑ x ∈ range Q, f (((x + d) % Q : ℕ) - (x : ℤ))) =
      (Q-d) • f d + d • f ((d : ℤ) - Q) := by
  let g (x : ℕ) := f (((x+d) % Q : ℕ) - (x : ℤ))
  change (∑ x ∈ range Q, g x) = _
  have split := sum_range_add g (Q-d) d
  rw [Nat.sub_add_cancel hd] at split
  rw [split]
  congr 1
  · calc
      _ = ∑ x ∈ range (Q-d), f (d : ℤ) := by
        apply sum_congr rfl
        intro x hx
        have hx' := mem_range.mp hx
        have hlt : x + d < Q := by omega
        dsimp only [g]
        rw [Nat.mod_eq_of_lt hlt, Nat.cast_add]
        congr 1
        omega
      _ = _ := by simp
  · calc
      _ = ∑ x ∈ range d, f ((d : ℤ) - Q) := by
        apply sum_congr rfl
        intro x hx
        have hx' := mem_range.mp hx
        have hxd : Q - d + x + d = x + Q := by omega
        have hmod : (Q-d+x+d) % Q = x := by
          rw [hxd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        dsimp only [g]
        rw [hmod]
        congr 1
        omega
      _ = _ := by simp

/-- The exact unnormalized autocorrelation of the work labels used by
order finding. This holds for every element of any group and every grid. -/
theorem work_label_cyclic_count {G : Type*} [Group G] [DecidableEq G]
    (a : G) {Q d : ℕ} (hd : d ≤ Q) :
    (∑ x ∈ range Q, if a ^ ((x+d) % Q) = a ^ x then 1 else 0) =
      (Q-d) * (if a ^ d = 1 then 1 else 0) +
      d * (if a ^ (Q-d) = 1 then 1 else 0) := by
  have h := cyclic_lag_sum (fun z : ℤ => if a ^ z = 1 then (1 : ℕ) else 0) hd
  have hneg : (d : ℤ) - Q = -((Q-d : ℕ) : ℤ) := by omega
  simpa only [zpow_sub, zpow_natCast, mul_inv_eq_one, hneg, zpow_neg,
    inv_eq_one, nsmul_eq_mul, Nat.cast_id] using h

/-- The character sum of a binary cylinder parametrized by the subsets
of its free positions factors into one binomial per free position. The
offset is the value of its fixed bits. Taking z to be any root of unity
then yields the corresponding unnormalized cyclic Fourier coefficient. -/
theorem cylinder_character_product {R : Type*} [CommSemiring R]
    (z : R) (offset : ℕ) (free : Finset ℕ) :
    (∑ mask ∈ free.powerset, z ^ (offset + ∑ j ∈ mask, 2^j)) =
      z ^ offset * ∏ j ∈ free, (1 + z ^ (2^j)) := by
  rw [prod_one_add, mul_sum]
  apply sum_congr rfl
  intro mask _
  rw [pow_add, prod_pow_eq_pow_sum]

#print axioms cyclic_lag_sum
#print axioms work_label_cyclic_count
#print axioms cylinder_character_product

end ShorResearch
