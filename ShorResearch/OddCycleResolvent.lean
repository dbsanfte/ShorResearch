import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

namespace ShorResearch.OddCycle

open Finset

/-- Polynomial inverse on a cycle of odd length, before dividing by two. -/
theorem twice_inverse {z : ℂ} {d : ℕ} (odd : Odd d) (hz : z ^ d = 1) :
    (∑ j ∈ range d, (-z)^j) * (1 + z) = 2 := by
  have h := geom_sum_mul (-z) d
  rw [odd.neg_pow, hz] at h
  linear_combination -h

private theorem orthogonal {z : ℂ} {d : ℕ} (hz : IsPrimitiveRoot z d) (t : ℕ) :
    (∑ k ∈ range d, (z ^ t)^k) = if d ∣ t then (d : ℂ) else 0 := by
  split_ifs with h
  · have hp := (hz.pow_eq_one_iff_dvd t).mpr h
    simp [hp]
  · have hn : z ^ t ≠ 1 := fun he => h ((hz.pow_eq_one_iff_dvd t).mp he)
    have ht : (z ^ t) ^ d = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hg := geom_sum_mul (z ^ t) d
    rw [ht, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hn)

private theorem middle {j s d : ℕ} (hj : j < d) (hs : s < d) :
    d ∣ d-s+j ↔ j = s := by
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero => simp at ht; omega
    | succ t =>
      cases t with
      | zero => simp at ht; omega
      | succ t =>
        have hlo : d*2 ≤ d*(t+1+1) := Nat.mul_le_mul_left d (by omega)
        omega
  · rintro rfl
    rw [Nat.sub_add_cancel hs.le]

/-- The full, unnormalized Fourier sum is exactly half the length, with
the sign determined by the residue s. The exponent d-s represents -s. -/
theorem resolvent_trace {z : ℂ} {d s : ℕ} (hz : IsPrimitiveRoot z d)
    (odd : Odd d) (hs : s < d) :
    (∑ k ∈ range d, (z ^ k) ^ (d-s) / (1 + z^k))
        = (d : ℂ) * (-1)^s / 2 := by
  have term (k : ℕ) :
      (z ^ k) ^ (d-s) / (1+z^k) =
        (∑ j ∈ range d, (-1 : ℂ)^j * (z^(d-s+j))^k) / 2 := by
    have hp : (z^k)^d = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hi := twice_inverse odd hp
    have hn : 1+z^k ≠ 0 := by intro he; rw [he, mul_zero] at hi; norm_num at hi
    have rearr :
        (∑ j ∈ range d, (-1 : ℂ)^j * (z^(d-s+j))^k) =
              (z^k)^(d-s) * ∑ j ∈ range d, (-(z^k))^j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← neg_one_mul (z^k), mul_pow, ← mul_assoc, mul_comm ((z^k)^(d-s)),
        mul_assoc, ← pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm k]
    rw [rearr, div_eq_div_iff hn (by norm_num : (2 : ℂ) ≠ 0)]
    linear_combination -((z^k)^(d-s)) * hi
  simp_rw [term]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, orthogonal hz]
  have shrunk (j : ℕ) (hj : j ∈ range d) :
      (-1 : ℂ)^j * (if d ∣ d-s+j then (d : ℂ) else 0) =
          if j = s then (-1 : ℂ)^s * d else 0 := by
    by_cases he : j = s
    · simp [he, Nat.sub_add_cancel hs.le]
    · simp [he, (middle (mem_range.mp hj) hs).not.mpr he]
  rw [sum_congr rfl shrunk]
  simp [hs, mul_comm]

#print axioms twice_inverse
#print axioms resolvent_trace

end ShorResearch.OddCycle
