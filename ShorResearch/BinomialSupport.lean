import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.GCD.Basic

namespace ShorResearch

/-- An interior binomial coefficient that survives reduction modulo `n`
    yields a proper divisor of `n` from its index. -/
theorem factor_of_nonzero_choose_mod (n k : ℕ) (hk : 0 < k) (hkn : k < n)
    (hcoeff : n.choose k % n ≠ 0) :
    1 < k.gcd n ∧ k.gcd n < n ∧ k.gcd n ∣ n := by
  have hdiv : n ∣ n.choose k * k := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hk.trans hkn))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact ⟨i.choose j, (Nat.add_one_mul_choose_eq i j).symm⟩
  have hnontrivial : k.gcd n ≠ 1 := by
    intro hone
    have hcop : k.Coprime n := hone
    exact hcoeff (Nat.mod_eq_zero_of_dvd (hcop.symm.dvd_of_dvd_mul_right hdiv))
  have hpos := Nat.gcd_pos_of_pos_left n hk
  exact ⟨by omega, (Nat.gcd_le_left n hk).trans_lt hkn, Nat.gcd_dvd_right k n⟩

theorem fifteen_index_three :
    Nat.choose 15 3 % 15 = 5 ∧ Nat.gcd 3 15 = 3 := by decide

/-- A nonzero residue sharing a nontrivial divisor with a positive modulus
    yields a proper factor by a single gcd. -/
theorem factor_of_nonzero_residue_gcd (v n : ℕ) (hn : 0 < n)
    (hshared : 1 < v.gcd n) (hres : v % n ≠ 0) :
    1 < v.gcd n ∧ v.gcd n < n ∧ v.gcd n ∣ n := by
  have hne : v.gcd n ≠ n := by
    intro heq
    have hdvd := Nat.gcd_dvd_left v n
    rw [heq] at hdvd
    exact hres (Nat.mod_eq_zero_of_dvd hdvd)
  exact ⟨hshared, lt_of_le_of_ne (Nat.gcd_le_right v hn) hne, Nat.gcd_dvd_right v n⟩

theorem example_pivot_gcd :
    Nat.gcd 1126 404797 = 563 ∧ 404797 = 563 * 719 := by decide

#print axioms factor_of_nonzero_choose_mod
#print axioms fifteen_index_three
#print axioms factor_of_nonzero_residue_gcd
#print axioms example_pivot_gcd

end ShorResearch
