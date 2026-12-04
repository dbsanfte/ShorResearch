import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace ShorResearch

private theorem dvd_choose_below_minFac {N k : ℕ} (hk : k ≠ 0)
    (hl : k < N.minFac) : N ∣ N.choose k := by
  cases k with
  | zero => contradiction
  | succ j =>
    cases N with
    | zero => simp
    | succ n =>
      apply (Nat.coprime_of_lt_minFac hk hl).dvd_of_dvd_mul_right
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_right _ _

/-- Adding any element killed by a power no higher than the least prime
factor leaves the public Nth power unchanged. Only N = 0 in the semiring
is required, so the result passes to quotient algebras automatically. -/
theorem pow_add_small_nilpotent {R : Type*} [CommSemiring R] {N h : ℕ}
    (hN : (N : R) = 0) (hh : h ≤ N.minFac) (z u : R) (hu : u ^ h = 0) :
    (z + u)^N = z^N := by
  rw [add_comm z u, add_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    by_cases hkh : h ≤ k
    · simp [pow_eq_zero_of_le hkh hu]
    · obtain ⟨t, ht⟩ := dvd_choose_below_minFac hk (by omega : k < N.minFac)
      simp [ht, Nat.cast_mul, hN]
  · simp

/-- When S is an actual root of the ordinary fold A and x differs from S
by a small nilpotent, evaluating the ordinary remainder at S reconstructs
the complete AKS defect at x. This works with arbitrary coefficient maps
and in particular in the repeated-root quotient by A^h. -/
theorem folded_defect_at_lifted_root {B R : Type*} [CommRing B] [CommRing R]
    (f : B →+* R) (A : Polynomial B) (c : B) {N h : ℕ} (hN : (N : R) = 0)
    (hh : h ≤ N.minFac) (S x : R) (hS : A.eval₂ f S = 0)
    (hx : (x - S)^h = 0) :
    Polynomial.eval₂ f S
      (((Polynomial.C c + Polynomial.X)^N - Polynomial.X^N - Polynomial.C (c^N)) %ₘ A) =
      (f c + x)^N - x^N - (f c)^N := by
  rw [Polynomial.eval₂_modByMonic_eq_self_of_root hS]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_C, Polynomial.eval₂_X, map_pow]
  have a := pow_add_small_nilpotent hN hh (f c + S) (x - S) hx
  have b := pow_add_small_nilpotent hN hh S (x - S) hx
  rw [show f c + S + (x - S) = f c + x by ring] at a
  rw [show S + (x - S) = x by ring] at b
  rw [a,b]

/-- A public CRT exponent can be taken positive even for width one. -/
theorem exists_cyclic_lift_parameter {N m : ℕ} (hn : 0 < N) (hm : 0 < m)
    (hc : N.Coprime m) : ∃ t : ℕ, N ∣ 1 + m*t := by
  by_cases h1 : m = 1
  · exact ⟨N-1, by simp [h1, show 1+(N-1) = N by omega]⟩
  · obtain ⟨e, he0, he1⟩ := Nat.chineseRemainder hc 0 1
    have he : 0 < e := by
      by_contra! he
      have he' : e = 0 := by omega
      change e % m = 1 % m at he1
      simp [he', Nat.mod_eq_of_lt (by omega : 1 < m)] at he1
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ e by omega)).mp he1.symm
    exact ⟨t, (show 1+m*t = e by omega) ▸ Nat.modEq_zero_iff_dvd.mp he0⟩

/-- Compute the repeated cyclic fold from its ordinary remainder by the
single public substitution S = x^(1+m*t), where N divides 1+m*t. -/
theorem cyclic_fold_at_small_multiplicity {B R : Type*} [CommRing B] [CommRing R]
    (f : B →+* R) (c : B) (x : R) {N h m t : ℕ} (hN : (N : R) = 0)
    (hh : h ≤ N.minFac) (ht : N ∣ 1+m*t) (hx : (x^m-1)^h = 0) :
    Polynomial.eval₂ f (x^(1+m*t))
      (((Polynomial.C c + Polynomial.X)^N - Polynomial.X^N - Polynomial.C (c^N)) %ₘ
        (Polynomial.X^m - 1)) = (f c + x)^N - x^N - (f c)^N := by
  apply folded_defect_at_lifted_root f _ c hN hh
  · have a := pow_add_small_nilpotent hN hh (1:R) (x^m-1) hx
    have ha : (x^m)^N = 1 := by simpa using a
    obtain ⟨v, hv⟩ := ht
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one, sub_eq_zero]
    rw [← pow_mul, Nat.mul_comm (1+m*t) m, pow_mul, hv, pow_mul, ha, one_pow]
  · obtain ⟨w, hw⟩ := sub_one_dvd_pow_sub_one (x^m) t
    have eq : x-x^(1+m*t) = (-x*w)*(x^m-1) := by
      rw [pow_add, pow_one, pow_mul]
      linear_combination -x * hw
    rw [eq, mul_pow, hx, mul_zero]

#print axioms pow_add_small_nilpotent
#print axioms folded_defect_at_lifted_root
#print axioms exists_cyclic_lift_parameter
#print axioms cyclic_fold_at_small_multiplicity

end ShorResearch
