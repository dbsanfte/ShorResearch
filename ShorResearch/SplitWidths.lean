import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic

namespace ShorResearch

open Polynomial

private theorem power_minus_one_dvd {R : Type*} [CommRing R] (x : R)
    {m n : ℕ} (h : m ∣ n) : x ^ m - 1 ∣ x ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  simpa only [pow_mul] using sub_one_dvd_pow_sub_one (x ^ m) k

private theorem factor_power_minus_self {R : Type*} [CommRing R] (x : R)
    {n : ℕ} (hn : 0 < n) : x ^ n - x = (x ^ (n - 1) - 1) * x := by
  rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hn]

private theorem power_minus_self_dvd {R : Type*} [CommRing R] (x : R)
    {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (h : p - 1 ∣ n - 1) :
    x ^ p - x ∣ x ^ n - x := by
  rw [factor_power_minus_self x hp, factor_power_minus_self x hn]
  exact mul_dvd_mul_right (power_minus_one_dvd x h) x

/-- When the width divides `p - 1` and `n ≡ 1` modulo `p - 1`, the entire
binomial defect vanishes after folding, for every offset in the prime field. -/
theorem split_width_dvd_binomial_defect (p m n : ℕ) [Fact p.Prime] (c : ZMod p)
    (hn : 0 < n) (hm : m ∣ p - 1) (hexp : p - 1 ∣ n - 1) :
    (X ^ m - 1 : (ZMod p)[X]) ∣ (X + C c) ^ n - X ^ n - C (c ^ n) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hwidth : (X ^ m - 1 : (ZMod p)[X]) ∣ X ^ p - X := by
    rw [factor_power_minus_self X hp]
    exact dvd_mul_of_dvd_left (power_minus_one_dvd X hm) X
  have hshift : (X + C c : (ZMod p)[X]) ^ p - (X + C c) = X ^ p - X := by
    rw [add_pow_char X (C c) p, ← C_pow, ZMod.pow_card]
    abel
  have ha := power_minus_self_dvd (X + C c) hp hn hexp
  rw [hshift] at ha
  have hb := power_minus_self_dvd (X : (ZMod p)[X]) hp hn hexp
  have hc := power_minus_self_dvd c hp hn hexp
  rw [ZMod.pow_card, sub_self, zero_dvd_iff, sub_eq_zero] at hc
  have hd := hwidth.trans (dvd_sub ha hb)
  rw [hc]
  convert hd using 1
  abel

#print axioms split_width_dvd_binomial_defect

end ShorResearch
