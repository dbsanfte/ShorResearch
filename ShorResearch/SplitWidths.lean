import Mathlib.FieldTheory.Finite.Basic
import ShorResearch.Common

namespace ShorResearch

open Polynomial

/-- When the width divides `p - 1` and `n ≡ 1` modulo `p - 1`, the entire
binomial defect vanishes after folding, for every offset in the prime field. -/
theorem split_width_dvd_binomial_defect (p m n : ℕ) [Fact p.Prime] (c : ZMod p)
    (hn : 0 < n) (hm : m ∣ p - 1) (hexp : p - 1 ∣ n - 1) :
    (X ^ m - 1 : (ZMod p)[X]) ∣ (X + C c) ^ n - X ^ n - C (c ^ n) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hwidth : (X ^ m - 1 : (ZMod p)[X]) ∣ X ^ p - X := by
    rw [pow_sub_self_eq X hp]
    exact dvd_mul_of_dvd_left (pow_sub_one_dvd_pow_sub_one X hm) X
  have hshift : (X + C c : (ZMod p)[X]) ^ p - (X + C c) = X ^ p - X := by
    rw [add_pow_char X (C c) p, ← C_pow, ZMod.pow_card]
    abel
  have ha := pow_sub_self_dvd (X + C c) hp hn hexp
  rw [hshift] at ha
  have hb := pow_sub_self_dvd (X : (ZMod p)[X]) hp hn hexp
  have hc := pow_sub_self_dvd c hp hn hexp
  rw [ZMod.pow_card, sub_self, zero_dvd_iff, sub_eq_zero] at hc
  have hd := hwidth.trans (dvd_sub ha hb)
  rw [hc]
  convert hd using 1
  abel

#print axioms split_width_dvd_binomial_defect

end ShorResearch
