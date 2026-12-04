import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ShorResearch

private theorem signed_choose_step (n j m : ℕ) :
    (-1 : ZMod m)^(j+1) * n.choose (j+1) =
      (-1 : ZMod m)^j * n.choose j - (-1 : ZMod m)^j * (n+1).choose (j+1) := by
  rw [pow_succ, Nat.choose_succ_succ, Nat.cast_add]
  ring

/-- For every prime power p^e dividing N=n+1, the signed coefficient of
(1-X)^(N-1) takes exactly the indicated two local values below index 2p.
No assumption that N is squarefree, or even that p is its least divisor. -/
theorem signed_choose_prime_power_prefix {p e n : ℕ} (hp : p.Prime)
    (hd : p ∣ n+1) (hm : p^e ∣ n+1) (k : ℕ) (hk : k < 2*p) :
    (-1 : ZMod (p^e))^k * n.choose k =
      if k < p then 1 else 1 - (((n+1)/p : ℕ) : ZMod (p^e)) := by
  induction k with
  | zero => simp [hp.pos]
  | succ j ih =>
    have hj : j < 2*p := by omega
    have prev := ih hj
    rw [signed_choose_step]
    by_cases he : j+1 = p
    · have hjp : j < p := by omega
      simp only [hjp, ↓reduceIte] at prev
      have top : (n+1).choose (j+1) = ((n+1)/p) * n.choose j := by
        apply Nat.eq_of_mul_eq_mul_right (show 0 < j+1 by omega)
        calc
          _ = (n+1)*n.choose j := (Nat.add_one_mul_choose_eq n j).symm
          _ = _ := by
            rw [he]
            calc
              _ = (((n+1)/p)*p)*n.choose j := by rw [Nat.div_mul_cancel hd]
              _ = _ := by ring
      rw [top, Nat.cast_mul]
      simp only [show ¬ j+1 < p by omega, ↓reduceIte]
      linear_combination (1 - (((n+1)/p : ℕ) : ZMod (p^e))) * prev
    · have hnot : ¬p ∣ j+1 := by
        rintro ⟨w, hw⟩
        have hw' : w < 2 := by
          by_contra! H
          have bad := Nat.mul_le_mul_left p H
          omega
        interval_cases w <;> simp_all
      have hdiv : p^e ∣ (n+1).choose (j+1)*(j+1) := by
        rw [← Nat.add_one_mul_choose_eq]
        exact dvd_mul_of_dvd_left hm _
      have hcop := hp.coprime_pow_of_not_dvd (m := e) hnot
      have hz := (ZMod.natCast_eq_zero_iff _ _).2 (hcop.symm.dvd_of_dvd_mul_right hdiv)
      rw [hz, mul_zero, sub_zero, prev]
      by_cases hjp : j < p <;> simp [hjp, show j+1 < p ↔ j < p by omega]

/-- A single equality bit on the exact local prime-power factor changes
at p and stays changed throughout the rest of this interval. -/
theorem signed_choose_local_threshold {p e n : ℕ} (hp : p.Prime)
    (hd : p ∣ n+1) (hm : p^e ∣ n+1) (hexact : ¬p^e ∣ (n+1)/p)
    (k : ℕ) (hk : k < 2*p) :
    (-1 : ZMod (p^e))^k * n.choose k = 1 ↔ k < p := by
  rw [signed_choose_prime_power_prefix hp hd hm k hk]
  by_cases h : k < p <;> simp [h, ZMod.natCast_eq_zero_iff, hexact]

/-- The actual equality query over the public modulus changes at its least
prime factor and stays changed until twice that factor. -/
theorem signed_choose_global_threshold {n : ℕ} (hn : 1 < n+1) (k : ℕ)
    (hk : k < 2*(n+1).minFac) :
    (-1 : ZMod (n+1))^k * n.choose k = 1 ↔ k < (n+1).minFac := by
  constructor
  · intro equal
    let p := (n+1).minFac
    let e := (n+1).factorization p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ n+1 := Nat.minFac_dvd _
    have hm : p^e ∣ n+1 := Nat.ordProj_dvd _ _
    have hexact : ¬p^e ∣ (n+1)/p := by
      intro h
      have H := (Nat.dvd_div_iff_mul_dvd hd).1 h
      rw [← pow_succ'] at H
      exact Nat.pow_succ_factorization_not_dvd (by omega) hp H
    apply (signed_choose_local_threshold hp hd hm hexact k hk).1
    have H := congrArg (ZMod.castHom hm (ZMod (p^e))) equal
    simpa only [map_mul, map_pow, map_neg, map_one, map_natCast] using H
  · intro below
    clear hk
    induction k with
    | zero => simp
    | succ j ih =>
      have cop := Nat.coprime_of_lt_minFac (Nat.succ_ne_zero j) below
      have hdiv : n+1 ∣ (n+1).choose (j+1)*(j+1) := by
        rw [← Nat.add_one_mul_choose_eq]
        exact dvd_mul_right _ _
      have hz := (ZMod.natCast_eq_zero_iff _ _).2 (cop.dvd_of_dvd_mul_right hdiv)
      rw [signed_choose_step, hz, mul_zero, sub_zero, ih (by omega)]

#print axioms signed_choose_prime_power_prefix
#print axioms signed_choose_local_threshold
#print axioms signed_choose_global_threshold

end ShorResearch
