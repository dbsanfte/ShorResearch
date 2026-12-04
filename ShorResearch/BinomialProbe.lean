import Mathlib.Data.Nat.Factorization.Basic
import ShorResearch.BinomialThinning
import ShorResearch.Common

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
  have hthin := signed_choose_prime_power_thinning hp (by omega : 0 < n + 1) hd hm k
  rw [Nat.add_sub_cancel] at hthin
  rw [hthin]
  by_cases hlt : k < p
  · simp [hlt, Nat.div_eq_of_lt hlt]
  · have hq : k / p = 1 := by
      have h1 : 1 ≤ k / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
      have h2 : k / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega)
      omega
    have hpos : 1 ≤ (n + 1) / p :=
      (Nat.le_div_iff_mul_le hp.pos).2 (by simpa using Nat.le_of_dvd (Nat.succ_pos n) hd)
    rw [hq, ite_eq_right hlt, pow_one, Nat.choose_one_right, Nat.cast_sub hpos, Nat.cast_one]
    ring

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
      have hz := (ZMod.natCast_eq_zero_iff _ _).2
        (dvd_choose_below_minFac (Nat.succ_ne_zero j) below)
      rw [signed_choose_step, hz, mul_zero, sub_zero, ih (by omega)]

#print axioms signed_choose_prime_power_prefix
#print axioms signed_choose_local_threshold
#print axioms signed_choose_global_threshold

end ShorResearch
