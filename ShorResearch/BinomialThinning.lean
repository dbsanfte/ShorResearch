import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ShorResearch

private def signedEntry (N k : ℕ) : ℤ := (-1)^k * ((N-1).choose k : ℕ)

private theorem signedEntry_step {N : ℕ} (hN : 0 < N) (k : ℕ) :
    signedEntry N (k+1) * (k+1 : ℤ) =
      signedEntry N k * ((k+1 : ℤ) - N) := by
  by_cases hk : k ≤ N-1
  · have h := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq (N-1) k)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at h
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h
    simp only [signedEntry, pow_succ]
    linear_combination -((-1 : ℤ)^k) * h
  · simp [signedEntry, Nat.choose_eq_zero_of_lt (by omega : N-1 < k),
      Nat.choose_eq_zero_of_lt (by omega : N-1 < k+1)]

/-- Exact integer product invariant. The witnesses u,v are the cumulative
products of j-N and j over j not divisible by p. At divisible indices the
common factor cancels in the integers, before any modular reduction. -/
private theorem signedEntry_witness {p e M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (he : p^e ∣ p*M) (k : ℕ) :
    ∃ u v : ℤ, IsUnit (v : ZMod (p^e)) ∧ (u : ZMod (p^e)) = (v : ZMod (p^e)) ∧
      signedEntry (p*M) k * v = signedEntry M (k/p) * u := by
  induction k with
  | zero => exact ⟨1, 1, by simp, rfl, by simp [signedEntry]⟩
  | succ k ih =>
    obtain ⟨u, v, hv, huv, hi⟩ := ih
    have big := signedEntry_step (Nat.mul_pos hp.pos hM) k
    push_cast at big
    by_cases hdiv : p ∣ k+1
    · have hq : (k+1)/p = k/p+1 := by simp [Nat.succ_div, hdiv]
      have hkp : k+1 = (k/p+1)*p := by rw [← hq, Nat.div_mul_cancel hdiv]
      have hcast : (k : ℤ)+1 = ((k/p : ℕ)+1 : ℤ)*p := by exact_mod_cast hkp
      have small := signedEntry_step hM (k/p)
      refine ⟨u, v, hv, huv, ?_⟩
      rw [hq]
      apply mul_right_cancel₀ (show (k : ℤ)+1 ≠ 0 by omega)
      calc
        _ = (signedEntry (p*M) k * v)*((k+1 : ℤ) - (p:ℤ)*M) := by
          linear_combination v * big
        _ = (signedEntry M (k/p) * u)*((k+1 : ℤ) - (p:ℤ)*M) := by rw [hi]
        _ = _ := by rw [hcast]; linear_combination -((p:ℤ)*u) * small
    · have hq : (k+1)/p = k/p := by simp [Nat.succ_div, hdiv]
      have hj : IsUnit ((k+1 : ℕ) : ZMod (p^e)) :=
        (ZMod.isUnit_iff_coprime _ _).2 (hp.coprime_pow_of_not_dvd hdiv)
      have hcast : ((p:ZMod (p^e))*M) = 0 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 he
      refine ⟨u*((k+1 : ℤ)-(p:ℤ)*M), v*(k+1 : ℤ), ?_, ?_, ?_⟩
      · push_cast
        exact hv.mul (by simpa using hj)
      · push_cast
        rw [huv, hcast, sub_zero]
      · rw [hq]
        linear_combination v * big + ((k+1 : ℤ)-(p:ℤ)*M) * hi

/-- At every index (including all k<N), a signed binomial coefficient
modulo p^e is precisely the signed coefficient of the smaller instance
at floor(k/p). The prime power need only divide N. -/
theorem signed_choose_prime_power_thinning {N p e : ℕ} (hp : p.Prime)
    (hn : 0 < N) (hd : p ∣ N) (he : p^e ∣ N) (k : ℕ) :
    (-1 : ZMod (p^e))^k * (N-1).choose k =
      (-1 : ZMod (p^e))^(k/p) * (N/p-1).choose (k/p) := by
  obtain ⟨M, rfl⟩ := hd
  have hM : 0 < M := Nat.pos_of_mul_pos_left hn
  obtain ⟨u, v, hv, huv, hi⟩ := signedEntry_witness hp hM he k
  have eq := congrArg (fun z : ℤ => (z : ZMod (p^e))) hi
  simp only [Int.cast_mul] at eq
  rw [huv] at eq
  have H := hv.mul_right_cancel eq
  simpa [signedEntry, Nat.mul_div_cancel_left _ hp.pos] using H

#print axioms signed_choose_prime_power_thinning

end ShorResearch
