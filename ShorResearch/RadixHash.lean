import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
The proof separates one visible state transition from its cumulative effect.
Google DeepMind's LEAP Knuth proof uses this organization in
`row_map_val_add_step_desc` and `iterate_val_add_total_desc`:
https://github.com/google-deepmind/superhuman/blob/cec5818b73529a492d37c2cdc09e45d21dd368a0/leap/solutions/Open-Problems/knuth-color2_solution.lean#L1699-L1779
The Cryptids engine similarly composes step soundness into chunk soundness:
https://github.com/google-deepmind/cryptids/blob/c578ca74f983c1810cab970bc25a770136309e28/BusyBeaver/Calculi/RleCarryEngine.lean#L3124-L3236
Here the local carries are observable modular residues and accumulate with
mixed-radix place values. Neither source asserts this hash identity.
-/

namespace ShorResearch

open Finset

/-- For a canonical state y and x = t*y mod q, the visible residue x mod t
determines the wrap count. v is the inverse of q modulo t. -/
theorem radix_hash_local {q t v h x y : ℤ} (hq : 0 < q) (ht : 0 < t)
    (hy₀ : 0 ≤ y) (hy : y < q) (hx : (t*y) % q = x)
    (hinv : q*v = 1+t*h) :
    t*y = x + q*((-((x % t)*v)) % t) := by
  let w := (t*y)/q
  have hstep : t*y = x + q*w := by
    have H := Int.emod_add_mul_ediv (t*y) q
    rw [hx] at H
    exact H.symm
  have hw₀ : 0 ≤ w := Int.ediv_nonneg (mul_nonneg (le_of_lt ht) hy₀) (le_of_lt hq)
  have hw : w < t := by
    dsimp [w]
    exact (Int.ediv_lt_iff_lt_mul hq).2 (mul_lt_mul_of_pos_left hy ht)
  have H : -((x % t)*v) ≡ w [ZMOD t] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨y*v - h*w - (x/t)*v, ?_⟩
    linear_combination -w*hinv - v*hstep + v*(Int.emod_add_mul_ediv x t)
  change (-((x % t)*v)) % t = w % t at H
  rw [Int.emod_eq_of_lt hw₀ hw] at H
  rwa [H]

/-- Different readouts can have different radices. Each prefix recovers
the original residue modulo the product of the radices read so far. -/
theorem mixed_radix_hash_decode {q : ℤ} (hq : 0 < q) (t v h x : ℕ → ℤ)
    (ht : ∀ i, 0 < t i) (hinv : ∀ i, q*v i = 1+t i*h i)
    (hb : ∀ i, 0 ≤ x i ∧ x i < q)
    (horbit : ∀ i, (t i*x (i+1)) % q = x i) (k : ℕ) :
    x 0 % (∏ j ∈ range k, t j) =
      (-(q * ∑ i ∈ range k, (∏ j ∈ range i, t j) *
        ((-((x i % t i)*v i)) % t i))) % (∏ j ∈ range k, t j) := by
  let w (i : ℕ) := (-((x i % t i)*v i)) % t i
  have step (i : ℕ) : t i*x (i+1) = x i + q*w i :=
    radix_hash_local hq (ht i) (hb (i+1)).1 (hb (i+1)).2 (horbit i) (hinv i)
  have total (j : ℕ) :
      (∏ a ∈ range j, t a)*x j =
        x 0 + q * ∑ i ∈ range j, (∏ a ∈ range i, t a) * w i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ, sum_range_succ]
      linear_combination (∏ a ∈ range j, t a) * step j + ih
  change x 0 ≡ -(q * ∑ i ∈ range k, (∏ j ∈ range i, t j) * w i)
    [ZMOD ∏ j ∈ range k, t j]
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-x k, by linear_combination total k⟩

/-- Constant-radix specialization for repeated use of the same hash modulus. -/
theorem radix_hash_decode {q t v h : ℤ} (hq : 0 < q) (ht : 0 < t)
    (hinv : q*v = 1+t*h) (x : ℕ → ℤ)
    (hb : ∀ i, 0 ≤ x i ∧ x i < q)
    (horbit : ∀ i, (t*x (i+1)) % q = x i) (k : ℕ) :
    x 0 % t^k =
      (-(q * ∑ i ∈ range k, t^i * ((-((x i % t)*v)) % t))) % t^k := by
  simpa using mixed_radix_hash_decode hq (fun _ => t) (fun _ => v)
    (fun _ => h) x (fun _ => ht) (fun _ => hinv) hb horbit k

#print axioms radix_hash_local
#print axioms mixed_radix_hash_decode
#print axioms radix_hash_decode

end ShorResearch
