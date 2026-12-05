import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Consecutive-modulus multiplication wires, depth-three projections, and mod-2 proof barriers

This module formalizes three sets of exact results:

1. **Consecutive-modulus zero-carry wire and soundness theorems**: exact wire-count and
   maximum-degree bounds (`T * consecutiveWires T m < (10 * T + 16) * m` and the
   fourth-power degree bound giving `< 10.0625 * m` wires at degree `≤ 33 * m^(3/4)`),
   the consecutive-product divisibility identity `∏_{a=0}^d (U - a) ∣ d! * lcm_{a=0}^d (U - a)`,
   bounded integer recovery from modular congruences, and the full consecutive-moduli
   soundness theorem.
2. **Linear-width depth-three arithmetic projections**: inner product modulo two from a
   single middle bit of base-`R` packed multiplication, and linear-width `MOD 3`
   projections into a single bit of binary multiplication and modular-exponentiation LSB.
3. **Carry-free `F_2` proof-complexity barrier**: over `ZMod 2`, the carry-free factoring
   equation `A(x) * B(y) = N` for any odd `N` collapses to `x 0 * y 0 = 1` and admits
   exactly `2 ^ (2 * n - 2)` Boolean solutions (`64` at `n = 4`).
-/

namespace ShorResearch.ConsecutiveModuliAndProofBarriers

open Finset

/-! ## Section 1: Consecutive-modulus zero-carry wire, degree, and soundness theorems -/

private theorem log_cost_le_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Boolean edge ledger of the scale-`T` consecutive-modulus zero-carry multiplication network
for `m`-bit operands. Below `16 * T` it uses the direct `4 * m`-bit multiplication predicate. -/
def consecutiveWires (T m : ℕ) : ℕ :=
  let k := Nat.log 2 (m / T) / 4
  let u := 2 ^ k
  let h := u ^ 2
  let b := (m + h - 1) / h + 2
  if m < 16 * T then 4 * m else 4 * m + 2 * h * (3 * b + 4 * (u * (k + 1)))

/-- Maximum predicate degree bound of the scale-`T` consecutive-modulus multiplication network
for `m`-bit operands. -/
def consecutiveMaxDegree (T m : ℕ) : ℕ :=
  let k := Nat.log 2 (m / T) / 4
  let u := 2 ^ k
  let h := u ^ 2
  let b := (m + h - 1) / h + 2
  if m < 16 * T then 4 * m else 4 * u * (b + u * (k + 1))

/-- For every positive scale `T` and width `m`, the consecutive-modulus wire ledger satisfies
`T * consecutiveWires T m < (10 * T + 16) * m`. -/
theorem consecutive_wires_budget (T m : ℕ) (hT : 0 < T) (hm : 0 < m) :
    T * consecutiveWires T m < (10 * T + 16) * m := by
  let k := Nat.log 2 (m / T) / 4
  let u := 2 ^ k
  let h := u ^ 2
  let b := (m + h - 1) / h + 2
  change T * (if m < 16 * T then 4 * m else 4 * m + 2 * h * (3 * b + 4 * (u * (k + 1)))) < _
  split
  · nlinarith only [hT, hm]
  · rename_i ht
    have hn16 : 16 ≤ m / T := (Nat.le_div_iff_mul_le hT).2 (by omega)
    have hn : m / T ≠ 0 := by omega
    have hlog : 4 ≤ Nat.log 2 (m / T) :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn).2 (show 2 ^ 4 ≤ m / T by omega)
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hu : 2 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hh : 4 ≤ h := by dsimp [h]; nlinarith only [hu]
    have hk4 : 4 * k ≤ Nat.log 2 (m / T) := by dsimp [k]; omega
    have hp : 2 ^ (4 * k) ≤ 2 ^ Nat.log 2 (m / T) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hk4
    have hw : 2 ^ Nat.log 2 (m / T) ≤ m / T := Nat.pow_log_le_self 2 hn
    have heq : h ^ 2 = 2 ^ (4 * k) := by dsimp [h, u]; ring_nf
    have hs : h ^ 2 * T ≤ m := (Nat.le_div_iff_mul_le hT).1 (by omega)
    have hx := Nat.div_mul_le_self (m + h - 1) h
    rw [Nat.mul_comm] at hx
    have hb : h * b < m + 3 * h := by
      dsimp [b]
      nlinarith only [hx, hh, Nat.sub_add_cancel (show 1 ≤ m + h by omega)]
    have he : u * (k + 1) ≤ h := by
      simpa [h, pow_two] using Nat.mul_le_mul_left u (log_cost_le_pow k)
    have cap : 4 * m + 2 * h * (3 * b + 4 * (u * (k + 1))) < 10 * m + 16 * h ^ 2 := by
      nlinarith only [hb, Nat.mul_le_mul_left h he, Nat.mul_le_mul_left h hh]
    nlinarith only [Nat.mul_lt_mul_of_pos_left cap hT, hs]

/-- At scale `T = 32`, the consecutive-modulus wire count is strictly below `10.5 * m`. -/
theorem consecutive_wires_32_lt {m : ℕ} (hm : 0 < m) :
    2 * consecutiveWires 32 m < 21 * m := by
  have hx := consecutive_wires_budget 32 m (by decide) hm
  omega

/-- At scale `T = 256`, the consecutive-modulus wire count is strictly below `10.0625 * m`. -/
theorem consecutive_wires_256_lt {m : ℕ} (hm : 0 < m) :
    16 * consecutiveWires 256 m < 161 * m := by
  have hx := consecutive_wires_budget 256 m (by decide) hm
  omega

/-- At scale `T = 2048`, the consecutive-modulus wire count is strictly below `10.0078125 * m`. -/
theorem consecutive_wires_2048_lt {m : ℕ} (hm : 0 < m) :
    128 * consecutiveWires 2048 m < 1281 * m := by
  have hx := consecutive_wires_budget 2048 m (by decide) hm
  omega

/-- The operand-stripe, output-stripe, and checker predicate degrees are all bounded by
`4 * u * (b + e)` where `F = b + e` and `H = b + 2 * e`. -/
theorem consecutive_predicate_degrees_le (u b e : ℕ) :
    let F := b + e
    let H := b + 2 * e
    u * b + 2 * u * F ≤ 4 * u * (b + e) ∧
      2 * u * b + 2 * u * H = 4 * u * (b + e) ∧
      u * (2 * F + H) ≤ 4 * u * (b + e) := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Fourth-power maximum-degree bound for the scale-`T` consecutive-modulus network:
for all `0 < T` and `0 < m`, `T^3 * Δ^4 < 16 * (4 * T + 7)^4 * m^3`. -/
theorem consecutive_degree_bound (T m : ℕ) (hT : 0 < T) (hm : 0 < m) :
    T ^ 3 * consecutiveMaxDegree T m ^ 4 < 16 * (4 * T + 7) ^ 4 * m ^ 3 := by
  let k := Nat.log 2 (m / T) / 4
  let u := 2 ^ k
  let h := u ^ 2
  let b := (m + h - 1) / h + 2
  change T ^ 3 * (if m < 16 * T then 4 * m else 4 * u * (b + u * (k + 1))) ^ 4 < _
  split
  · rename_i hmT
    have hpos1 : 0 < 256 * T ^ 3 := by positivity
    have hpos2 : 0 < m ^ 3 := by positivity
    calc
      T ^ 3 * (4 * m) ^ 4 = (256 * T ^ 3 * m) * m ^ 3 := by ring
      _ < (256 * T ^ 3 * (16 * T)) * m ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hmT hpos1) hpos2
      _ = 16 * (4 * T) ^ 4 * m ^ 3 := by ring
      _ ≤ 16 * (4 * T + 7) ^ 4 * m ^ 3 := by gcongr; omega
  · rename_i ht
    have hn16 : 16 ≤ m / T := (Nat.le_div_iff_mul_le hT).2 (by omega)
    have hn : m / T ≠ 0 := by omega
    have hlog : 4 ≤ Nat.log 2 (m / T) :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn).2 (show 2 ^ 4 ≤ m / T by omega)
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hu : 2 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hh : 4 ≤ h := by dsimp [h]; nlinarith only [hu]
    have hk4 : 4 * k ≤ Nat.log 2 (m / T) := by dsimp [k]; omega
    have hp : 2 ^ (4 * k) ≤ 2 ^ Nat.log 2 (m / T) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hk4
    have hw : 2 ^ Nat.log 2 (m / T) ≤ m / T := Nat.pow_log_le_self 2 hn
    have heq : h ^ 2 = 2 ^ (4 * k) := by dsimp [h, u]; ring_nf
    have hs : h ^ 2 * T ≤ m := (Nat.le_div_iff_mul_le hT).1 (by omega)
    have hlog_hi : Nat.log 2 (m / T) + 1 ≤ 4 * k + 4 := by dsimp [k]; omega
    have hdiv_lt : m / T < 16 * u ^ 4 := by
      have h1 : m / T < 2 ^ (Nat.log 2 (m / T) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m / T)
      have h2 : 2 ^ (Nat.log 2 (m / T) + 1) ≤ 2 ^ (4 * k + 4) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hlog_hi
      have h3 : 2 ^ (4 * k + 4) = 16 * u ^ 4 := by dsimp [u]; ring_nf
      omega
    have hm_lt : m < 16 * T * u ^ 4 := by
      have hdivmod := Nat.div_add_mod m T
      have hmod := Nat.mod_lt m hT
      have hle : m / T + 1 ≤ 16 * u ^ 4 := hdiv_lt
      nlinarith only [hdivmod, hmod, Nat.mul_le_mul_left T hle]
    have hx := Nat.div_mul_le_self (m + h - 1) h
    rw [Nat.mul_comm] at hx
    have hb : h * b < m + 3 * h := by
      dsimp [b]
      nlinarith only [hx, hh, Nat.sub_add_cancel (show 1 ≤ m + h by omega)]
    have he : u * (k + 1) ≤ h := by
      simpa [h, pow_two] using Nat.mul_le_mul_left u (log_cost_le_pow k)
    let Δ := 4 * u * (b + u * (k + 1))
    have huΔ : u * Δ < 4 * m + 7 * h ^ 2 := by
      have hmul : u * Δ = 4 * (h * b) + 4 * (h * (u * (k + 1))) := by dsimp [Δ, h]; ring
      nlinarith only [hmul, hb, Nat.mul_le_mul_left h he, Nat.mul_le_mul_left h hh]
    have hTuΔ : T * u * Δ < (4 * T + 7) * m := by
      have h1 := Nat.mul_lt_mul_of_pos_left huΔ hT
      nlinarith only [h1, hs]
    have hpow : (T * u * Δ) ^ 4 < ((4 * T + 7) * m) ^ 4 :=
      Nat.pow_lt_pow_left hTuΔ (by decide)
    have hΔpos : 0 < Δ := by
      have hbpos : 0 < b := Nat.add_pos_right _ (by decide)
      exact Nat.mul_pos (by omega) (Nat.add_pos_left hbpos _)
    have hstep1 : T ^ 3 * Δ ^ 4 * m < T ^ 3 * Δ ^ 4 * (16 * T * u ^ 4) :=
      Nat.mul_lt_mul_of_pos_left hm_lt (by positivity)
    have hstep2 : T ^ 3 * Δ ^ 4 * (16 * T * u ^ 4) = 16 * (T * u * Δ) ^ 4 := by ring
    have hstep3 : 16 * (T * u * Δ) ^ 4 < 16 * ((4 * T + 7) * m) ^ 4 :=
      Nat.mul_lt_mul_of_pos_left hpow (by decide)
    have hstep4 : 16 * ((4 * T + 7) * m) ^ 4 = (16 * (4 * T + 7) ^ 4 * m ^ 3) * m := by ring
    have hcombined : T ^ 3 * Δ ^ 4 * m < (16 * (4 * T + 7) ^ 4 * m ^ 3) * m := by
      omega
    exact Nat.lt_of_mul_lt_mul_right hcombined

/-- At scale `T = 32`, the maximum degree satisfies `Δ^4 < 22^4 * m^3` (i.e. `Δ < 22 * m^(3/4)`). -/
theorem consecutive_degree_32_lt {m : ℕ} (hm : 0 < m) :
    consecutiveMaxDegree 32 m ^ 4 < 22 ^ 4 * m ^ 3 := by
  have h := consecutive_degree_bound 32 m (by decide) hm
  have hc : 16 * (4 * 32 + 7) ^ 4 ≤ 32 ^ 3 * 22 ^ 4 := by norm_num
  have hle : 16 * (4 * 32 + 7) ^ 4 * m ^ 3 ≤ 32 ^ 3 * (22 ^ 4 * m ^ 3) := by
    calc
      16 * (4 * 32 + 7) ^ 4 * m ^ 3 ≤ 32 ^ 3 * 22 ^ 4 * m ^ 3 :=
        Nat.mul_le_mul_right (m ^ 3) hc
      _ = 32 ^ 3 * (22 ^ 4 * m ^ 3) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h hle)

/-- At scale `T = 256`, the maximum degree satisfies `Δ^4 < 33^4 * m^3` (i.e. `Δ < 33 * m^(3/4)`). -/
theorem consecutive_degree_256_lt {m : ℕ} (hm : 0 < m) :
    consecutiveMaxDegree 256 m ^ 4 < 33 ^ 4 * m ^ 3 := by
  have h := consecutive_degree_bound 256 m (by decide) hm
  have hc : 16 * (4 * 256 + 7) ^ 4 ≤ 256 ^ 3 * 33 ^ 4 := by norm_num
  have hle : 16 * (4 * 256 + 7) ^ 4 * m ^ 3 ≤ 256 ^ 3 * (33 ^ 4 * m ^ 3) := by
    calc
      16 * (4 * 256 + 7) ^ 4 * m ^ 3 ≤ 256 ^ 3 * 33 ^ 4 * m ^ 3 :=
        Nat.mul_le_mul_right (m ^ 3) hc
      _ = 256 ^ 3 * (33 ^ 4 * m ^ 3) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h hle)

/-- At scale `T = 2048`, the maximum degree satisfies `Δ^4 < 54^4 * m^3` (i.e. `Δ < 54 * m^(3/4)`). -/
theorem consecutive_degree_2048_lt {m : ℕ} (hm : 0 < m) :
    consecutiveMaxDegree 2048 m ^ 4 < 54 ^ 4 * m ^ 3 := by
  have h := consecutive_degree_bound 2048 m (by decide) hm
  have hc : 16 * (4 * 2048 + 7) ^ 4 ≤ 2048 ^ 3 * 54 ^ 4 := by norm_num
  have hle : 16 * (4 * 2048 + 7) ^ 4 * m ^ 3 ≤ 2048 ^ 3 * (54 ^ 4 * m ^ 3) := by
    calc
      16 * (4 * 2048 + 7) ^ 4 * m ^ 3 ≤ 2048 ^ 3 * 54 ^ 4 * m ^ 3 :=
        Nat.mul_le_mul_right (m ^ 3) hc
      _ = 2048 ^ 3 * (54 ^ 4 * m ^ 3) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h hle)

private theorem partial_fraction_consecutive (d : ℕ) :
    ∀ (x : ℚ), (∀ a ∈ range (d + 1), x - (a : ℚ) ≠ 0) →
      (d.factorial : ℚ) / (∏ a ∈ range (d + 1), (x - (a : ℚ))) =
        ∑ a ∈ range (d + 1),
          ((-1 : ℚ) ^ (d - a) * (Nat.choose d a : ℚ)) / (x - (a : ℚ)) := by
  induction d with
  | zero =>
    intro x _
    simp
  | succ d ih =>
    intro x hx
    have hshift : ∀ a ∈ range (d + 1), (x - 1) - (a : ℚ) ≠ 0 := by
      intro a ha
      have hmem : a + 1 ∈ range (d + 2) := mem_range.mpr (by have := mem_range.mp ha; omega)
      have hne := hx (a + 1) hmem
      have heq : (x - 1) - (a : ℚ) = x - ((a + 1 : ℕ) : ℚ) := by push_cast; ring
      rwa [heq]
    have hbase : ∀ a ∈ range (d + 1), x - (a : ℚ) ≠ 0 :=
      fun a ha => hx a (mem_range.mpr (by have := mem_range.mp ha; omega))
    have hP1 : ∏ a ∈ range (d + 1), ((x - 1) - (a : ℚ)) ≠ 0 := prod_ne_zero_iff.mpr hshift
    have hP0 : ∏ a ∈ range (d + 1), (x - (a : ℚ)) ≠ 0 := prod_ne_zero_iff.mpr hbase
    have hx0 : x ≠ 0 := by simpa using hx 0 (mem_range.mpr (by omega))
    have hxd1 : x - ((d + 1 : ℕ) : ℚ) ≠ 0 := hx (d + 1) (mem_range.mpr (by omega))
    have hprod_left : ∏ a ∈ range (d + 2), (x - (a : ℚ)) =
        x * ∏ a ∈ range (d + 1), ((x - 1) - (a : ℚ)) := by
      rw [prod_range_succ' (fun a => x - (a : ℚ)) (d + 1)]
      simp only [Nat.cast_zero, sub_zero, mul_comm]
      congr 1
      apply prod_congr rfl
      intro a _
      push_cast
      ring
    have hprod_right : ∏ a ∈ range (d + 2), (x - (a : ℚ)) =
        (∏ a ∈ range (d + 1), (x - (a : ℚ))) * (x - ((d + 1 : ℕ) : ℚ)) :=
      prod_range_succ (fun a => x - (a : ℚ)) (d + 1)
    have hlhs : ((d + 1).factorial : ℚ) / (∏ a ∈ range (d + 2), (x - (a : ℚ))) =
        (d.factorial : ℚ) / (∏ a ∈ range (d + 1), ((x - 1) - (a : ℚ))) -
          (d.factorial : ℚ) / (∏ a ∈ range (d + 1), (x - (a : ℚ))) := by
      have hP2 : ∏ a ∈ range (d + 2), (x - (a : ℚ)) ≠ 0 := prod_ne_zero_iff.mpr hx
      have hrel : x * ∏ a ∈ range (d + 1), ((x - 1) - (a : ℚ)) =
          (∏ a ∈ range (d + 1), (x - (a : ℚ))) * (x - ((d + 1 : ℕ) : ℚ)) :=
        hprod_left.symm.trans hprod_right
      rw [div_sub_div _ _ hP1 hP0, div_eq_div_iff hP2 (mul_ne_zero hP1 hP0)]
      calc
        ((d + 1).factorial : ℚ) *
            ((∏ a ∈ range (d + 1), ((x - 1) - (a : ℚ))) *
              ∏ a ∈ range (d + 1), (x - (a : ℚ)))
            = (d.factorial : ℚ) * ((d + 1 : ℕ) : ℚ) *
              (∏ a ∈ range (d + 1), ((x - 1) - (a : ℚ))) *
              (∏ a ∈ range (d + 1), (x - (a : ℚ))) := by
              rw [Nat.factorial_succ]; push_cast; ring
        _ = (d.factorial : ℚ) *
              (x * (∏ a ∈ range (d + 1), ((x - 1) - (a : ℚ))) -
                (∏ a ∈ range (d + 1), ((x - 1) - (a : ℚ))) * (x - ((d + 1 : ℕ) : ℚ))) *
              (∏ a ∈ range (d + 1), (x - (a : ℚ))) := by push_cast; ring
        _ = (d.factorial : ℚ) *
              ((∏ a ∈ range (d + 1), (x - (a : ℚ))) * (x - ((d + 1 : ℕ) : ℚ)) -
                (∏ a ∈ range (d + 1), ((x - 1) - (a : ℚ))) * (x - ((d + 1 : ℕ) : ℚ))) *
              (∏ a ∈ range (d + 1), (x - (a : ℚ))) := by rw [hrel]
        _ = ((d.factorial : ℚ) * (∏ a ∈ range (d + 1), (x - (a : ℚ))) -
              (∏ a ∈ range (d + 1), ((x - 1) - (a : ℚ))) * (d.factorial : ℚ)) *
              ((∏ a ∈ range (d + 1), (x - (a : ℚ))) * (x - ((d + 1 : ℕ) : ℚ))) := by ring
        _ = ((d.factorial : ℚ) * (∏ a ∈ range (d + 1), (x - (a : ℚ))) -
              (∏ a ∈ range (d + 1), ((x - 1) - (a : ℚ))) * (d.factorial : ℚ)) *
              ∏ a ∈ range (d + 2), (x - (a : ℚ)) := by rw [hprod_right]
    rw [hlhs, ih (x - 1) hshift, ih x hbase]
    rw [sum_range_succ (fun a => ((-1 : ℚ) ^ (d - a) * (Nat.choose d a : ℚ)) / ((x - 1) - (a : ℚ))) d,
      sum_range_succ' (fun a => ((-1 : ℚ) ^ (d - a) * (Nat.choose d a : ℚ)) / (x - (a : ℚ))) d]
    rw [sum_range_succ' (fun a => ((-1 : ℚ) ^ (d + 1 - a) * (Nat.choose (d + 1) a : ℚ)) / (x - (a : ℚ))) (d + 1),
      sum_range_succ (fun a => ((-1 : ℚ) ^ (d + 1 - (a + 1)) * (Nat.choose (d + 1) (a + 1) : ℚ)) / (x - ((a + 1 : ℕ) : ℚ))) d]
    have hmid :
        (∑ a ∈ range d, ((-1 : ℚ) ^ (d - a) * (Nat.choose d a : ℚ)) / ((x - 1) - (a : ℚ))) -
          (∑ a ∈ range d, ((-1 : ℚ) ^ (d - (a + 1)) * (Nat.choose d (a + 1) : ℚ)) / (x - ((a + 1 : ℕ) : ℚ))) =
        ∑ a ∈ range d,
          ((-1 : ℚ) ^ (d + 1 - (a + 1)) * (Nat.choose (d + 1) (a + 1) : ℚ)) / (x - ((a + 1 : ℕ) : ℚ)) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro a ha
      have had : a < d := mem_range.mp ha
      have hsub1 : d + 1 - (a + 1) = d - a := by omega
      have hsub2 : d - a = (d - (a + 1)) + 1 := by omega
      have hden : (x - 1) - (a : ℚ) = x - ((a + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [hden, ← sub_div, hsub1, Nat.choose_succ_succ, hsub2, pow_succ]
      push_cast
      ring
    have hlast :
        ((-1 : ℚ) ^ (d - d) * (Nat.choose d d : ℚ)) / ((x - 1) - (d : ℚ)) =
        ((-1 : ℚ) ^ (d + 1 - (d + 1)) * (Nat.choose (d + 1) (d + 1) : ℚ)) /
          (x - ((d + 1 : ℕ) : ℚ)) := by
      have hden : (x - 1) - (d : ℚ) = x - ((d + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [hden]
      simp
    have hfirst :
        - (((-1 : ℚ) ^ (d - 0) * (Nat.choose d 0 : ℚ)) / (x - ((0 : ℕ) : ℚ))) =
        ((-1 : ℚ) ^ (d + 1 - 0) * (Nat.choose (d + 1) 0 : ℚ)) / (x - ((0 : ℕ) : ℚ)) := by
      simp [pow_succ]
      ring
    linarith only [hmid, hlast, hfirst]

/-- Product of `d + 1` consecutive integers divides `d!` times their least common multiple. -/
theorem consecutive_product_dvd_factorial_lcm {U d : ℕ} (hd : d < U) :
    (∏ a ∈ range (d + 1), (U - a)) ∣
      d.factorial * (range (d + 1)).lcm (fun a => U - a) := by
  let P := ∏ a ∈ range (d + 1), (U - a)
  let Q := (range (d + 1)).lcm (fun a => U - a)
  have hne : ∀ a ∈ range (d + 1), (U : ℚ) - (a : ℚ) ≠ 0 := by
    intro a ha
    have hal : a < U := by have := mem_range.mp ha; omega
    have hcast : ((U - a : ℕ) : ℚ) = (U : ℚ) - (a : ℚ) := Nat.cast_sub hal.le
    rw [← hcast]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hpf := partial_fraction_consecutive d (U : ℚ) hne
  have hPcast : (P : ℚ) = ∏ a ∈ range (d + 1), ((U : ℚ) - (a : ℚ)) := by
    dsimp [P]
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro a ha
    exact Nat.cast_sub (by have := mem_range.mp ha; omega)
  have hPne : (P : ℚ) ≠ 0 := hPcast ▸ prod_ne_zero_iff.mpr hne
  let q : ℕ → ℕ := fun a => Q / (U - a)
  let K : ℤ :=
    ∑ a ∈ range (d + 1), (-1 : ℤ) ^ (d - a) * (Nat.choose d a : ℤ) * (q a : ℤ)
  have hKcast : (K : ℚ) =
      (Q : ℚ) * ∑ a ∈ range (d + 1),
        ((-1 : ℚ) ^ (d - a) * (Nat.choose d a : ℚ)) / ((U : ℚ) - (a : ℚ)) := by
    dsimp [K]
    rw [Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro a ha
    have hal : a < U := by have := mem_range.mp ha; omega
    have hdvd : (U - a) ∣ Q := Finset.dvd_lcm ha
    have hmul : (U - a) * q a = Q := Nat.mul_div_cancel' hdvd
    have hmulq : ((U : ℚ) - (a : ℚ)) * (q a : ℚ) = (Q : ℚ) := by
      have hcast : ((U - a : ℕ) : ℚ) = (U : ℚ) - (a : ℚ) := Nat.cast_sub hal.le
      rw [← hcast]
      exact_mod_cast hmul
    have hdivq : (q a : ℚ) = (Q : ℚ) / ((U : ℚ) - (a : ℚ)) :=
      eq_div_of_mul_eq (hne a ha) (by rwa [mul_comm])
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_natCast, hdivq]
    ring
  have heq_q : ((d.factorial * Q : ℕ) : ℚ) = ((P : ℕ) : ℚ) * (K : ℚ) := by
    rw [hKcast, ← hpf, ← hPcast]
    push_cast
    field_simp [hPne]
  have heq_z : ((d.factorial * Q : ℕ) : ℤ) = ((P : ℕ) : ℤ) * K := by
    exact_mod_cast heq_q
  exact Int.ofNat_dvd.mp ⟨K, heq_z⟩

/-- Two natural numbers strictly below `Q` whose integer difference is divisible by `Q` are equal. -/
theorem bounded_eq_of_dvd_sub {Q x z : ℕ} (hx : x < Q) (hz : z < Q)
    (hdvd : (Q : ℤ) ∣ (x : ℤ) - (z : ℤ)) : x = z := by
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by nlinarith
  subst hk0
  omega

private theorem factorial_le_succ_pow (n : ℕ) : n.factorial ≤ (n + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul (by omega) ?_
    exact ih.trans (Nat.pow_le_pow_left (by omega) n)

/-- The least common multiple of the `2 * u` consecutive moduli `U, U - 1, ..., U - (2 * u - 1)`
in the consecutive-modulus construction is at least `2 ^ (2 * m)`. -/
theorem consecutive_lcm_ge_pow_two {m k : ℕ} (hk : 1 ≤ k) :
    let u := 2 ^ k
    let h := u ^ 2
    let b := (m + h - 1) / h + 2
    let U := (2 ^ b) ^ u
    2 ^ (2 * m) ≤ (range (2 * u)).lcm (fun a => U - a) := by
  intro u h b U
  have hu : 2 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hhpos : 0 < h := by dsimp [h]; positivity
  have hb2 : 2 ≤ b := Nat.le_add_left 2 _
  have hUeq : U = 2 ^ (b * u) := by dsimp [U]; rw [← pow_mul]
  have hbu : 2 * u ≤ b * u := Nat.mul_le_mul_right u hb2
  have hku : k + 1 ≤ u := log_cost_le_pow k
  have h2u_le : 2 * u ≤ 2 ^ (b * u - 1) := by
    have h1 : 2 * u = 2 ^ (k + 1) := by dsimp [u]; rw [pow_succ, mul_comm]
    rw [h1]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hd_lt : 2 * u - 1 < U := by
    have hhalf : 2 ^ (b * u - 1) ≤ U := by
      rw [hUeq]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hdvd : (∏ a ∈ range (2 * u), (U - a)) ∣
      (2 * u - 1).factorial * (range (2 * u)).lcm (fun a => U - a) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ 2 * u by omega)] using
      consecutive_product_dvd_factorial_lcm hd_lt
  have hprod_lb : 2 ^ (2 * u * (b * u - 1)) ≤ ∏ a ∈ range (2 * u), (U - a) := by
    have hterm : ∀ a ∈ range (2 * u), 2 ^ (b * u - 1) ≤ U - a := by
      intro a ha
      have hal : a < 2 * u := mem_range.mp ha
      have hU2 : U = 2 * 2 ^ (b * u - 1) := by
        rw [hUeq, ← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    calc
      2 ^ (2 * u * (b * u - 1)) = (2 ^ (b * u - 1)) ^ (2 * u) := by
        rw [← pow_mul, mul_comm]
      _ = ∏ _a ∈ range (2 * u), 2 ^ (b * u - 1) := by simp
      _ ≤ ∏ a ∈ range (2 * u), (U - a) := prod_le_prod hterm
  have hQpos : 0 < (range (2 * u)).lcm (fun a => U - a) := by
    apply Nat.pos_of_ne_zero
    intro h0
    obtain ⟨a, ha, ha0⟩ := Finset.lcm_eq_zero_iff.mp h0
    have hal : a < 2 * u := mem_range.mp ha
    omega
  have hle_mul : ∏ a ∈ range (2 * u), (U - a) ≤
      (2 * u - 1).factorial * (range (2 * u)).lcm (fun a => U - a) :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) hQpos) hdvd
  have hfac_ub : (2 * u - 1).factorial ≤ 2 ^ ((k + 1) * (2 * u - 1)) := by
    have h1 := factorial_le_succ_pow (2 * u - 1)
    have h2 : 2 * u - 1 + 1 = 2 ^ (k + 1) := by
      dsimp [u]
      rw [pow_succ, mul_comm]
      omega
    rw [h2, ← pow_mul] at h1
    exact h1
  have hhb : m + 2 * h ≤ h * b := by
    have hdm := Nat.div_add_mod (m + h - 1) h
    have hml := Nat.mod_lt (m + h - 1) hhpos
    have hqge : m ≤ h * ((m + h - 1) / h) := by omega
    dsimp [b]
    rw [mul_add]
    omega
  have hexp : 2 * m + (k + 1) * (2 * u - 1) ≤ 2 * u * (b * u - 1) := by
    have hprod_eq : 2 * u * (b * u - 1) + 2 * u = 2 * (h * b) := by
      have h1 : 1 ≤ b * u := by omega
      have h2 : 2 * u * (b * u - 1) + 2 * u = 2 * u * (b * u) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h1]
      rw [h2]
      dsimp [h]
      ring
    have hku_mul : (k + 1) * (2 * u - 1) ≤ u * (2 * u - 1) :=
      Nat.mul_le_mul_right (2 * u - 1) hku
    have hu_sq : u * (2 * u - 1) + 2 * u ≤ 4 * h := by
      have h1 : u * (2 * u - 1) ≤ u * (2 * u) := Nat.mul_le_mul_left u (by omega)
      have h2 : 2 * u ≤ 2 * h := by dsimp [h]; nlinarith only [hu]
      have h3 : u * (2 * u) = 2 * h := by dsimp [h]; ring
      omega
    omega
  have hchain :
      2 ^ ((k + 1) * (2 * u - 1)) * 2 ^ (2 * m) ≤
        2 ^ ((k + 1) * (2 * u - 1)) * (range (2 * u)).lcm (fun a => U - a) := by
    calc
      2 ^ ((k + 1) * (2 * u - 1)) * 2 ^ (2 * m)
          = 2 ^ (2 * m + (k + 1) * (2 * u - 1)) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (2 * u * (b * u - 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      _ ≤ ∏ a ∈ range (2 * u), (U - a) := hprod_lb
      _ ≤ (2 * u - 1).factorial * (range (2 * u)).lcm (fun a => U - a) := hle_mul
      _ ≤ 2 ^ ((k + 1) * (2 * u - 1)) * (range (2 * u)).lcm (fun a => U - a) :=
        Nat.mul_le_mul_right _ hfac_ub
  exact Nat.le_of_mul_le_mul_left hchain (Nat.two_pow_pos _)

/-- Soundness of consecutive-modulus checking: if `x, y < 2^m`, `z < 2^(2*m)`, and
`x * y ≡ z [MOD (U - a)]` for all `0 ≤ a < 2 * u`, then `x * y = z`. -/
theorem consecutive_moduli_soundness {m k x y z : ℕ} (hk : 1 ≤ k)
    (hx : x < 2 ^ m) (hy : y < 2 ^ m) (hz : z < 2 ^ (2 * m))
    (hcheck : ∀ a ∈ range (2 * 2 ^ k),
      x * y ≡ z [MOD ((2 ^ ((m + (2 ^ k) ^ 2 - 1) / (2 ^ k) ^ 2 + 2)) ^ (2 ^ k) - a)]) :
    x * y = z := by
  let u := 2 ^ k
  let h := u ^ 2
  let b := (m + h - 1) / h + 2
  let U := (2 ^ b) ^ u
  let Q := (range (2 * u)).lcm (fun a => U - a)
  have hQ : 2 ^ (2 * m) ≤ Q := consecutive_lcm_ge_pow_two hk
  have hxy : x * y < 2 ^ (2 * m) := by
    calc
      x * y < 2 ^ m * 2 ^ m := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hdvd_nat : Q ∣ Int.natAbs ((x * y : ℤ) - (z : ℤ)) := by
    apply Finset.lcm_dvd
    intro a ha
    have hmod := hcheck a ha
    have hzdvd : ((U - a : ℕ) : ℤ) ∣ ((x * y : ℕ) : ℤ) - (z : ℤ) := by
      have hd := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)
      simpa [neg_sub] using dvd_neg.mpr hd
    exact Int.natCast_dvd.mp hzdvd
  have hdvd_int : (Q : ℤ) ∣ ((x * y : ℕ) : ℤ) - (z : ℤ) := Int.natCast_dvd.mpr hdvd_nat
  exact bounded_eq_of_dvd_sub (lt_of_lt_of_le hxy hQ) (lt_of_lt_of_le hz hQ) hdvd_int

/-! ## Section 2: Linear-width depth-three arithmetic projections -/

/-- Base-`R` sparse encoding of an `m`-bit vector `a`. -/
def packedOperand {m : ℕ} (R : ℕ) (a : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if a i then R ^ i.val else 0

/-- Reversed base-`R` sparse encoding of an `m`-bit vector `b`. -/
def packedRevOperand {m : ℕ} (R : ℕ) (b : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if b i then R ^ (m - 1 - i.val) else 0

private theorem geom_sum_pred_mul (R n : ℕ) (hR : 1 ≤ R) :
    (∑ k ∈ range n, (R - 1) * R ^ k) + 1 = R ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 : (R - 1) * R ^ n + R ^ n = R ^ (n + 1) := by
      rw [pow_succ', ← Nat.add_one_mul, Nat.sub_add_cancel hR]
    omega

/-- For any even radix `R > m` and `m ≥ 1`, digit `m - 1` of the packed product modulo two
equals the inner product of `a` and `b` modulo two. -/
theorem packed_inner_product_bit_of_even {m R : ℕ} (hm : 1 ≤ m) (hR_even : Even R)
    (hmR : m < R) (a b : Fin m → Bool) :
    (packedOperand R a * packedRevOperand R b / R ^ (m - 1)) % 2 =
      (univ.filter (fun i : Fin m => a i && b i)).card % 2 := by
  let f : Fin m × Fin m → ℕ := fun p =>
    if a p.1 && b p.2 then R ^ (p.1.val + (m - 1 - p.2.val)) else 0
  have hprod : packedOperand R a * packedRevOperand R b = ∑ p : Fin m × Fin m, f p := by
    unfold packedOperand packedRevOperand
    rw [sum_mul_sum, ← Fintype.sum_prod_type']
    apply sum_congr rfl
    intro p _
    dsimp [f]
    cases a p.1 <;> cases b p.2 <;> simp [pow_add]
  let Slt := (univ : Finset (Fin m × Fin m)).filter (fun p => p.1.val < p.2.val)
  let Seq := (univ : Finset (Fin m × Fin m)).filter (fun p => p.1.val = p.2.val)
  let Sgt := (univ : Finset (Fin m × Fin m)).filter (fun p => p.2.val < p.1.val)
  have hsplit : ∑ p : Fin m × Fin m, f p =
      (∑ p ∈ Slt, f p) + (∑ p ∈ Seq, f p) + ∑ p ∈ Sgt, f p := by
    have h1 := (sum_filter_add_sum_filter_not (univ : Finset (Fin m × Fin m))
      (fun p => p.1.val < p.2.val) f).symm
    have h2 := (sum_filter_add_sum_filter_not
      ((univ : Finset (Fin m × Fin m)).filter (fun p => ¬ p.1.val < p.2.val))
      (fun p => p.1.val = p.2.val) f).symm
    have hEq : ((univ : Finset (Fin m × Fin m)).filter (fun p => ¬ p.1.val < p.2.val)).filter
        (fun p => p.1.val = p.2.val) = Seq := by
      ext p; simp [Seq]; omega
    have hGt : ((univ : Finset (Fin m × Fin m)).filter (fun p => ¬ p.1.val < p.2.val)).filter
        (fun p => ¬ p.1.val = p.2.val) = Sgt := by
      ext p; simp [Sgt]; omega
    rw [hEq, hGt] at h2
    rw [h1, h2, add_assoc]
  have hLow : ∑ p ∈ Slt, f p < R ^ (m - 1) := by
    let g : Fin m × Fin m → ℕ := fun p => p.1.val + (m - 1 - p.2.val)
    have hmaps : ∀ p ∈ Slt, g p ∈ range (m - 1) := by
      intro p hp
      have hlt : p.1.val < p.2.val := (mem_filter.mp hp).2
      have h2lt := p.2.isLt
      exact mem_range.mpr (by dsimp [g]; omega)
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hbound :
        ∑ k ∈ range (m - 1), ∑ p ∈ Slt.filter (fun p => g p = k), f p ≤
          ∑ k ∈ range (m - 1), (R - 1) * R ^ k := by
      apply sum_le_sum
      intro k _
      have hterm : ∑ p ∈ Slt.filter (fun p => g p = k), f p ≤
          ∑ _p ∈ Slt.filter (fun p => g p = k), R ^ k := by
        apply sum_le_sum
        intro p hp
        have hgp : g p = k := (mem_filter.mp hp).2
        dsimp [f]
        split_ifs
        · exact le_of_eq (congrArg (R ^ ·) hgp)
        · exact Nat.zero_le _
      have hcard : (Slt.filter (fun p => g p = k)).card ≤ R - 1 := by
        have hinj : Set.InjOn Prod.fst (Slt.filter (fun p => g p = k) : Set (Fin m × Fin m)) := by
          intro p hp q hq hfsteq
          have hgp : g p = k := (mem_filter.mp hp).2
          have hgq : g q = k := (mem_filter.mp hq).2
          have hp2 := p.2.isLt
          have hq2 := q.2.isLt
          ext
          · exact congrArg Fin.val hfsteq
          · dsimp [g] at hgp hgq
            have : p.1.val = q.1.val := congrArg Fin.val hfsteq
            omega
        have hle_m : (Slt.filter (fun p => g p = k)).card ≤ m := by
          calc
            (Slt.filter (fun p => g p = k)).card
                = ((Slt.filter (fun p => g p = k)).image Prod.fst).card :=
                  (card_image_of_injOn hinj).symm
            _ ≤ (univ : Finset (Fin m)).card := card_le_card (subset_univ _)
            _ = m := by simp
        omega
      calc
        ∑ p ∈ Slt.filter (fun p => g p = k), f p
            ≤ ∑ _p ∈ Slt.filter (fun p => g p = k), R ^ k := hterm
        _ = (Slt.filter (fun p => g p = k)).card * R ^ k := by simp
        _ ≤ (R - 1) * R ^ k := Nat.mul_le_mul_right (R ^ k) hcard
    have hgeom := geom_sum_pred_mul R (m - 1) (by omega)
    omega
  have hDiag : ∑ p ∈ Seq, f p =
      (univ.filter (fun i : Fin m => a i && b i)).card * R ^ (m - 1) := by
    have hbij : ∑ p ∈ Seq, f p = ∑ i : Fin m, f (i, i) := by
      refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro p hp q hq h1
        have hp' : p.1 = p.2 := Fin.ext (mem_filter.mp hp).2
        have hq' : q.1 = q.2 := Fin.ext (mem_filter.mp hq).2
        exact Prod.ext h1 (hp'.symm.trans (h1.trans hq'))
      · intro i _
        exact ⟨(i, i), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      · intro p hp
        have hp' : p.1 = p.2 := Fin.ext (mem_filter.mp hp).2
        exact congrArg f (Prod.ext rfl hp'.symm)
    rw [hbij]
    calc
      ∑ i : Fin m, f (i, i)
          = ∑ i : Fin m, if a i && b i then R ^ (m - 1) else 0 := by
            apply sum_congr rfl
            intro i _
            dsimp [f]
            have hi := i.isLt
            rw [show i.val + (m - 1 - i.val) = m - 1 by omega]
      _ = ∑ _i ∈ univ.filter (fun i : Fin m => a i && b i), R ^ (m - 1) := by
            rw [← sum_filter]
      _ = (univ.filter (fun i : Fin m => a i && b i)).card * R ^ (m - 1) := by simp
  have hHigh : R ^ m ∣ ∑ p ∈ Sgt, f p := by
    apply dvd_sum
    intro p hp
    have hgt : p.2.val < p.1.val := (mem_filter.mp hp).2
    have h2lt := p.2.isLt
    dsimp [f]
    split_ifs
    · exact pow_dvd_pow R (by omega)
    · exact dvd_zero _
  obtain ⟨q, hq⟩ := hHigh
  have hRpow : R ^ m = R ^ (m - 1) * R := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hsum_eq : packedOperand R a * packedRevOperand R b =
      (∑ p ∈ Slt, f p) +
        ((univ.filter (fun i : Fin m => a i && b i)).card + R * q) * R ^ (m - 1) := by
    rw [hprod, hsplit, hDiag, hq, hRpow]
    ring
  have hpos : 0 < R ^ (m - 1) := Nat.pow_pos (by omega)
  rw [hsum_eq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hLow, Nat.zero_add]
  obtain ⟨t, ht⟩ := hR_even
  rw [ht, ← two_mul, mul_assoc, Nat.add_mul_mod_self_left]

/-- For `m ≥ 1` and power-of-two radix `R = 2^s > m`, bit `s * (m - 1)` of the packed product
computes the binary inner product modulo two. -/
theorem packed_inner_product_bit {m s : ℕ} (hm : 1 ≤ m) (hms : m < 2 ^ s)
    (a b : Fin m → Bool) :
    (packedOperand (2 ^ s) a * packedRevOperand (2 ^ s) b / (2 ^ s) ^ (m - 1)) % 2 =
      (univ.filter (fun i : Fin m => a i && b i)).card % 2 := by
  have hs : 1 ≤ s := by
    by_contra! h0
    have hs0 : s = 0 := by omega
    subst hs0
    omega
  have heven : Even (2 ^ s) := by
    refine ⟨2 ^ (s - 1), ?_⟩
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ', two_mul]
  exact packed_inner_product_bit_of_even hm heven hms a b

/-- Hamming weight (number of `true` entries) of an `m`-bit Boolean vector. -/
def hammingWeight {m : ℕ} (b : Fin m → Bool) : ℕ :=
  (univ.filter fun i => b i = true).card

/-- Base-four sparse operand `∑ i, if b i then 4^(i + 1) else 0` used in the linear-width
`MOD 3` multiplication and modular-exponentiation projections. -/
def modThreeOperand {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if b i then 4 ^ (i.val + 1) else 0

private theorem mod_three_operand_mod_two {m : ℕ} (b : Fin m → Bool) :
    modThreeOperand b % 2 = 0 := by
  have hdvd : 2 ∣ modThreeOperand b := by
    unfold modThreeOperand
    apply dvd_sum
    intro i _
    split_ifs
    · exact dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 (by omega))
    · exact dvd_zero 2
  exact Nat.mod_eq_zero_of_dvd hdvd

private theorem mod_three_operand_mod_three {m : ℕ} (b : Fin m → Bool) :
    modThreeOperand b % 3 = hammingWeight b % 3 := by
  have hmod : modThreeOperand b ≡ hammingWeight b [MOD 3] := by
    unfold modThreeOperand hammingWeight
    rw [← sum_filter, ← ZMod.natCast_eq_natCast_iff, Nat.cast_sum]
    calc
      ∑ i ∈ univ.filter (fun i : Fin m => b i = true), ((4 ^ (i.val + 1) : ℕ) : ZMod 3)
          = ∑ _i ∈ univ.filter (fun i : Fin m => b i = true), (1 : ZMod 3) := by
            apply sum_congr rfl
            intro i _
            have h4 : ((4 : ℕ) : ZMod 3) = 1 := by decide
            rw [Nat.cast_pow, h4, one_pow]
      _ = _ := by simp
  exact hmod

private theorem mod_three_operand_lt {m : ℕ} (b : Fin m → Bool) :
    modThreeOperand b < 2 ^ (2 * m + 1) := by
  have hsum : ∀ n : ℕ, 3 * (∑ i ∈ range n, 4 ^ (i + 1)) + 4 = 4 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add]
      have h4 : 4 ^ (n + 1 + 1) = 4 ^ (n + 1) + 3 * 4 ^ (n + 1) := by
        rw [pow_succ]; ring
      omega
  have hle : modThreeOperand b ≤ ∑ i ∈ range m, 4 ^ (i + 1) := by
    unfold modThreeOperand
    calc
      ∑ i : Fin m, (if b i then 4 ^ (i.val + 1) else 0)
          ≤ ∑ i : Fin m, 4 ^ (i.val + 1) := by
            apply sum_le_sum
            intro i _
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
      _ = ∑ i ∈ range m, 4 ^ (i + 1) := Fin.sum_univ_eq_sum_range (fun i => 4 ^ (i + 1)) m
  have h4eq : 4 ^ (m + 1) = 2 * 2 ^ (2 * m + 1) := by
    have h42 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h42, ← pow_mul]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
  have h3 := hsum m
  omega

/-- Linear-width `MOD 3` multiplication projection: bit `K = 2 * m + 1` of
`modThreeOperand b * ((2^K + 1) / 3)` equals `1` iff `hammingWeight b % 3 = 1`. -/
theorem linear_mod_three_mult_bit {m : ℕ} (b : Fin m → Bool) :
    let K := 2 * m + 1
    let X := modThreeOperand b
    let Y := (2 ^ K + 1) / 3
    (X * Y / 2 ^ K) % 2 = if hammingWeight b % 3 = 1 then 1 else 0 := by
  intro K X Y
  let D := 2 ^ K
  have hDpos : 0 < D := Nat.two_pow_pos K
  have h3dvd : 3 ∣ D + 1 := by
    have hmod : (D + 1 : ℕ) ≡ 0 [MOD 3] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have hD : (D : ZMod 3) = 2 := by
        dsimp [D, K]
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, pow_mul]
        have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
        rw [h4, one_pow, one_mul]
      push_cast
      rw [hD]
      decide
    exact Nat.dvd_of_mod_eq_zero hmod
  have h3Y : 3 * Y = D + 1 := Nat.mul_div_cancel' h3dvd
  have hXlt : X < D := mod_three_operand_lt b
  have hdiv : X * Y / D = X / 3 := by
    let q := X / 3
    let r := X % 3
    have hXr : 3 * q + r = X := Nat.div_add_mod X 3
    have hrlt : r < 3 := Nat.mod_lt X (by decide)
    have h3prod : 3 * (X * Y) = 3 * (q * D) + (r * D + X) := by
      calc
        3 * (X * Y) = X * (3 * Y) := by ring
        _ = X * (D + 1) := by rw [h3Y]
        _ = (3 * q + r) * D + X := by rw [← hXr]; ring
        _ = 3 * (q * D) + (r * D + X) := by ring
    have hrem_dvd : 3 ∣ r * D + X := by
      have hsub : r * D + X = 3 * (X * Y - q * D) := by
        have hle : q * D ≤ X * Y := by
          have : 3 * (q * D) ≤ 3 * (X * Y) := by omega
          omega
        omega
      exact ⟨X * Y - q * D, hsub⟩
    let rem := (r * D + X) / 3
    have h3rem : 3 * rem = r * D + X := Nat.mul_div_cancel' hrem_dvd
    have hrem_lt : rem < D := by
      have : r * D + X < 3 * D := by nlinarith only [hrlt, hXlt]
      omega
    have hXY : X * Y = rem + q * D := by omega
    rw [hXY, Nat.add_mul_div_right _ _ hDpos, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  have hX2 : X % 2 = 0 := mod_three_operand_mod_two b
  have hX3 : X % 3 = hammingWeight b % 3 := mod_three_operand_mod_three b
  rw [hdiv]
  have h3q := Nat.div_add_mod X 3
  split_ifs <;> omega

private theorem zmod_two_pow_modEq {N a b p : ℕ} (hab : a ≡ b [MOD p])
    (hp : (2 : ZMod N) ^ p = 1) : (2 : ZMod N) ^ a = (2 : ZMod N) ^ b := by
  have ha := Nat.div_add_mod a p
  have hb := Nat.div_add_mod b p
  calc
    (2 : ZMod N) ^ a = (2 : ZMod N) ^ (p * (a / p) + a % p) := by rw [ha]
    _ = ((2 : ZMod N) ^ p) ^ (a / p) * (2 : ZMod N) ^ (a % p) := by rw [pow_add, pow_mul]
    _ = (2 : ZMod N) ^ (a % p) := by rw [hp, one_pow, one_mul]
    _ = (2 : ZMod N) ^ (b % p) := by rw [hab]
    _ = ((2 : ZMod N) ^ p) ^ (b / p) * (2 : ZMod N) ^ (b % p) := by rw [hp, one_pow, one_mul]
    _ = (2 : ZMod N) ^ (p * (b / p) + b % p) := by rw [pow_add, pow_mul]
    _ = (2 : ZMod N) ^ b := by rw [hb]

/-- Linear-width `MOD 3` modular-exponentiation LSB projection: for any `1 ≤ u`, with
`k = 3 * u`, `N = 2^k + 1`, and `e = 1 + u * modThreeOperand b`, the LSB of `2^e % N`
equals `1` iff `hammingWeight b % 3 = 1`. -/
theorem linear_mod_three_modexp_lsb {m u : ℕ} (hu : 1 ≤ u) (b : Fin m → Bool) :
    let k := 3 * u
    let N := 2 ^ k + 1
    let e := 1 + u * modThreeOperand b
    (2 ^ e % N) % 2 = if hammingWeight b % 3 = 1 then 1 else 0 := by
  intro k N e
  have hk_neg : (2 : ZMod N) ^ k = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast ZMod.natCast_self (2 ^ k + 1)
  have hper : (2 : ZMod N) ^ (2 * k) = 1 := by
    rw [mul_comm, pow_mul, hk_neg]
    norm_num
  have hX2 : modThreeOperand b % 2 = 0 := mod_three_operand_mod_two b
  have hX3 : modThreeOperand b % 3 = hammingWeight b % 3 := mod_three_operand_mod_three b
  have h2k : 2 * k = 6 * u := by dsimp [k]; ring
  have hX6 := Nat.div_add_mod (modThreeOperand b) 6
  have hwlt : hammingWeight b % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases hw : hammingWeight b % 3
  · have hmod : e ≡ 1 [MOD 2 * k] := by
      have hX0 : modThreeOperand b % 6 = 0 := by omega
      have heq : e = (2 * k) * (modThreeOperand b / 6) + 1 := by
        dsimp [e]; rw [h2k]; nlinarith only [hX6, hX0]
      rw [heq]
      exact Nat.ModEq.modulus_mul_add
    have hz : ((2 ^ e : ℕ) : ZMod N) = ((2 : ℕ) : ZMod N) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, zmod_two_pow_modEq hmod hper, pow_one]
    have hlt : 2 < N := by
      have h8 : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k by dsimp [k]; omega)
      dsimp [N]
      omega
    have hres : 2 ^ e % N = 2 := by
      rw [← ZMod.val_natCast, hz, ZMod.val_natCast_of_lt hlt]
    rw [hres]
    decide
  · have hmod : e ≡ k + (u + 1) [MOD 2 * k] := by
      have hX4 : modThreeOperand b % 6 = 4 := by omega
      have heq : e = (2 * k) * (modThreeOperand b / 6) + (k + (u + 1)) := by
        dsimp [e, k]; rw [h2k]; nlinarith only [hX6, hX4]
      rw [heq]
      exact Nat.ModEq.modulus_mul_add
    have hz : ((2 ^ e : ℕ) : ZMod N) = -((2 ^ (u + 1) : ℕ) : ZMod N) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, zmod_two_pow_modEq hmod hper, pow_add, hk_neg,
        neg_one_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hle : 2 ^ (u + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [k]; omega)
    have hlt : 2 ^ (u + 1) < N := by dsimp [N]; omega
    have hne : ((2 ^ (u + 1) : ℕ) : ZMod N) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      exact (Nat.two_pow_pos (u + 1)).ne' hv
    have : NeZero ((2 ^ (u + 1) : ℕ) : ZMod N) := ⟨hne⟩
    have hres : 2 ^ e % N = N - 2 ^ (u + 1) := by
      rw [← ZMod.val_natCast, hz, ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt hlt]
    rw [hres]
    have hk_even : 2 ^ k % 2 = 0 := by
      have hk1 : k = (k - 1) + 1 := by dsimp [k]; omega
      rw [hk1, pow_succ]
      omega
    have hu_even : 2 ^ (u + 1) % 2 = 0 := by
      rw [pow_succ]
      omega
    dsimp [N]
    omega
  · have hmod : e ≡ 2 * u + 1 [MOD 2 * k] := by
      have hX2' : modThreeOperand b % 6 = 2 := by omega
      have heq : e = (2 * k) * (modThreeOperand b / 6) + (2 * u + 1) := by
        dsimp [e]; rw [h2k]; nlinarith only [hX6, hX2']
      rw [heq]
      exact Nat.ModEq.modulus_mul_add
    have hz : ((2 ^ e : ℕ) : ZMod N) = ((2 ^ (2 * u + 1) : ℕ) : ZMod N) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, zmod_two_pow_modEq hmod hper, Nat.cast_pow, Nat.cast_ofNat]
    have hle : 2 ^ (2 * u + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [k]; omega)
    have hlt : 2 ^ (2 * u + 1) < N := by dsimp [N]; omega
    have hres : 2 ^ e % N = 2 ^ (2 * u + 1) := by
      rw [← ZMod.val_natCast, hz, ZMod.val_natCast_of_lt hlt]
    rw [hres, pow_succ]
    simp

/-- For `m ≥ 2` and power-of-two stride `u = 2^r ≥ m`, the modular-exponentiation projection
simultaneously computes `[hammingWeight b % 3 = 1]` in the LSB and fits strictly inside the
`k = 3 * u`-bit register. -/
theorem linear_mod_three_modexp_projection {m r : ℕ} (hm : 2 ≤ m) (hr : m ≤ 2 ^ r)
    (b : Fin m → Bool) :
    let u := 2 ^ r
    let k := 3 * u
    let N := 2 ^ k + 1
    let e := 1 + u * modThreeOperand b
    (2 ^ e % N) % 2 = (if hammingWeight b % 3 = 1 then 1 else 0) ∧ e < 2 ^ k := by
  intro u k N e
  have hu2 : 2 ≤ u := le_trans hm hr
  refine ⟨linear_mod_three_modexp_lsb (by omega) b, ?_⟩
  have hX : modThreeOperand b < 2 ^ (2 * m + 1) := mod_three_operand_lt b
  have hru : r + 1 ≤ u := log_cost_le_pow r
  have hexp : r + (2 * m + 1) ≤ k := by dsimp [k]; omega
  calc
    e = 1 + u * modThreeOperand b := rfl
    _ < u + u * modThreeOperand b := by omega
    _ = u * (modThreeOperand b + 1) := by ring
    _ ≤ u * 2 ^ (2 * m + 1) := Nat.mul_le_mul_left u hX
    _ = 2 ^ (r + (2 * m + 1)) := by dsimp [u]; rw [← pow_add]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hexp

/-! ## Section 3: Carry-free `F_2` proof-complexity failure -/

/-- Unsigned integer value of an `n`-bit Boolean vector in little-endian binary encoding. -/
def binaryVal {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

/-- Evaluation of the `n`-bit binary linear form `∑ 2^i * x_i` over any semiring `R`. -/
def binaryForm {R : Type*} [Semiring R] {n : ℕ} (x : Fin n → R) : R :=
  ∑ i : Fin n, (2 : R) ^ i.val * x i

/-- Over `ZMod 2`, the binary linear form collapses to its constant-term variable `x 0`. -/
theorem binary_form_zmod_two {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod 2) :
    binaryForm x = x ⟨0, hn⟩ := by
  unfold binaryForm
  have hz : (⟨0, hn⟩ : Fin n) ∈ (univ : Finset (Fin n)) := mem_univ _
  rw [← add_sum_erase _ _ hz]
  have hrest : ∑ i ∈ (univ : Finset (Fin n)).erase ⟨0, hn⟩, (2 : ZMod 2) ^ i.val * x i = 0 := by
    apply sum_eq_zero
    intro i hi
    have hne : i ≠ ⟨0, hn⟩ := (mem_erase.mp hi).1
    have hpos : 1 ≤ i.val := by
      by_contra! h0
      exact hne (Fin.ext (show i.val = 0 by omega))
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [show i.val = (i.val - 1) + 1 by omega, pow_succ, h2, mul_zero, zero_mul]
  rw [hrest, add_zero, pow_zero, one_mul]

private theorem binaryVal_mod_two {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    binaryVal x % 2 = if x ⟨0, hn⟩ then 1 else 0 := by
  have hz : ((binaryVal x : ℕ) : ZMod 2) = if x ⟨0, hn⟩ then 1 else 0 := by
    have hform : ((binaryVal x : ℕ) : ZMod 2) =
        binaryForm (fun i : Fin n => if x i then (1 : ZMod 2) else 0) := by
      unfold binaryVal binaryForm
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      cases hi : x i <;> simp [hi]
    rw [hform, binary_form_zmod_two hn]
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast] at hv
  cases h0 : x ⟨0, hn⟩ <;> simp [h0] at hv ⊢ <;> exact hv

/-- For every odd integer `N` and width `n ≥ 1`, over `ZMod 2` the carry-free factoring
equation `A(x) * B(y) = N` reduces to `x 0 * y 0 = 1`, and the Boolean solution set
`{(x, y) | (binaryVal x * binaryVal y) % 2 = N % 2}` has exact cardinality `2 ^ (2 * n - 2)`. -/
theorem carry_free_mod_two_solutions {n N : ℕ} (hn : 1 ≤ n) (hN : Odd N) :
    (∀ x y : Fin n → ZMod 2,
      binaryForm x * binaryForm y = (N : ZMod 2) ↔ x ⟨0, hn⟩ * y ⟨0, hn⟩ = 1) ∧
    (univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      (binaryVal p.1 * binaryVal p.2) % 2 = N % 2)).card = 2 ^ (2 * n - 2) := by
  have hNmod : N % 2 = 1 := Nat.odd_iff.mp hN
  have hNz : (N : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod N 2, hNmod]
    simp
  constructor
  · intro x y
    rw [binary_form_zmod_two hn x, binary_form_zmod_two hn y, hNz]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    let A : Finset (Fin (k + 1) → Bool) := univ.filter (fun x => x 0 = true)
    have hset : univ.filter (fun p : (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
        (binaryVal p.1 * binaryVal p.2) % 2 = N % 2) = A ×ˢ A := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, A]
      rw [Nat.mul_mod, binaryVal_mod_two hn x, binaryVal_mod_two hn y, hNmod]
      change (((if x 0 then 1 else 0) * (if y 0 then 1 else 0)) % 2 = 1) ↔
        x 0 = true ∧ y 0 = true
      cases x 0 <;> cases y 0 <;> decide
    have hAcard : A.card = 2 ^ k := by
      have hbij : A.card = (univ : Finset (Fin k → Bool)).card := by
        refine card_bij (fun x _ i => x i.succ) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro x hx y hy hxy
          have hx0 : x 0 = true := (mem_filter.mp hx).2
          have hy0 : y 0 = true := (mem_filter.mp hy).2
          funext i
          refine Fin.cases ?_ ?_ i
          · exact hx0.trans hy0.symm
          · intro j
            exact congrFun hxy j
        · intro f _
          refine ⟨Fin.cons true f, mem_filter.mpr ⟨mem_univ _, by simp⟩, ?_⟩
          funext j
          simp
      rw [hbij, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hset, card_product, hAcard, ← pow_add]
    congr 1
    omega

/-- At width `n = 4`, the carry-free equation `A * B = N` modulo two has exactly `64`
Boolean solutions for every odd integer `N` (including every odd prime). -/
theorem carry_free_mod_two_solutions_four {N : ℕ} (hN : Odd N) :
    (univ.filter (fun p : (Fin 4 → Bool) × (Fin 4 → Bool) =>
      (binaryVal p.1 * binaryVal p.2) % 2 = N % 2)).card = 64 := by
  simpa using (carry_free_mod_two_solutions (n := 4) (by decide) hN).2

end ShorResearch.ConsecutiveModuliAndProofBarriers

#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_wires_budget
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_wires_32_lt
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_wires_256_lt
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_wires_2048_lt
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_predicate_degrees_le
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_degree_bound
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_degree_32_lt
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_degree_256_lt
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_degree_2048_lt
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_product_dvd_factorial_lcm
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.bounded_eq_of_dvd_sub
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_lcm_ge_pow_two
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.consecutive_moduli_soundness
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.packed_inner_product_bit_of_even
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.packed_inner_product_bit
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.linear_mod_three_mult_bit
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.linear_mod_three_modexp_lsb
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.linear_mod_three_modexp_projection
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.binary_form_zmod_two
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.carry_free_mod_two_solutions
#print axioms ShorResearch.ConsecutiveModuliAndProofBarriers.carry_free_mod_two_solutions_four
