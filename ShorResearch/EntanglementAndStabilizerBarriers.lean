import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# Entanglement, stabilizer-rank, elliptic point-count, and query/TV barriers

This module formalizes core algebraic and information-theoretic obstructions across three
families of factoring barriers:

1. **H21 (Shor coset stabilizer barriers and Cornacchia splitting)**:
   - Top-bit XOR non-closure for every odd period `r > 1`.
   - Power-of-two cardinality obstruction for every coset offset whenever `r ^ 2 < 2 ^ m` and
     `¬ (r ∣ 2 ^ m)`.
   - Exact rank-two affine decomposition for the sharp `χ(C) = 2` infinite family
     `B = 2 ^ k` (`k ≥ 3`), `Q = B ^ 2`, `r = B - 1`.
   - Complementary semiprime gcd split from two inequivalent Cornacchia representations, plus the
     `d = 5`, `N = 667 = 23 * 29` non-representability counterexample.
2. **H22 (Elliptic point-counting sums, composite Hasse width, and Frobenius-root failure)**:
   - Mixed-twist sum, difference, and exact gcd identities for `M = u * (q + 1 - a)` and
     `Md = u * (q + 1 + a)`.
   - Exact composite Hasse interval width identity.
   - Characterization of linear roots of `X ^ (p * q) - X` modulo `p` and the explicit
     `N = 44503 = 191 * 233` counterexample.
3. **H24 (Adaptive hyperplane collision counting and `T`-sample TV data-processing bounds)**:
   - Exact count `p ^ (d - 1) - 1` of nonzero orthogonal vectors over `ZMod p` and strict `< 1 / p`
     collision-probability bound.
   - Markov-kernel TV contraction, `T`-fold independent product tensorization, and deterministic
     and randomized Boolean-event advantage bounds.
-/

namespace ShorResearch.EntanglementAndStabilizerBarriers

open Finset Polynomial

/-! ## H21: Shor coset non-stabilizer barriers and Cornacchia splitting -/

private theorem nat_xor_add_two_mul_and : ∀ a b : ℕ, (a ^^^ b) + 2 * (a &&& b) = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    by_cases ha : a = 0
    · subst ha
      simp
    · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have hih := ih (a / 2) hlt (b / 2)
      have hxor_div : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp [Nat.testBit_div_two, Nat.testBit_xor]
      have hand_div : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp [Nat.testBit_div_two, Nat.testBit_and]
      have hxor_mod : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
        simpa using (Nat.xor_mod_two_pow (a := a) (b := b) (n := 1))
      have hand_mod : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
        simpa using (Nat.and_mod_two_pow (a := a) (b := b) (n := 1))
      have hbit : (a % 2 ^^^ b % 2) + 2 * (a % 2 &&& b % 2) = a % 2 + b % 2 := by
        have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide)
        have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
        interval_cases a % 2 <;> interval_cases b % 2 <;> decide
      have h1 := Nat.div_add_mod (a ^^^ b) 2
      have h2 := Nat.div_add_mod (a &&& b) 2
      have h3 := Nat.div_add_mod a 2
      have h4 := Nat.div_add_mod b 2
      omega

/-- For every odd period `r > 1` with `t = Nat.log 2 r`, the shifted pair `(r, 2 ^ t * r)` overlaps
precisely at bit `t`, its XOR equals `(2 ^ t + 1) * r - 2 ^ (t + 1)`, and `r` never divides this
XOR. -/
theorem odd_period_xor_not_dvd {r : ℕ} (hodd : Odd r) (hr : 1 < r) :
    let t := Nat.log 2 r
    r &&& (2 ^ t * r) = 2 ^ t ∧
    r ^^^ (2 ^ t * r) = (2 ^ t + 1) * r - 2 ^ (t + 1) ∧
    ¬ (r ∣ (r ^^^ (2 ^ t * r))) := by
  intro t
  have hlo : 2 ^ t ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hhi : r < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) r
  have hand : r &&& (2 ^ t * r) = 2 ^ t := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    have hshift : 2 ^ t * r = r <<< t := by rw [Nat.shiftLeft_eq, mul_comm]
    rw [hshift, Nat.testBit_shiftLeft]
    by_cases hlt : i < t
    · have hne : t ≠ i := by omega
      have hnotle : ¬ (t ≤ i) := by omega
      simp [hne, hnotle]
    · by_cases heq : i = t
      · subst heq
        have hdiv : r / 2 ^ t = 1 := by
          have hhi' : r < 2 * 2 ^ t := by simpa [pow_succ, mul_comm] using hhi
          exact Nat.div_eq_of_lt_le (by simpa using hlo) hhi'
        have hrt : r.testBit t = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
          decide
        have hr0 : r.testBit 0 = true := by
          rw [Nat.testBit_zero]
          have hmod : r % 2 = 1 := Nat.odd_iff.mp hodd
          simp [hmod]
        simp [hrt, hr0]
      · have hgt : t + 1 ≤ i := by omega
        have hrlt : r < 2 ^ i := lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hgt)
        have hri : r.testBit i = false := Nat.testBit_lt_two_pow hrlt
        have hne : t ≠ i := by omega
        simp [hri, hne]
  have hadd : (r ^^^ (2 ^ t * r)) + 2 ^ (t + 1) = (2 ^ t + 1) * r := by
    have h := nat_xor_add_two_mul_and r (2 ^ t * r)
    rw [hand] at h
    have h2 : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ, mul_comm]
    have hmul : r + 2 ^ t * r = (2 ^ t + 1) * r := by ring
    omega
  have hxor : r ^^^ (2 ^ t * r) = (2 ^ t + 1) * r - 2 ^ (t + 1) := by omega
  have hndvd : ¬ (r ∣ (r ^^^ (2 ^ t * r))) := by
    intro hdvd
    have hdvd_pow : r ∣ 2 ^ (t + 1) := by
      have hsum : r ∣ (r ^^^ (2 ^ t * r)) + 2 ^ (t + 1) := by
        rw [hadd]
        exact dvd_mul_left r (2 ^ t + 1)
      exact (Nat.dvd_add_right hdvd).mp hsum
    have hcop : Nat.Coprime r (2 ^ (t + 1)) :=
      (Nat.coprime_two_right.mpr hodd).pow_right (t + 1)
    have h1 : r = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_pow))
    omega
  exact ⟨hand, hxor, hndvd⟩

/-- The cardinality of the residue-`x0` coset modulo `r` inside `Fin Q` equals
`1 + (Q - 1 - x0) / r` whenever `x0 < r ≤ Q`. -/
theorem coset_card_eq {Q r x0 : ℕ} (hr : 0 < r) (hx0 : x0 < r) (hQ : r ≤ Q) :
    (Finset.univ.filter (fun x : Fin Q => x.val % r = x0)).card = 1 + (Q - 1 - x0) / r := by
  let M := 1 + (Q - 1 - x0) / r
  have hbij :
      (Finset.univ.filter (fun x : Fin Q => x.val % r = x0)).card =
        (Finset.univ : Finset (Fin M)).card := by
    refine Finset.card_bij
      (fun (x : Fin Q) hx =>
        ⟨x.val / r, by
          have hmod : x.val % r = x0 := (Finset.mem_filter.mp hx).2
          have hdivmod : r * (x.val / r) + x.val % r = x.val := Nat.div_add_mod x.val r
          have hmul : x.val / r * r ≤ Q - 1 - x0 := by
            have hle : r * (x.val / r) ≤ Q - 1 - x0 := by omega
            linarith
          have hxdiv : x.val / r ≤ (Q - 1 - x0) / r := (Nat.le_div_iff_mul_le hr).mpr hmul
          omega⟩)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hdiv : a.val / r = b.val / r := congrArg Fin.val hab
      apply Fin.ext
      have ha' := Nat.div_add_mod a.val r
      have hb' := Nat.div_add_mod b.val r
      rw [hdiv] at ha'
      omega
    · intro j _
      have hj : j.val ≤ (Q - 1 - x0) / r := by
        have := j.isLt
        omega
      have hmul : j.val * r ≤ Q - 1 - x0 := (Nat.le_div_iff_mul_le hr).mp hj
      refine ⟨⟨x0 + j.val * r, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx0]
      · apply Fin.ext
        dsimp
        rw [Nat.add_mul_div_right x0 j.val hr, Nat.div_eq_of_lt hx0, zero_add]
  simpa [M] using hbij

/-- In the Shor regime `r ^ 2 < 2 ^ m` with `¬ (r ∣ 2 ^ m)`, the coset cardinality
`1 + (2 ^ m - 1 - x0) / r` is never a power of two, for any offset `x0 < r`. -/
theorem coset_count_not_pow_two {m r x0 : ℕ} (hr : 0 < r) (hx0 : x0 < r)
    (hQ : r ^ 2 < 2 ^ m) (hndvd : ¬ (r ∣ 2 ^ m)) :
    ∀ d : ℕ, 1 + (2 ^ m - 1 - x0) / r ≠ 2 ^ d := by
  intro d hM
  set Q := 2 ^ m
  set M := 1 + (Q - 1 - x0) / r
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1
    exact hndvd (one_dvd Q)
  have hQ5 : 5 ≤ Q := by
    have : 4 ≤ r ^ 2 := by nlinarith
    omega
  have hMr : r ≤ M := by
    have hrr : r * r ≤ Q - 1 := by
      have : r ^ 2 = r * r := sq r
      omega
    have hle : (r - 1) * r ≤ Q - 1 - x0 := by
      have hexp : (r - 1) * r + r = r * r := by
        cases r with
        | zero => omega
        | succ k => simp [Nat.succ_mul]
      omega
    have hq : r - 1 ≤ (Q - 1 - x0) / r := (Nat.le_div_iff_mul_le hr).mpr hle
    omega
  have hMQ : M < Q := by
    have hdiv_le : (Q - 1 - x0) / r ≤ (Q - 1) / 2 :=
      le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left hr2 (by decide))
    omega
  have hdm : d < m := by
    have hpow : 2 ^ d < 2 ^ m := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hMdvdQ : M ∣ Q := by
    rw [hM]
    exact Nat.pow_dvd_pow 2 (Nat.le_of_lt hdm)
  have hMdvdMr : M ∣ M * r := dvd_mul_right M r
  set q := (Q - 1 - x0) / r
  have hdivmod : r * q + (Q - 1 - x0) % r = Q - 1 - x0 := Nat.div_add_mod (Q - 1 - x0) r
  have hmodlt : (Q - 1 - x0) % r < r := Nat.mod_lt (Q - 1 - x0) hr
  have hMr_eq : M * r = r * q + r := by
    have : M = q + 1 := by omega
    rw [this]
    ring
  have hupper : M * r < Q + r := by omega
  have hlower : Q < M * r + r := by omega
  by_cases hle : M * r ≤ Q
  · have hdvd_sub : M ∣ Q - M * r := Nat.dvd_sub hMdvdQ hMdvdMr
    have hlt : Q - M * r < M := by omega
    have hzero : Q - M * r = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub hlt
    have hQeq : Q = M * r := by omega
    exact hndvd ⟨M, by linarith⟩
  · have hdvd_sub : M ∣ M * r - Q := Nat.dvd_sub hMdvdMr hMdvdQ
    have hlt : M * r - Q < M := by omega
    have hzero : M * r - Q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub hlt
    omega

private theorem pow_two_sub_one_xor {k u : ℕ} (hu : u < 2 ^ k) :
    (2 ^ k - 1) ^^^ u = 2 ^ k - 1 - u := by
  have hand : (2 ^ k - 1) &&& u = u := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < k
    · rw [Nat.testBit_two_pow_sub_one]
      simp [hi]
    · have hult : u < 2 ^ i :=
        lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hult]
      simp
  have hadd := nat_xor_add_two_mul_and (2 ^ k - 1) u
  rw [hand] at hadd
  omega

private theorem testBit_mul_two_pow_add {k x y i : ℕ} (hy : y < 2 ^ k) :
    (x * 2 ^ k + y).testBit i = if i < k then y.testBit i else x.testBit (i - k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hi
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hk : k = i + (k - i) := by omega
    have hki : 1 ≤ k - i := by omega
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, ← hk]
    have hsplit : x * 2 ^ k + y = 2 ^ i * (x * 2 ^ (k - i)) + y := by
      rw [hpow]
      ring
    rw [hsplit, Nat.mul_add_div (Nat.two_pow_pos i)]
    have heven : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨c, hc⟩
    have hmod : (x * 2 ^ (k - i) + y / 2 ^ i) % 2 = (y / 2 ^ i) % 2 := by
      rw [hc]
      have : x * (2 * c) + y / 2 ^ i = y / 2 ^ i + 2 * (x * c) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    rw [hmod]
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hi' : i = k + (i - k) := by omega
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add, ← hi']
    have hcomm : x * 2 ^ k + y = 2 ^ k * x + y := by ring
    rw [hpow, ← Nat.div_div_eq_div_mul, hcomm, Nat.mul_add_div (Nat.two_pow_pos k),
      Nat.div_eq_of_lt hy, add_zero]

private theorem mul_two_pow_add_xor {k x1 y1 x2 y2 : ℕ} (hy1 : y1 < 2 ^ k) (hy2 : y2 < 2 ^ k) :
    (x1 * 2 ^ k + y1) ^^^ (x2 * 2 ^ k + y2) = (x1 ^^^ x2) * 2 ^ k + (y1 ^^^ y2) := by
  have hy12 : y1 ^^^ y2 < 2 ^ k := Nat.xor_lt_two_pow hy1 hy2
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_mul_two_pow_add hy1, testBit_mul_two_pow_add hy2,
    testBit_mul_two_pow_add hy12]
  split_ifs with hi
  · rw [Nat.testBit_xor]
  · rw [Nat.testBit_xor]

/-- For `B = 2 ^ k` (`k ≥ 3`), every multiple `j * (B - 1) < B ^ 2` lies either in the two-element
affine line `{0, B ^ 2 - 1}` or in the size-`B` affine subspace
`{u * B + ((B - 1) ^^^ u) | u < B}`, which is disjoint from `{0, B ^ 2 - 1}` and closed under
three-term bitwise XOR. This certifies H21's sharp `χ(C) = 2` infinite family. -/
theorem sharp_stabilizer_rank_two_decomposition {k : ℕ} (hk : 3 ≤ k) :
    let B := 2 ^ k
    (∀ j : ℕ, j * (B - 1) < B ^ 2 →
      j * (B - 1) = 0 ∨ j * (B - 1) = B ^ 2 - 1 ∨
        ∃ u < B, j * (B - 1) = u * B + ((B - 1) ^^^ u)) ∧
    (∀ u < B, (u + 1) * (B - 1) = u * B + ((B - 1) ^^^ u) ∧
      u * B + ((B - 1) ^^^ u) < B ^ 2 ∧
      u * B + ((B - 1) ^^^ u) ≠ 0 ∧
      u * B + ((B - 1) ^^^ u) ≠ B ^ 2 - 1) ∧
    (∀ u < B, ∀ v < B, ∀ w < B,
      (u * B + ((B - 1) ^^^ u)) ^^^ (v * B + ((B - 1) ^^^ v)) ^^^ (w * B + ((B - 1) ^^^ w)) =
        (u ^^^ v ^^^ w) * B + ((B - 1) ^^^ (u ^^^ v ^^^ w)) ∧
        (u ^^^ v ^^^ w) < B) := by
  intro B
  have hB8 : 8 ≤ B := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa [B] using this
  have hB1 : 1 ≤ B := by omega
  have hmid : ∀ u < B, (u + 1) * (B - 1) = u * B + ((B - 1) ^^^ u) := by
    intro u hu
    have hxor : (B - 1) ^^^ u = B - 1 - u := pow_two_sub_one_xor hu
    rw [hxor]
    zify [hB1, show u ≤ B - 1 by omega]
    ring
  have hBsq : (B + 1) * (B - 1) = B ^ 2 - 1 := by
    have h1 : 1 ≤ B ^ 2 := by nlinarith
    zify [hB1, h1]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    by_cases hj0 : j = 0
    · left
      simp [hj0]
    · by_cases hjB : j ≤ B
      · right
        right
        refine ⟨j - 1, by omega, ?_⟩
        have hj1 : (j - 1) + 1 = j := by omega
        rw [← hmid (j - 1) (by omega), hj1]
      · by_cases hjB1 : j = B + 1
        · right
          left
          rw [hjB1, hBsq]
        · exfalso
          have hge : B + 2 ≤ j := by omega
          have h1 : (B + 2) * (B - 1) ≤ j * (B - 1) := Nat.mul_le_mul_right (B - 1) hge
          have h2 : B ^ 2 < (B + 2) * (B - 1) := by
            zify [hB1]
            nlinarith
          omega
  · intro u hu
    have heq := hmid u hu
    have hxor : (B - 1) ^^^ u = B - 1 - u := pow_two_sub_one_xor hu
    have hlt : u * B + ((B - 1) ^^^ u) < B ^ 2 := by
      rw [hxor]
      have h1 : u * B ≤ (B - 1) * B := Nat.mul_le_mul_right B (by omega)
      have h2 : (B - 1) * B + B = B ^ 2 := by
        zify [hB1]
        ring
      omega
    have hne0 : u * B + ((B - 1) ^^^ u) ≠ 0 := by
      rw [← heq]
      intro hzero
      have := mul_eq_zero.mp hzero
      omega
    have hneTop : u * B + ((B - 1) ^^^ u) ≠ B ^ 2 - 1 := by
      rw [← heq, ← hBsq]
      intro htop
      have hcancel := Nat.eq_of_mul_eq_mul_right (by omega : 0 < B - 1) htop
      omega
    exact ⟨heq, hlt, hne0, hneTop⟩
  · intro u hu v hv w hw
    have huv : u ^^^ v < B := Nat.xor_lt_two_pow hu hv
    have huvw : u ^^^ v ^^^ w < B := Nat.xor_lt_two_pow huv hw
    have hyu : (B - 1) ^^^ u < B := by
      have h : (B - 1) ^^^ u = B - 1 - u := pow_two_sub_one_xor hu
      omega
    have hyv : (B - 1) ^^^ v < B := by
      have h : (B - 1) ^^^ v = B - 1 - v := pow_two_sub_one_xor hv
      omega
    have hyw : (B - 1) ^^^ w < B := by
      have h : (B - 1) ^^^ w = B - 1 - w := pow_two_sub_one_xor hw
      omega
    have hyuv : ((B - 1) ^^^ u) ^^^ ((B - 1) ^^^ v) < B := Nat.xor_lt_two_pow hyu hyv
    refine ⟨?_, huvw⟩
    rw [mul_two_pow_add_xor hyu hyv, mul_two_pow_add_xor hyuv hyw]
    congr 1
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_xor, Bool.xor_comm, Bool.xor_left_comm]

private theorem gcd_semiprime_of_dvd_not_dvd {p q a : ℕ} (hq : Nat.Prime q)
    (hpa : p ∣ a) (hqa : ¬ (q ∣ a)) : Nat.gcd a (p * q) = p := by
  have hcop : Nat.Coprime q a := hq.coprime_iff_not_dvd.mpr hqa
  rw [Nat.gcd_comm, hcop.gcd_mul_right_cancel p, Nat.gcd_comm]
  exact Nat.gcd_eq_right hpa

/-- Two representations `N = x1 ^ 2 + d * y1 ^ 2 = x2 ^ 2 + d * y2 ^ 2` of a semiprime `N = p * q`
whose cross-terms `x1 * y2 ± x2 * y1` are not divisible by `N` satisfy the exact product identity
and split `N` into `{p, q}` via their two gcds. -/
theorem cornacchia_two_rep_split {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) {d x1 y1 x2 y2 : ℤ}
    (hrep1 : x1 ^ 2 + d * y1 ^ 2 = (p * q : ℕ))
    (hrep2 : x2 ^ 2 + d * y2 ^ 2 = (p * q : ℕ))
    (hndvd_minus : ¬ (((p * q : ℕ) : ℤ) ∣ (x1 * y2 - x2 * y1)))
    (hndvd_plus : ¬ (((p * q : ℕ) : ℤ) ∣ (x1 * y2 + x2 * y1))) :
    (x1 * y2 - x2 * y1) * (x1 * y2 + x2 * y1) = ((p * q : ℕ) : ℤ) * (y2 ^ 2 - y1 ^ 2) ∧
    ({Nat.gcd (Int.natAbs (x1 * y2 - x2 * y1)) (p * q),
      Nat.gcd (Int.natAbs (x1 * y2 + x2 * y1)) (p * q)} : Finset ℕ) = {p, q} := by
  have hid :
      (x1 * y2 - x2 * y1) * (x1 * y2 + x2 * y1) = ((p * q : ℕ) : ℤ) * (y2 ^ 2 - y1 ^ 2) := by
    calc
      (x1 * y2 - x2 * y1) * (x1 * y2 + x2 * y1)
          = (x1 ^ 2 + d * y1 ^ 2) * y2 ^ 2 - (x2 ^ 2 + d * y2 ^ 2) * y1 ^ 2 := by ring
      _ = ((p * q : ℕ) : ℤ) * (y2 ^ 2 - y1 ^ 2) := by rw [hrep1, hrep2]; ring
  refine ⟨hid, ?_⟩
  set dm := Int.natAbs (x1 * y2 - x2 * y1)
  set dp := Int.natAbs (x1 * y2 + x2 * y1)
  have hprod_dvd : p * q ∣ dm * dp := by
    have hnat : dm * dp = (p * q) * Int.natAbs (y2 ^ 2 - y1 ^ 2) := by
      have h := congrArg Int.natAbs hid
      simpa [dm, dp, Int.natAbs_mul] using h
    exact ⟨Int.natAbs (y2 ^ 2 - y1 ^ 2), hnat⟩
  have hp_dvd : p ∣ dm ∨ p ∣ dp := hp.dvd_mul.mp ((dvd_mul_right p q).trans hprod_dvd)
  have hq_dvd : q ∣ dm ∨ q ∣ dp := hq.dvd_mul.mp ((dvd_mul_left q p).trans hprod_dvd)
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hnot_both_m : ¬ (p ∣ dm ∧ q ∣ dm) := by
    rintro ⟨hpm, hqm⟩
    exact hndvd_minus (Int.natCast_dvd.mpr (hcop_pq.mul_dvd_of_dvd_of_dvd hpm hqm))
  have hnot_both_p : ¬ (p ∣ dp ∧ q ∣ dp) := by
    rintro ⟨hpp, hqp⟩
    exact hndvd_plus (Int.natCast_dvd.mpr (hcop_pq.mul_dvd_of_dvd_of_dvd hpp hqp))
  rcases hp_dvd with hpm | hpp
  · have hnotqm : ¬ (q ∣ dm) := fun hqm => hnot_both_m ⟨hpm, hqm⟩
    have hqp : q ∣ dp := hq_dvd.resolve_left hnotqm
    have hnotpp : ¬ (p ∣ dp) := fun hpp => hnot_both_p ⟨hpp, hqp⟩
    have hgm : Nat.gcd dm (p * q) = p := gcd_semiprime_of_dvd_not_dvd hq hpm hnotqm
    have hgp : Nat.gcd dp (p * q) = q := by
      rw [mul_comm]
      exact gcd_semiprime_of_dvd_not_dvd hp hqp hnotpp
    rw [hgm, hgp]
  · have hnotqp : ¬ (q ∣ dp) := fun hqp => hnot_both_p ⟨hpp, hqp⟩
    have hqm : q ∣ dm := hq_dvd.resolve_right hnotqp
    have hnotpm : ¬ (p ∣ dm) := fun hpm => hnot_both_m ⟨hpm, hqm⟩
    have hgm : Nat.gcd dm (p * q) = q := by
      rw [mul_comm]
      exact gcd_semiprime_of_dvd_not_dvd hp hqm hnotpm
    have hgp : Nat.gcd dp (p * q) = p := gcd_semiprime_of_dvd_not_dvd hq hpp hnotqp
    rw [hgm, hgp, Finset.pair_comm]

/-- For a semiprime `N = p * q`, any primitive representation `N = x ^ 2 + d * y ^ 2` has `y`
coprime to `N`, and any two such representations whose associated modular roots `z1, z2` of
`-d mod N` are inequivalent (`z1 ≠ z2` and `z1 ≠ -z2`) split `N` into `{p, q}`. -/
theorem cornacchia_primitive_root_split {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) {d x1 y1 x2 y2 : ℤ}
    (hprim1 : Int.gcd x1 y1 = 1) (hprim2 : Int.gcd x2 y2 = 1)
    (hrep1 : x1 ^ 2 + d * y1 ^ 2 = (p * q : ℕ))
    (hrep2 : x2 ^ 2 + d * y2 ^ 2 = (p * q : ℕ))
    {z1 z2 : ZMod (p * q)}
    (hz1 : (y1 : ZMod (p * q)) * z1 = (x1 : ZMod (p * q)))
    (hz2 : (y2 : ZMod (p * q)) * z2 = (x2 : ZMod (p * q)))
    (hne1 : z1 ≠ z2) (hne2 : z1 ≠ -z2) :
    IsUnit (y1 : ZMod (p * q)) ∧
    IsUnit (y2 : ZMod (p * q)) ∧
    z1 ^ 2 = -(d : ZMod (p * q)) ∧
    z2 ^ 2 = -(d : ZMod (p * q)) ∧
    ({Nat.gcd (Int.natAbs (x1 * y2 - x2 * y1)) (p * q),
      Nat.gcd (Int.natAbs (x1 * y2 + x2 * y1)) (p * q)} : Finset ℕ) = {p, q} := by
  have hN0 : (((p * q : ℕ) : ℤ) : ZMod (p * q)) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_self]
  have y_unit : ∀ {x y : ℤ}, Int.gcd x y = 1 → x ^ 2 + d * y ^ 2 = (p * q : ℕ) →
      IsUnit (y : ZMod (p * q)) := by
    intro x y hprim hrep
    have hcop : Nat.Coprime y.natAbs (p * q) := by
      refine Nat.coprime_of_dvd fun r hr hry hrN => ?_
      have hr_dvd_x2 : r ∣ x.natAbs ^ 2 := by
        have h1 : (r : ℤ) ∣ (p * q : ℕ) := Int.natCast_dvd_natCast.mpr hrN
        have h2 : (r : ℤ) ∣ y := Int.natCast_dvd.mpr hry
        have hx2 : (r : ℤ) ∣ x ^ 2 := by
          have : x ^ 2 = ((p * q : ℕ) : ℤ) - d * y ^ 2 := by linarith
          rw [this]
          exact dvd_sub h1 (dvd_mul_of_dvd_right (dvd_pow h2 (by decide)) d)
        simpa [Int.natAbs_pow] using Int.natCast_dvd.mp hx2
      have hr_dvd_x : r ∣ x.natAbs := hr.dvd_of_dvd_pow hr_dvd_x2
      have hr1 : r ∣ 1 := hprim ▸ Nat.dvd_gcd hr_dvd_x hry
      exact hr.ne_one (Nat.eq_one_of_dvd_one hr1)
    have hcopZ : IsCoprime y ((p * q : ℕ) : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr hcop
    rcases hcopZ with ⟨a, b, hab⟩
    have hcast : (y : ZMod (p * q)) * (a : ZMod (p * q)) = 1 := by
      have h := congrArg (Int.cast (R := ZMod (p * q))) hab
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, hN0, mul_zero, add_zero, Int.cast_one] at h
      rw [mul_comm (y : ZMod (p * q)) (a : ZMod (p * q))]
      exact h
    exact isUnit_iff_exists_inv.mpr ⟨(a : ZMod (p * q)), hcast⟩
  have hu1 : IsUnit (y1 : ZMod (p * q)) := y_unit hprim1 hrep1
  have hu2 : IsUnit (y2 : ZMod (p * q)) := y_unit hprim2 hrep2
  have root_sq : ∀ {x y : ℤ} {z : ZMod (p * q)},
      x ^ 2 + d * y ^ 2 = (p * q : ℕ) → IsUnit (y : ZMod (p * q)) →
      (y : ZMod (p * q)) * z = (x : ZMod (p * q)) → z ^ 2 = -(d : ZMod (p * q)) := by
    intro x y z hrep huy hz
    have h0 : (x : ZMod (p * q)) ^ 2 + (d : ZMod (p * q)) * (y : ZMod (p * q)) ^ 2 = 0 := by
      have h := congrArg (Int.cast (R := ZMod (p * q))) hrep
      rw [Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_pow, hN0] at h
      exact h
    have hfac : (y : ZMod (p * q)) ^ 2 * (z ^ 2 + (d : ZMod (p * q))) = 0 := by
      calc
        (y : ZMod (p * q)) ^ 2 * (z ^ 2 + (d : ZMod (p * q)))
            = ((y : ZMod (p * q)) * z) ^ 2 + (d : ZMod (p * q)) * (y : ZMod (p * q)) ^ 2 := by
              ring
        _ = (x : ZMod (p * q)) ^ 2 + (d : ZMod (p * q)) * (y : ZMod (p * q)) ^ 2 := by rw [hz]
        _ = 0 := h0
    have hsum0 : z ^ 2 + (d : ZMod (p * q)) = 0 := (huy.pow 2).mul_right_eq_zero.mp hfac
    exact eq_neg_of_add_eq_zero_left hsum0
  have hsq1 : z1 ^ 2 = -(d : ZMod (p * q)) := root_sq hrep1 hu1 hz1
  have hsq2 : z2 ^ 2 = -(d : ZMod (p * q)) := root_sq hrep2 hu2 hz2
  have hndvd_minus : ¬ (((p * q : ℕ) : ℤ) ∣ (x1 * y2 - x2 * y1)) := by
    intro hdvd
    have hzero : ((x1 * y2 - x2 * y1 : ℤ) : ZMod (p * q)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    have hfac : ((y1 : ZMod (p * q)) * (y2 : ZMod (p * q))) * (z1 - z2) = 0 := by
      calc
        ((y1 : ZMod (p * q)) * (y2 : ZMod (p * q))) * (z1 - z2)
            = ((y1 : ZMod (p * q)) * z1) * (y2 : ZMod (p * q)) -
                ((y2 : ZMod (p * q)) * z2) * (y1 : ZMod (p * q)) := by ring
        _ = (x1 : ZMod (p * q)) * (y2 : ZMod (p * q)) -
              (x2 : ZMod (p * q)) * (y1 : ZMod (p * q)) := by rw [hz1, hz2]
        _ = ((x1 * y2 - x2 * y1 : ℤ) : ZMod (p * q)) := by push_cast; ring
        _ = 0 := hzero
    exact hne1 (sub_eq_zero.mp ((hu1.mul hu2).mul_right_eq_zero.mp hfac))
  have hndvd_plus : ¬ (((p * q : ℕ) : ℤ) ∣ (x1 * y2 + x2 * y1)) := by
    intro hdvd
    have hzero : ((x1 * y2 + x2 * y1 : ℤ) : ZMod (p * q)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    have hfac : ((y1 : ZMod (p * q)) * (y2 : ZMod (p * q))) * (z1 + z2) = 0 := by
      calc
        ((y1 : ZMod (p * q)) * (y2 : ZMod (p * q))) * (z1 + z2)
            = ((y1 : ZMod (p * q)) * z1) * (y2 : ZMod (p * q)) +
                ((y2 : ZMod (p * q)) * z2) * (y1 : ZMod (p * q)) := by ring
        _ = (x1 : ZMod (p * q)) * (y2 : ZMod (p * q)) +
              (x2 : ZMod (p * q)) * (y1 : ZMod (p * q)) := by rw [hz1, hz2]
        _ = ((x1 * y2 + x2 * y1 : ℤ) : ZMod (p * q)) := by push_cast; ring
        _ = 0 := hzero
    exact hne2 (eq_neg_of_add_eq_zero_left ((hu1.mul hu2).mul_right_eq_zero.mp hfac))
  exact ⟨hu1, hu2, hsq1, hsq2,
    (cornacchia_two_rep_split hp hq hpq hrep1 hrep2 hndvd_minus hndvd_plus).2⟩

/-- For `d = 5` and the balanced semiprime `N = 667 = 23 * 29`, `-5` is a square modulo `667`, yet
`x ^ 2 + 5 * y ^ 2 = 667` has no integer solutions because `667 ≡ 2 (mod 5)`. -/
theorem cornacchia_nonrep_667 :
    667 = 23 * 29 ∧ Nat.Prime 23 ∧ Nat.Prime 29 ∧
    (100 : ZMod 667) ^ 2 = -5 ∧
    ∀ x y : ℤ, x ^ 2 + 5 * y ^ 2 ≠ 667 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro x y h
  have hm : (x : ZMod 5) ^ 2 = (2 : ZMod 5) := by
    have hcast := congrArg (Int.cast (R := ZMod 5)) h
    push_cast at hcast
    have h5 : (5 : ZMod 5) = 0 := by decide
    have h667 : (667 : ZMod 5) = 2 := by decide
    rw [h5, zero_mul, add_zero, h667] at hcast
    exact hcast
  have hno : ∀ z : ZMod 5, z ^ 2 ≠ 2 := by decide
  exact hno (x : ZMod 5) hm

/-! ## H22: Elliptic point-counting sums, composite Hasse width, and Frobenius-root failure -/

/-- Exact mixed-twist sum, difference, divisibility, and gcd identities for the projective
semiprime elliptic-curve counts `M = u * (q + 1 - a)` and `Md = u * (q + 1 + a)`. -/
theorem elliptic_twist_mixed_sum (u q a : ℤ) :
    let M := u * (q + 1 - a)
    let Md := u * (q + 1 + a)
    M + Md = 2 * u * (q + 1) ∧
    M - Md = -2 * u * a ∧
    u ∣ (Int.gcd M Md : ℤ) ∧
    Int.gcd M Md = u.natAbs * Int.gcd (q + 1 - a) (2 * a) := by
  intro M Md
  have h1 : Int.gcd M Md = u.natAbs * Int.gcd (q + 1 - a) (q + 1 + a) := by
    simp only [M, Md, Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left]
  have h2 : Int.gcd (q + 1 - a) (q + 1 + a) = Int.gcd (q + 1 - a) (2 * a) := by
    apply Nat.dvd_antisymm
    · have hl : (Int.gcd (q + 1 - a) (q + 1 + a) : ℤ) ∣ (q + 1 - a) :=
        Int.gcd_dvd_left (q + 1 - a) (q + 1 + a)
      have hr : (Int.gcd (q + 1 - a) (q + 1 + a) : ℤ) ∣ (q + 1 + a) :=
        Int.gcd_dvd_right (q + 1 - a) (q + 1 + a)
      have hdiff : (Int.gcd (q + 1 - a) (q + 1 + a) : ℤ) ∣ 2 * a := by
        simpa [show (q + 1 + a) - (q + 1 - a) = 2 * a by ring] using dvd_sub hr hl
      exact Int.dvd_gcd hl hdiff
    · have hl : (Int.gcd (q + 1 - a) (2 * a) : ℤ) ∣ (q + 1 - a) :=
        Int.gcd_dvd_left (q + 1 - a) (2 * a)
      have hr : (Int.gcd (q + 1 - a) (2 * a) : ℤ) ∣ (2 * a) :=
        Int.gcd_dvd_right (q + 1 - a) (2 * a)
      have hadd : (Int.gcd (q + 1 - a) (2 * a) : ℤ) ∣ (q + 1 + a) := by
        simpa [show (q + 1 - a) + 2 * a = q + 1 + a by ring] using dvd_add hl hr
      exact Int.dvd_gcd hl hadd
  have hdvd : u ∣ (Int.gcd M Md : ℤ) := by
    rw [Int.dvd_natCast, h1]
    exact dvd_mul_right u.natAbs _
  exact ⟨by ring, by ring, hdvd, by rw [h1, h2]⟩

/-- Exact algebraic width of the composite Hasse interval
`[(p + 1 - hp) * (q + 1 - hq), (p + 1 + hp) * (q + 1 + hq)]`. -/
theorem composite_hasse_interval_width {R : Type*} [CommRing R] (p q hp hq : R) :
    (p + 1 + hp) * (q + 1 + hq) - (p + 1 - hp) * (q + 1 - hq) =
      2 * ((p + 1) * hq + (q + 1) * hp) := by
  ring

/-- Over the prime field `ZMod p`, the composite Frobenius polynomial `X ^ (p * q) - X` detects the
fixed points of `a ↦ a ^ q` rather than all `ZMod p`-rational roots. -/
theorem composite_frobenius_root_iff {p : ℕ} [Fact (Nat.Prime p)] (q : ℕ) (a : ZMod p) :
    (X - C a : (ZMod p)[X]) ∣ (X ^ (p * q) - X) ↔ a ^ q = a := by
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, pow_mul, ZMod.pow_card, sub_eq_zero]

private theorem cyclotomic3_dvd_X_pow_three_mul_succ_sub_X {R : Type*} [CommRing R] (k : ℕ) :
    (X ^ 2 + X + 1 : R[X]) ∣ (X ^ (3 * k + 1) - X) := by
  have h1 : (X ^ 2 + X + 1 : R[X]) ∣ (X ^ 3 - 1) := ⟨X - 1, by ring⟩
  have h2 : (X ^ 3 - 1 : R[X]) ∣ ((X ^ 3) ^ k - 1 ^ k) :=
    sub_dvd_pow_sub_pow (X ^ 3) 1 k
  have h3 : ((X ^ 3) ^ k - 1 ^ k : R[X]) ∣ (X ^ (3 * k + 1) - X) := by
    refine ⟨X, ?_⟩
    rw [one_pow, ← pow_mul, sub_mul, one_mul, pow_succ]
  exact h1.trans (h2.trans h3)

/-- At `N = 44503 = 191 * 233`, composite exponentiation maps `2 ↦ 40 ≠ 2 (mod 191)` so `X - 2`
does not divide `X ^ 44503 - X` modulo `191`, whereas the quadratic factor `X ^ 2 + X + 1` divides
`X ^ 44503 - X` modulo both `191` and `233` because `3 ∣ 44502`. -/
theorem composite_frobenius_counterexample_44503 :
    44503 = 191 * 233 ∧
    2 ^ (191 * 233) % 191 = 40 ∧
    2 ^ (191 * 233) % 191 ≠ 2 ∧
    ¬ ((X - C (2 : ZMod 191)) ∣ (X ^ 44503 - X)) ∧
    ((X ^ 2 + X + 1 : (ZMod 191)[X]) ∣ (X ^ 44503 - X)) ∧
    ((X ^ 2 + X + 1 : (ZMod 233)[X]) ∣ (X ^ 44503 - X)) := by
  have hne2 : (2 : ZMod 191) ≠ 0 := by decide
  have h43 : (2 : ZMod 191) ^ 43 = 40 := by decide
  have hval40 : (40 : ZMod 191).val = 40 := by decide
  have h40ne2 : (40 : ZMod 191) ≠ 2 := by decide
  have hdvd191 : (X ^ 2 + X + 1 : (ZMod 191)[X]) ∣ (X ^ 44503 - X) := by
    rw [show (44503 : ℕ) = 3 * 14834 + 1 by norm_num]
    exact cyclotomic3_dvd_X_pow_three_mul_succ_sub_X 14834
  have hdvd233 : (X ^ 2 + X + 1 : (ZMod 233)[X]) ∣ (X ^ 44503 - X) := by
    rw [show (44503 : ℕ) = 3 * 14834 + 1 by norm_num]
    exact cyclotomic3_dvd_X_pow_three_mul_succ_sub_X 14834
  have hpow : (2 : ZMod 191) ^ (191 * 233) = 40 := by
    have : Fact (Nat.Prime 191) := ⟨by norm_num⟩
    have h190 : (2 : ZMod 191) ^ 190 = 1 := ZMod.pow_card_sub_one_eq_one hne2
    have hpow233 : (2 : ZMod 191) ^ 233 = 40 := by
      rw [show (233 : ℕ) = 190 + 43 by norm_num, pow_add, h190, one_mul, h43]
    rw [pow_mul, ZMod.pow_card, hpow233]
  have hmod : 2 ^ (191 * 233) % 191 = 40 := by
    have hval := congrArg ZMod.val hpow
    have hcast : ((2 ^ (191 * 233) : ℕ) : ZMod 191) = (2 : ZMod 191) ^ (191 * 233) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [← hcast, ZMod.val_natCast, hval40] at hval
    exact hval
  have hnotroot : ¬ ((X - C (2 : ZMod 191)) ∣ (X ^ 44503 - X)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero,
      show (44503 : ℕ) = 191 * 233 by norm_num, hpow]
    exact h40ne2
  exact ⟨by norm_num, hmod, by omega, hnotroot, hdvd191, hdvd233⟩

/-! ## H24: Hyperplane collision probability and `T`-sample TV data-processing bounds -/

/-- Over `ZMod p` (`p` prime) in dimension `d ≥ 1`, every nonzero vector `u` is orthogonal to
exactly `p ^ (d - 1) - 1` nonzero vectors, giving strict collision probability `< 1 / p`. -/
theorem hyperplane_nonzero_card {p d : ℕ} [Fact (Nat.Prime p)] (hd : 1 ≤ d)
    {u : Fin d → ZMod p} (hu : u ≠ 0) :
    (Finset.univ.filter (fun v : Fin d → ZMod p => v ≠ 0 ∧ dotProduct v u = 0)).card =
      p ^ (d - 1) - 1 ∧
    ((p ^ (d - 1) - 1 : ℝ) / (p ^ d - 1 : ℝ)) < 1 / (p : ℝ) := by
  classical
  let φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun v => dotProduct v u
      map_add' := fun v w => add_dotProduct v w u
      map_smul' := fun c v => smul_dotProduct c v u }
  have hrange : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    have hex : ∃ i : Fin d, u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    rcases hex with ⟨i, hi⟩
    refine ⟨Pi.single i (c * (u i)⁻¹), ?_⟩
    show dotProduct (Pi.single i (c * (u i)⁻¹)) u = c
    rw [single_dotProduct, mul_assoc, inv_mul_cancel₀ hi, mul_one]
  have hfinrank_ker : Module.finrank (ZMod p) (LinearMap.ker φ) = d - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    omega
  have hcard_ker : Fintype.card (LinearMap.ker φ) = p ^ (d - 1) := by
    have hnat := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker φ)
    rw [hfinrank_ker, ZMod.card] at hnat
    exact hnat
  have hcard_plane :
      (Finset.univ.filter (fun v : Fin d → ZMod p => dotProduct v u = 0)).card = p ^ (d - 1) := by
    have heq : (Finset.univ.filter (fun v : Fin d → ZMod p => dotProduct v u = 0)).card =
        Fintype.card (LinearMap.ker φ) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    rw [heq, hcard_ker]
  have hcard_nz :
      (Finset.univ.filter (fun v : Fin d → ZMod p => v ≠ 0 ∧ dotProduct v u = 0)).card =
        p ^ (d - 1) - 1 := by
    have herase :
        Finset.univ.filter (fun v : Fin d → ZMod p => v ≠ 0 ∧ dotProduct v u = 0) =
          (Finset.univ.filter (fun v : Fin d → ZMod p => dotProduct v u = 0)).erase 0 := by
      ext v
      simp [and_comm]
    have h0mem : (0 : Fin d → ZMod p) ∈
        Finset.univ.filter (fun v : Fin d → ZMod p => dotProduct v u = 0) := by
      simp
    rw [herase, Finset.card_erase_of_mem h0mem, hcard_plane]
  refine ⟨hcard_nz, ?_⟩
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : Nat.Prime p).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpd_gt : (1 : ℝ) < (p : ℝ) ^ d := one_lt_pow₀ hp_gt (by omega)
  have hden : (0 : ℝ) < (p : ℝ) ^ d - 1 := by linarith
  rw [div_lt_div_iff₀ hden hp_pos]
  have hmul : (p : ℝ) ^ (d - 1) * (p : ℝ) = (p : ℝ) ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  linarith

noncomputable section

/-- Total variation distance (half the `ℓ¹` distance) between two finite weight functions. -/
def tvDist {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |P a - Q a|

/-- Pushforward of a finite weight function through a Markov kernel `K : α → β → ℝ`. -/
def pushK {α β : Type*} [Fintype α] (K : α → β → ℝ) (P : α → ℝ) (b : β) : ℝ :=
  ∑ a : α, P a * K a b

/-- The `T`-fold independent product weight function on `Fin T → α`. -/
def prodLaw {α : Type*} (T : ℕ) (P : α → ℝ) (x : Fin T → α) : ℝ :=
  ∏ i : Fin T, P (x i)

/-- Probability mass assigned to a Boolean event under a finite weight function. -/
def probEvent {α : Type*} [Fintype α] (P : α → ℝ) (E : α → Bool) : ℝ :=
  ∑ a : α, if E a then P a else 0

/-- Data-processing inequality for total variation distance under any finite Markov kernel. -/
theorem tv_kernel_contraction {α β : Type*} [Fintype α] [Fintype β]
    (K : α → β → ℝ) (P Q : α → ℝ)
    (hK_nonneg : ∀ a b, 0 ≤ K a b) (hK_sum : ∀ a, ∑ b : β, K a b = 1) :
    tvDist (pushK K P) (pushK K Q) ≤ tvDist P Q := by
  unfold tvDist pushK
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  calc
    ∑ b : β, |∑ a : α, P a * K a b - ∑ a : α, Q a * K a b|
        = ∑ b : β, |∑ a : α, (P a - Q a) * K a b| := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun a _ => (sub_mul (P a) (Q a) (K a b)).symm
    _ ≤ ∑ b : β, ∑ a : α, |(P a - Q a) * K a b| :=
          Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : β, ∑ a : α, |P a - Q a| * K a b := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (hK_nonneg a b)]
    _ = ∑ a : α, |P a - Q a| * ∑ b : β, K a b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ a : α, |P a - Q a| := by
          simp [hK_sum]

private theorem tv_pair_subadd {α β : Type*} [Fintype α] [Fintype β]
    (P1 Q1 : α → ℝ) (P2 Q2 : β → ℝ)
    (hQ1_nonneg : ∀ a, 0 ≤ Q1 a) (hQ1_sum : ∑ a : α, Q1 a = 1)
    (hP2_nonneg : ∀ b, 0 ≤ P2 b) (hP2_sum : ∑ b : β, P2 b = 1) :
    tvDist (fun p : α × β => P1 p.1 * P2 p.2) (fun p => Q1 p.1 * Q2 p.2) ≤
      tvDist P1 Q1 + tvDist P2 Q2 := by
  unfold tvDist
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Fintype.sum_prod_type]
  calc
    ∑ a : α, ∑ b : β, |P1 a * P2 b - Q1 a * Q2 b|
        ≤ ∑ a : α, ∑ b : β, (|P1 a - Q1 a| * P2 b + Q1 a * |P2 b - Q2 b|) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have hsplit : P1 a * P2 b - Q1 a * Q2 b =
              (P1 a - Q1 a) * P2 b + Q1 a * (P2 b - Q2 b) := by ring
          rw [hsplit]
          calc
            |(P1 a - Q1 a) * P2 b + Q1 a * (P2 b - Q2 b)|
                ≤ |(P1 a - Q1 a) * P2 b| + |Q1 a * (P2 b - Q2 b)| := abs_add_le _ _
            _ = |P1 a - Q1 a| * P2 b + Q1 a * |P2 b - Q2 b| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hP2_nonneg b), abs_of_nonneg (hQ1_nonneg a)]
    _ = (∑ a : α, |P1 a - Q1 a| * ∑ b : β, P2 b) +
          (∑ a : α, Q1 a) * (∑ b : β, |P2 b - Q2 b|) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ a : α, |P1 a - Q1 a| + ∑ b : β, |P2 b - Q2 b| := by
          simp [hP2_sum, hQ1_sum]

private theorem prodLaw_nonneg {α : Type*} (T : ℕ) {P : α → ℝ}
    (hP_nonneg : ∀ a, 0 ≤ P a) (x : Fin T → α) : 0 ≤ prodLaw T P x :=
  Finset.prod_nonneg fun i _ => hP_nonneg (x i)

private theorem prodLaw_sum_eq_one {α : Type*} [Fintype α] (T : ℕ) {P : α → ℝ}
    (hP_sum : ∑ a : α, P a = 1) : ∑ x : Fin T → α, prodLaw T P x = 1 := by
  unfold prodLaw
  rw [← Fintype.prod_sum (fun (_ : Fin T) a => P a)]
  simp [hP_sum]

/-- Tensorization of total variation distance across `T` independent draws from finite
probability distributions `P` and `Q`. -/
theorem tv_product_tensorization {α : Type*} [Fintype α] (T : ℕ) (P Q : α → ℝ)
    (hP_nonneg : ∀ a, 0 ≤ P a) (hP_sum : ∑ a : α, P a = 1)
    (hQ_nonneg : ∀ a, 0 ≤ Q a) (hQ_sum : ∑ a : α, Q a = 1) :
    tvDist (prodLaw T P) (prodLaw T Q) ≤ (T : ℝ) * tvDist P Q := by
  induction T with
  | zero =>
    unfold tvDist prodLaw
    simp
  | succ n ih =>
    have heq :
        tvDist (prodLaw (n + 1) P) (prodLaw (n + 1) Q) =
          tvDist (fun p : α × (Fin n → α) => P p.1 * prodLaw n P p.2)
            (fun p => Q p.1 * prodLaw n Q p.2) := by
      unfold tvDist
      congr 1
      let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => α)
      refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
      change |P p.1 * prodLaw n P p.2 - Q p.1 * prodLaw n Q p.2| =
        |prodLaw (n + 1) P (Fin.cons p.1 p.2) - prodLaw (n + 1) Q (Fin.cons p.1 p.2)|
      simp [prodLaw, Fin.prod_univ_succ]
    rw [heq]
    calc
      tvDist (fun p : α × (Fin n → α) => P p.1 * prodLaw n P p.2)
          (fun p => Q p.1 * prodLaw n Q p.2)
          ≤ tvDist P Q + tvDist (prodLaw n P) (prodLaw n Q) :=
            tv_pair_subadd P Q (prodLaw n P) (prodLaw n Q)
              hQ_nonneg hQ_sum (prodLaw_nonneg n hP_nonneg) (prodLaw_sum_eq_one n hP_sum)
      _ ≤ tvDist P Q + (n : ℝ) * tvDist P Q := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * tvDist P Q := by push_cast; ring

private theorem abs_probEvent_sub_le_tvDist {α : Type*} [Fintype α]
    (P Q : α → ℝ) (hP_sum : ∑ a : α, P a = 1) (hQ_sum : ∑ a : α, Q a = 1)
    (E : α → Bool) :
    |probEvent P E - probEvent Q E| ≤ tvDist P Q := by
  let K : α → Bool → ℝ := fun a b => if E a = b then 1 else 0
  have hK_nonneg : ∀ a b, 0 ≤ K a b := by
    intro a b
    dsimp [K]
    split_ifs <;> norm_num
  have hK_sum : ∀ a, ∑ b : Bool, K a b = 1 := by
    intro a
    cases h : E a <;> simp [K, h]
  have hpush_true : ∀ R : α → ℝ, pushK K R true = probEvent R E := by
    intro R
    unfold pushK probEvent
    refine Finset.sum_congr rfl fun a _ => ?_
    cases h : E a <;> simp [K, h]
  have hpush_false : ∀ R : α → ℝ, ∑ a : α, R a = 1 →
      pushK K R false = 1 - probEvent R E := by
    intro R hR
    have htot : pushK K R true + pushK K R false = 1 := by
      calc
        pushK K R true + pushK K R false
            = ∑ b : Bool, pushK K R b := by simp [add_comm]
        _ = ∑ a : α, R a * ∑ b : Bool, K a b := by
            unfold pushK
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ a : α, R a := by simp_rw [hK_sum, mul_one]
        _ = 1 := hR
    rw [hpush_true] at htot
    linarith
  have htv_eq : tvDist (pushK K P) (pushK K Q) = |probEvent P E - probEvent Q E| := by
    unfold tvDist
    rw [Fintype.sum_bool, hpush_true P, hpush_true Q, hpush_false P hP_sum, hpush_false Q hQ_sum]
    have hsub : (1 - probEvent P E) - (1 - probEvent Q E) = -(probEvent P E - probEvent Q E) := by
      ring
    rw [hsub, abs_neg]
    ring
  rw [← htv_eq]
  exact tv_kernel_contraction K P Q hK_nonneg hK_sum

/-- For any Boolean event on `T` independent samples, the distinguishing advantage between
`P ^ ⊗T` and `Q ^ ⊗T` is at most `T * tvDist P Q`. -/
theorem tv_event_advantage_le {α : Type*} [Fintype α] (T : ℕ) (P Q : α → ℝ)
    (hP_nonneg : ∀ a, 0 ≤ P a) (hP_sum : ∑ a : α, P a = 1)
    (hQ_nonneg : ∀ a, 0 ≤ Q a) (hQ_sum : ∑ a : α, Q a = 1)
    (E : (Fin T → α) → Bool) :
    |probEvent (prodLaw T P) E - probEvent (prodLaw T Q) E| ≤ (T : ℝ) * tvDist P Q :=
  (abs_probEvent_sub_le_tvDist (prodLaw T P) (prodLaw T Q)
    (prodLaw_sum_eq_one T hP_sum) (prodLaw_sum_eq_one T hQ_sum) E).trans
    (tv_product_tensorization T P Q hP_nonneg hP_sum hQ_nonneg hQ_sum)

/-- For any randomized post-processor (Markov kernel `K`) followed by a Boolean event `E` on `T`
independent samples, the distinguishing advantage is at most `T * tvDist P Q`. -/
theorem tv_randomized_event_advantage_le {α β : Type*} [Fintype α] [Fintype β]
    (T : ℕ) (P Q : α → ℝ)
    (hP_nonneg : ∀ a, 0 ≤ P a) (hP_sum : ∑ a : α, P a = 1)
    (hQ_nonneg : ∀ a, 0 ≤ Q a) (hQ_sum : ∑ a : α, Q a = 1)
    (K : (Fin T → α) → β → ℝ)
    (hK_nonneg : ∀ x b, 0 ≤ K x b) (hK_sum : ∀ x, ∑ b : β, K x b = 1)
    (E : β → Bool) :
    |probEvent (pushK K (prodLaw T P)) E - probEvent (pushK K (prodLaw T Q)) E| ≤
      (T : ℝ) * tvDist P Q := by
  have hpush_sum : ∀ R : (Fin T → α) → ℝ, ∑ x, R x = 1 → ∑ b : β, pushK K R b = 1 := by
    intro R hR
    calc
      ∑ b : β, pushK K R b
          = ∑ x, R x * ∑ b : β, K x b := by
            unfold pushK
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x, R x := by simp [hK_sum]
      _ = 1 := hR
  exact (abs_probEvent_sub_le_tvDist (pushK K (prodLaw T P)) (pushK K (prodLaw T Q))
      (hpush_sum _ (prodLaw_sum_eq_one T hP_sum))
      (hpush_sum _ (prodLaw_sum_eq_one T hQ_sum)) E).trans
    ((tv_kernel_contraction K (prodLaw T P) (prodLaw T Q) hK_nonneg hK_sum).trans
      (tv_product_tensorization T P Q hP_nonneg hP_sum hQ_nonneg hQ_sum))

end

end ShorResearch.EntanglementAndStabilizerBarriers

#print axioms ShorResearch.EntanglementAndStabilizerBarriers.odd_period_xor_not_dvd
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.coset_card_eq
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.coset_count_not_pow_two
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.sharp_stabilizer_rank_two_decomposition
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.cornacchia_two_rep_split
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.cornacchia_primitive_root_split
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.cornacchia_nonrep_667
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.elliptic_twist_mixed_sum
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.composite_hasse_interval_width
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.composite_frobenius_root_iff
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.composite_frobenius_counterexample_44503
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.hyperplane_nonzero_card
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.tv_kernel_contraction
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.tv_product_tensorization
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.tv_event_advantage_le
#print axioms ShorResearch.EntanglementAndStabilizerBarriers.tv_randomized_event_advantage_le
