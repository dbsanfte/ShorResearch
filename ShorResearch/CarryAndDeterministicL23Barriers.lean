import ShorResearch.ArithmeticDescentAndSosBarriers
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Data.Nat.Totient

/-!
# Deterministic search budgets, residue carries, and lifted digits

The exponent bounds are conditional on the indicated search and smoothness budgets.
The uniform first-hit law counts independent uniform residues. The final example computes
the actual discrepancies of Berlekamp–Massey on a periodic binary carry sequence.
-/

namespace ShorResearch.CarryAndDeterministicL23Barriers

open ArithmeticDescentAndSosBarriers (carry_period_iff)
open Finset Polynomial

/-! ## Deterministic search budgets -/

/-- The relaxed height and mark budgets force the two-thirds bound and its unique equality case. -/
theorem deterministic_two_thirds_without_strict {a b c h : ℝ} (hm : 1 - a ≤ h)
    (hw : a + c ≤ h) (hb : a ≤ b) (hc : b ≤ c) :
    2 / 3 ≤ h ∧ (h = 2 / 3 ↔ a = 1 / 3 ∧ b = 1 / 3 ∧ c = 1 / 3 ∧ h = 2 / 3) := by
  refine ⟨by linarith, ⟨fun he => ⟨?_, ?_, ?_, he⟩, fun he => he.2.2.2⟩⟩ <;> linarith

/-- At the two-thirds exponent the logarithmic budgets force a unique one-third optimum. -/
theorem deterministic_log_power_one_third {s j k τ : ℝ} (hj : 1 + s ≤ j)
    (hd : 1 - s ≤ j + k) (hk : j ≤ k) (hh : -s ≤ τ) (hw : s + k ≤ τ) :
    1 / 3 ≤ τ ∧ (τ = 1 / 3 ↔ s = -1 / 3 ∧ j = 2 / 3 ∧ k = 2 / 3 ∧ τ = 1 / 3) := by
  refine ⟨by linarith, ⟨fun he => ⟨?_, ?_, ?_, he⟩, fun he => he.2.2.2⟩⟩ <;> linarith

/-- The quadratic-sieve sampling coefficient attains one exactly at scale one half. -/
theorem quadratic_sieve_sampling_floor {b : ℝ} (hb : 0 < b) :
    1 ≤ b + 1 / (4 * b) ∧ (b + 1 / (4 * b) = 1 ↔ b = 1 / 2) := by
  have hid : (b + 1 / (4 * b) - 1) * (4 * b) = (2 * b - 1) ^ 2 := by
    field_simp
    ring
  have hpos : 0 < 4 * b := by positivity
  refine ⟨?_, ⟨fun he => ?_, fun he => by rw [he]; norm_num⟩⟩
  · have := (mul_nonneg_iff_of_pos_right hpos).mp (hid.symm ▸ sq_nonneg _)
    linarith
  · rw [he] at hid
    linarith [sq_eq_zero_iff.mp (show (2 * b - 1) ^ 2 = 0 by linarith)]

/-- Feasibility of the optimized schedule forces the cube of its scale above 32/3. -/
theorem gldanoob_optimized_constant_bound {v x : ℝ} (hv : 0 < v) (hx : 0 < x)
    (hvx : 1 < v * x) (hs : 4 * x * √((v + 1 / x) / 3) < v) : 32 / 3 < v ^ 3 := by
  let y := √((v + 1 / x) / 3)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = (v + 1 / x) / 3 := Real.sq_sqrt (by positivity)
  have he : 3 * x * y ^ 2 = v * x + 1 := by
    rw [hy2]
    field_simp
  have hs2 := mul_self_lt_mul_self (show 0 ≤ 4 * x * y by positivity) hs
  have h : 16 * x * (v * x + 1) < 3 * v ^ 2 := by
    nlinarith only [hs2, congrArg (x * ·) he]
  have h' : 1 * 2 < (v * x) * (v * x + 1) :=
    mul_lt_mul_of_pos_right hvx (by norm_num : (0 : ℝ) < 2) |>.trans
      (mul_lt_mul_of_pos_left (by linarith) (by positivity))
  nlinarith only [h', mul_lt_mul_of_pos_left h hv]

/-! ## Quadratic samples and polynomial perturbations -/

/-- All 128 positive-offset samples miss the smooth numbers, although the interval contains
both 686 and 729. Mathlib's smoothness cutoff is strict, so 30 includes the prime 29. -/
theorem qs_zero_smooth_hits_61823 :
    61823 = 211 * 293 ∧
    (∀ t : Fin 128, let v := (249 + (t.val + 1)) ^ 2 - 61823
                    677 ≤ v ∧ v ≤ 80306 ∧ v ∉ Nat.smoothNumbers 30) ∧
    686 = 2 * 7 ^ 3 ∧
    (∀ n ∈ [686, 729], 677 ≤ n ∧ n ≤ 80306 ∧ n ∈ Nat.smoothNumbers 30) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · have ht : (List.range 128).all (fun i =>
        let v := (249 + (i + 1)) ^ 2 - 61823
        decide (677 ≤ v ∧ v ≤ 80306 ∧ v ∉ Nat.smoothNumbers 30)) = true := by decide +kernel
    exact fun t => of_decide_eq_true (List.all_eq_true.mp ht t.val (List.mem_range.mpr t.isLt))
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro n (rfl | rfl) <;> decide +kernel

/-- Evaluation of a perturbation by a multiple of `X - C m` changes the value by a multiple
of the same mark difference. -/
theorem perturbation_progression_modulus_dvd {R : Type*} [CommRing R] (f₀ g : R[X]) (a m : R) :
    a - m ∣ (f₀ + (X - C m) * g).eval a - f₀.eval a := by
  simp

/-! ## Periods of reduced carries -/

/-- The carry from multiplying the least residue of `a^k` by `a`, with the modulus first
as in `liftedDigit`. -/
abbrev residueCarry (N a k : ℕ) : ℕ := ArithmeticDescentAndSosBarriers.residueCarry a N k

/-- Reduction preserves all carry periods whenever the modulus contains the carry alphabet.
In particular this holds for every prime divisor of the input at least as large as the base. -/
theorem carry_mod_prime_period_iff {N a p : ℕ} (hN : 0 < N) (ha : 2 ≤ a) (hap : a ≤ p)
    (hc : a.Coprime N) (d : ℕ) :
    (∀ k, (residueCarry N a (k + d) : ZMod p) = (residueCarry N a k : ZMod p)) ↔
      orderOf (a : ZMod N) ∣ d := by
  rw [← carry_period_iff ha hc]
  have lt (k : ℕ) : residueCarry N a k < p :=
    ((Nat.div_lt_iff_lt_mul hN).2 (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hN)
      (by omega : 0 < a))).trans_le hap
  constructor
  · intro he k
    simpa only [Nat.mod_eq_of_lt (lt _)] using (ZMod.natCast_eq_natCast_iff' ..).mp (he k)
  · exact fun he k => congrArg Nat.cast (he k)

/-- The base-four carries at 21 repeat the block 0, 0, 3 with least period three.
Their reductions modulo three vanish at every index. -/
theorem carry_mod_prime_counterexample_21 :
    (∀ d, (∀ k, residueCarry 21 4 (k + d) = residueCarry 21 4 k) ↔ 3 ∣ d) ∧
    (∀ k, residueCarry 21 4 k = if k % 3 = 2 then 3 else 0) ∧
    (∀ k, (residueCarry 21 4 k : ZMod 3) = 0) := by
  have ho : orderOf (4 : ZMod 21) = 3 := by
    apply (orderOf_eq_iff (by decide)).mpr
    refine ⟨by decide, ?_⟩
    intro i hi hp
    interval_cases i <;> decide
  have block (k : ℕ) : residueCarry 21 4 k = if k % 3 = 2 then 3 else 0 := by
    have hr := pow_mod_orderOf (4 : ZMod 21) k
    rw [ho] at hr
    have hm := (ZMod.natCast_eq_natCast_iff' (4 ^ (k % 3)) (4 ^ k) 21).mp (by simpa using hr)
    unfold residueCarry ArithmeticDescentAndSosBarriers.residueCarry
    rw [← hm]
    have hk := Nat.mod_lt k (by decide : 0 < 3)
    interval_cases k % 3 <;> decide
  refine ⟨fun d => (carry_period_iff (by decide : 2 ≤ 4) (by decide : Nat.Coprime 4 21) d).trans
    (by change orderOf (4 : ZMod 21) ∣ d ↔ _; rw [ho]), block, fun k => ?_⟩
  rw [block]
  split <;> decide

/-! ## Counting revealing residues and avoiding tuples -/

/-- The residues whose gcd with the modulus is a proper nontrivial divisor. -/
def revealingResidues (N : ℕ) : Finset (Fin N) :=
  univ.filter fun x => 1 < x.val.gcd N ∧ x.val.gcd N < N

private theorem card_nonrevealing {N : ℕ} (hN : 1 < N) :
    (revealingResidues N)ᶜ.card = N.totient + 1 := by
  let z : Fin N := ⟨0, by omega⟩
  let units := (univ : Finset (Fin N)).filter fun x => N.Coprime x.val
  have hz : z ∉ units := by simp [z, units, Nat.Coprime, Nat.ne_of_gt hN]
  have hc : (revealingResidues N)ᶜ = insert z units := by
    ext x
    by_cases hx : x.val = 0
    · have he : x = z := Fin.ext hx
      simp [he, revealingResidues, z]
    · have he : x ≠ z := fun h => hx (congrArg Fin.val h)
      have hlt := (Nat.gcd_le_left N (by omega : 0 < x.val)).trans_lt x.isLt
      have hpos := Nat.gcd_pos_of_pos_right x.val (by omega : 0 < N)
      simp only [revealingResidues, units, mem_compl, mem_filter, mem_univ, true_and,
        mem_insert, he, false_or, Nat.Coprime, Nat.gcd_comm N x.val]
      omega
  rw [hc, card_insert_of_notMem hz, Nat.totient_eq_card_coprime, ← Nat.Iio_eq_range,
    ← Fin.map_valEmbedding_univ, filter_map, card_map]
  rfl

private theorem semiprime_counts {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (revealingResidues (p * q))ᶜ.card = (p - 1) * (q - 1) + 1 ∧
      (revealingResidues (p * q)).card = p + q - 2 := by
  have hp' := hp.two_le
  have hq' := hq.two_le
  have hc := card_nonrevealing (N := p * q) (by nlinarith)
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp,
    Nat.totient_prime hq] at hc
  refine ⟨hc, ?_⟩
  have ht := card_add_card_compl (revealingResidues (p * q))
  rw [Fintype.card_fin, hc] at ht
  have he : p * q = (p - 1) * (q - 1) + (p - 1) + (q - 1) + 1 := calc
    _ = ((p - 1) + 1) * ((q - 1) + 1) := by congr 1 <;> omega
    _ = _ := by ring
  omega

/-- Exactly the nonzero nonunits reveal a factor of a product of distinct primes. -/
theorem semiprime_revealing_residues_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (revealingResidues (p * q)).card = (p - 1) + (q - 1) ∧
    (revealingResidues (p * q)).card = p + q - 2 := by
  have h := (semiprime_counts hp hq hne).2
  exact ⟨by have := hp.two_le; have := hq.two_le; omega, h⟩

/-- The exact count of avoiding tuples, and its ratio to the size of the uniform sample space. -/
theorem uniform_nonhit_probability_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (t : ℕ) :
    let avoiding := (univ : Finset (Fin t → Fin (p * q))).filter
      fun f => ∀ i, f i ∉ revealingResidues (p * q)
    avoiding.card = (p * q - (p + q - 2)) ^ t ∧
    avoiding.card = ((p - 1) * (q - 1) + 1) ^ t ∧
    (avoiding.card : ℚ) / (p * q : ℚ) ^ t =
      (1 - ((p + q - 2 : ℕ) : ℚ) / (p * q : ℚ)) ^ t := by
  intro avoiding
  obtain ⟨hc, hr⟩ := semiprime_counts hp hq hne
  have he : avoiding = Fintype.piFinset (fun _ : Fin t => (revealingResidues (p * q))ᶜ) := by
    ext f
    simp [avoiding, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset_const]
  have hc' := card_compl (revealingResidues (p * q))
  rw [Fintype.card_fin, hr] at hc'
  refine ⟨congrArg (· ^ t) hc', congrArg (· ^ t) hc, ?_⟩
  have hle := card_le_univ (revealingResidues (p * q))
  rw [hr, Fintype.card_fin] at hle
  rw [Nat.cast_pow, ← div_pow, hc', Nat.cast_sub hle, Nat.cast_mul, sub_div,
    div_self (by have := hp.pos; have := hq.pos; positivity : (p * q : ℚ) ≠ 0)]

/-! ## The second base-N digit -/

/-- The digit of weight `N` in the least residue of `a^k` modulo `N²`. -/
def liftedDigit (N a k : ℕ) : ℕ := (a ^ k % N ^ 2) / N

private theorem digit_modEq_div (N a k : ℕ) : liftedDigit N a k ≡ a ^ k / N [MOD N] := by
  simpa only [liftedDigit, sq, Nat.mod_mul_right_div_self] using Nat.mod_modEq (a ^ k / N) N

/-- Multiplication by the base adds the carry from the low digit to the next digit. -/
theorem lifted_digit_recurrence (N a k : ℕ) :
    liftedDigit N a (k + 1) ≡ a * liftedDigit N a k + residueCarry N a k [MOD N] := by
  by_cases hN : N = 0
  · simp [hN, liftedDigit, residueCarry, ArithmeticDescentAndSosBarriers.residueCarry, Nat.ModEq]
  have he : a * a ^ k = a * (a ^ k % N) + N * (a * (a ^ k / N)) := by
    nlinarith only [congrArg (a * ·) (Nat.mod_add_div (a ^ k) N)]
  refine (digit_modEq_div ..).trans ?_
  rw [pow_succ', he, Nat.add_mul_div_left _ _ (by omega), add_comm]
  exact ((digit_modEq_div N a k).symm.mul_left a).add_right _

/-- Each stride adds the same increment to the lifted digit at a fixed phase. -/
theorem lifted_digit_stride_progression {N a r u : ℕ} (hN : 0 < N)
    (hr : a ^ r ≡ 1 + N * u [MOD N ^ 2]) (k j : ℕ) :
    liftedDigit N a (k + j * r) ≡ liftedDigit N a k + j * u * (a ^ k % N) [MOD N] := by
  have expansion : a ^ (k + j * r) ≡ a ^ k + N * (j * u * a ^ k) [MOD N ^ 2] := by
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      rw [Nat.succ_mul, ← add_assoc, pow_add]
      refine (ih.mul hr).trans ?_
      rw [show (a ^ k + N * (j * u * a ^ k)) * (1 + N * u) =
        (a ^ k + N * ((j + 1) * u * a ^ k)) + (j * u ^ 2 * a ^ k) * N ^ 2 by ring]
      simp [Nat.ModEq]
  have hd := congrArg (· / N) (show _ % N ^ 2 = _ % N ^ 2 from expansion)
  simp only [sq, Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ hN] at hd
  exact (digit_modEq_div ..).trans ((show _ ≡ _ [MOD N] from hd).trans
    ((digit_modEq_div N a k).symm.add ((Nat.mod_modEq (a ^ k) N).symm.mul_left _)))

/-- If the stride multiplier and base are units modulo a prime divisor, one full stride cycle
visits every residue of the prime field exactly once. -/
theorem lifted_digit_stride_bijective {N a r u p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hd : p ∣ N) (hu : ¬p ∣ u) (ha : ¬p ∣ a) (hr : a ^ r ≡ 1 + N * u [MOD N ^ 2]) (k : ℕ) :
    Function.Bijective (fun j : ZMod p => (liftedDigit N a (k + j.val * r) : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hu' := (ZMod.natCast_eq_zero_iff u p).not.mpr hu
  have ha' := (ZMod.natCast_eq_zero_iff a p).not.mpr ha
  have hres := (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq (a ^ k) N).of_dvd hd)
  have he (j : ZMod p) : (liftedDigit N a (k + j.val * r) : ZMod p) =
      (liftedDigit N a k : ZMod p) + j * ((u : ZMod p) * (a : ZMod p) ^ k) := by
    have h := (ZMod.natCast_eq_natCast_iff ..).mpr
      ((lifted_digit_stride_progression hN hr k j.val).of_dvd hd)
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, hres, Nat.cast_pow, mul_assoc] using h
  simp_rw [he]
  exact (Equiv.addLeft _).bijective.comp
    (Equiv.mulRight₀ _ (mul_ne_zero hu' (pow_ne_zero _ ha'))).bijective

/-! ## A carry stream on which Berlekamp–Massey never exposes a factor -/

/-- The two connection polynomials in ascending coefficient order, the current linear
complexity, the shift since the last complexity change, and the discrepancy saved there. -/
structure bmState where
  /-- Current connection polynomial. -/
  connection : List ℕ
  /-- Connection polynomial saved at the last complexity change. -/
  backup : List ℕ
  /-- Current linear complexity. -/
  complexity : ℕ
  /-- Shift applied to the saved polynomial in the next update. -/
  shift : ℕ
  /-- Discrepancy at the last complexity change, initially one. -/
  pivot : ℕ

private def lagSum (sample : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: _, 0 => c * sample 0
  | c :: cs, k + 1 => c * sample (k + 1) + lagSum sample cs k

/-- Discrepancy at sample index `k` before updating the connection polynomial. -/
def bmDiscrepancy (N : ℕ) (sample : ℕ → ℕ) (k : ℕ) (st : bmState) : ℕ :=
  lagSum sample st.connection k % N

/-- The Berlekamp–Massey update modulo `N`. At a unit pivot its Bézout coefficient is
the modular inverse used in the connection update. -/
def bmStep (N : ℕ) (sample : ℕ → ℕ) (k : ℕ) (st : bmState) : bmState :=
  let d := bmDiscrepancy N sample k st
  if d = 0 then { st with shift := st.shift + 1 }
  else
    let scale := ((d * st.pivot.gcdA N) % (N : ℤ)).toNat
    let shifted := List.replicate st.shift 0 ++ st.backup
    let c := st.connection.zipWithAll (fun x y =>
      (x.getD 0 + N - scale * y.getD 0 % N) % N) shifted
    if 2 * st.complexity ≤ k then ⟨c, st.connection, k + 1 - st.complexity, 1, d⟩
    else { st with connection := c, shift := st.shift + 1 }

/-- Berlekamp–Massey state after processing exactly the first `n` samples, starting at index zero. -/
def bmRun (N : ℕ) (sample : ℕ → ℕ) : ℕ → bmState
  | 0 => ⟨[1], [1], 0, 1, 1⟩
  | n + 1 => bmStep N sample n (bmRun N sample n)

private theorem lag_sum_zero_prefix (sample : ℕ → ℕ) (cs : List ℕ) (k n : ℕ) :
    lagSum sample (List.replicate n 0 ++ cs) (k + n) = lagSum sample cs k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Nat.add_succ, lagSum, zero_mul, zero_add, ih]

private theorem lag_sum_single (sample : ℕ → ℕ) (c k : ℕ) :
    lagSum sample [c] k = c * sample k := by cases k <;> simp [lagSum]

private abbrev binaryCarry := residueCarry 14351 2

private def periodConnection : List ℕ := 1 :: (List.replicate 27 0 ++ [14350])

private theorem bm_prefix_connection : (bmRun 14351 binaryCarry 56).connection = periodConnection := by
  decide +kernel

private theorem bm_prefix_units :
    (List.range 56).all (fun k =>
      let d := bmDiscrepancy 14351 binaryCarry k (bmRun 14351 binaryCarry k)
      decide (d = 0 ∨ d.Coprime 14351)) = true := by
  decide +kernel

/-- The binary carries at `113 * 127` have least period 28. The first 56 BM updates produce
`1 - X^28` with unit nonzero discrepancies. Every later discrepancy is zero, so the first
factor-revealing sample never occurs. -/
theorem carry_period_twenty_eight_14351 :
    14351 = 113 * 127 ∧ Nat.Prime 113 ∧ Nat.Prime 127 ∧
    2 ^ 28 ≡ 1 [MOD 14351] ∧ 2 ^ 7 ≡ 1 [MOD 127] ∧
    (∀ d, (∀ k, residueCarry 14351 2 (k + d) = residueCarry 14351 2 k) ↔ 28 ∣ d) ∧
    (bmRun 14351 (residueCarry 14351 2) 56).connection = 1 :: (List.replicate 27 0 ++ [14350]) ∧
    (∀ k, let st := bmRun 14351 (residueCarry 14351 2) k
          let d := bmDiscrepancy 14351 (residueCarry 14351 2) k st
          d = 0 ∨ d.Coprime 14351) ∧
    (∀ k ≥ 56, bmDiscrepancy 14351 (residueCarry 14351 2) k
      (bmRun 14351 (residueCarry 14351 2) k) = 0) := by
  have ho : orderOf (2 : ZMod 14351) = 28 := by
    apply (orderOf_eq_iff (by decide)).mpr
    refine ⟨by decide +kernel, ?_⟩
    have check : ∀ i : Fin 28, 0 < i.val → (2 : ZMod 14351) ^ i.val ≠ 1 := by decide +kernel
    exact fun m hm => check ⟨m, hm⟩
  have periods (d : ℕ) : (∀ k, binaryCarry (k + d) = binaryCarry k) ↔ 28 ∣ d := by
    rw [carry_period_iff (by decide : 2 ≤ 2) (by decide : Nat.Coprime 2 14351)]
    change orderOf (2 : ZMod 14351) ∣ d ↔ _
    rw [ho]
  have per := (periods 28).mpr dvd_rfl
  have vanish (j : ℕ) (st : bmState) (hc : st.connection = periodConnection) :
      bmDiscrepancy 14351 binaryCarry (56 + j) st = 0 := by
    rw [bmDiscrepancy, hc, periodConnection, show 56 + j = (j + 28) + 27 + 1 by omega,
      lagSum, lag_sum_zero_prefix, lag_sum_single,
      show (j + 28) + 27 + 1 = (j + 28) + 28 by omega, per (j + 28)]
    rw [← Nat.add_mul, show 1 + 14350 = 14351 by decide, Nat.mul_mod_right]
  have stable (j : ℕ) : (bmRun 14351 binaryCarry (56 + j)).connection = periodConnection := by
    induction j with
    | zero => exact bm_prefix_connection
    | succ j ih =>
      change (bmStep 14351 binaryCarry (56 + j) (bmRun 14351 binaryCarry (56 + j))).connection = _
      unfold bmStep
      rw [ite_eq_left (vanish j _ ih)]
      exact ih
  have tailZero (k : ℕ) (hk : 56 ≤ k) :
      bmDiscrepancy 14351 binaryCarry k (bmRun 14351 binaryCarry k) = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact vanish j _ (stable j)
  refine ⟨by decide, by decide, by decide, by decide +kernel, by decide, periods,
    bm_prefix_connection, fun k => ?_, tailZero⟩
  by_cases hk : k < 56
  · exact of_decide_eq_true (List.all_eq_true.mp bm_prefix_units k (List.mem_range.mpr hk))
  · exact Or.inl (tailZero k (by omega))

#print axioms deterministic_two_thirds_without_strict
#print axioms deterministic_log_power_one_third
#print axioms quadratic_sieve_sampling_floor
#print axioms gldanoob_optimized_constant_bound
#print axioms qs_zero_smooth_hits_61823
#print axioms perturbation_progression_modulus_dvd
#print axioms carry_mod_prime_period_iff
#print axioms carry_mod_prime_counterexample_21
#print axioms semiprime_revealing_residues_card
#print axioms uniform_nonhit_probability_pow
#print axioms lifted_digit_recurrence
#print axioms lifted_digit_stride_progression
#print axioms lifted_digit_stride_bijective
#print axioms carry_period_twenty_eight_14351

end ShorResearch.CarryAndDeterministicL23Barriers
