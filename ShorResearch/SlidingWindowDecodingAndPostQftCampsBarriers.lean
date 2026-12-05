import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Sliding-window Shor decoding and post-QFT CAMPS bounds

H69 relates a clean window at any offset to the signed phase error and counts
overlapping clean windows under independent erasure. For two disjoint blocks it
gives a determinant obstruction for Coppersmith shifts and a pair of exceptional orders.

H70 identifies the leading submask polynomial in characteristic two and compares
the Toeplitz valuation bound with the truncation order. Its analytic results
bound projected block losses, real traces and local energy. The final identity
factors the post-QFT Pauli sum over individual bits.
-/

namespace ShorResearch.SlidingWindowDecodingAndPostQftCampsBarriers

open Finset

/-! ## Offset-uniform window decoding -/

/-- Reducing the phase equation modulo `2 ^ L` recovers the signed error. -/
theorem lsb_suffix_congruence {r z k e : ℤ} {L m : ℕ} (hL : L ≤ m)
    (h : r * z = k * 2 ^ m + e) :
    r * (z % 2 ^ L) ≡ e [ZMOD 2 ^ L] := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hL
  apply Int.modEq_iff_dvd.mpr
  refine ⟨r * (z / 2 ^ L) - k * 2 ^ s, ?_⟩
  rw [hs, pow_add] at h
  linear_combination -r * (Int.emod_add_mul_ediv z (2 ^ L)) - h

/-- For a clean interior block, the low erased bits contribute exactly `-r * V`
to the scaled residual. -/
theorem interior_clean_window_identity {r U M V k e : ℤ} {m a L : ℕ} (ha : a + L ≤ m)
    (h : r * (U * 2 ^ (a + L) + M * 2 ^ a + V) = k * 2 ^ m + e) :
    2 ^ a * (r * M - 2 ^ L * (2 ^ (m - (a + L)) * k - r * U)) = e - r * V := by
  have he : (2 : ℤ) ^ m = 2 ^ a * 2 ^ L * 2 ^ (m - (a + L)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [he, pow_add] at h
  linear_combination h

/-- A dyadic shift permutes the phase indices modulo every odd order. -/
theorem odd_order_dyadic_shift_bijective {r : ℕ} (hr : Odd r) (s : ℕ) :
    Function.Bijective (fun k : ZMod r => (2 : ZMod r) ^ s * k) := by
  let u := ZMod.unitOfCoprime 2 hr.coprime_two_right.symm
  have hu : (u : ZMod r) = 2 := ZMod.coe_unitOfCoprime ..
  simpa [Units.val_pow_eq_pow_val, hu] using (Units.mulLeft_bijective (u ^ s))

/-- The two-block linearization has fewer congruence bits than bits in its
order, lifted variables and errors combined. -/
theorem two_block_linearization_underdetermined {n l b E K : ℕ} (hl : l < n) (_hb : b < n)
    (_hE : E = 2 * n - l - b) : 2 * K * n < n + K * (2 * n + E) := by
  nlinarith [Nat.zero_le (K * E)]

/-- A bounded phase error and a low word below `2 ^ a` give the same
residual bound at every offset `a`. -/
theorem interior_window_residual_bound {a : ℕ} {r v e C d : ℤ} (hr : 0 ≤ r)
    (hv : 0 ≤ v) (hlt : v < 2 ^ a) (hC : 0 ≤ C) (he : |e| ≤ C * r)
    (hd : 2 ^ a * d = e - r * v) : |d| ≤ (C + 1) * r := by
  have hp : (1 : ℤ) ≤ 2 ^ a := by
    have hpos : (0 : ℤ) < 2 ^ a := by positivity
    omega
  have ha := abs_le.mp he
  have h₁ := mul_le_mul_of_nonneg_left hlt.le hr
  have h₂ := mul_nonneg hr hv
  have h₃ := mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg hC hr)
  apply abs_le.mpr
  constructor <;> by_contra! hc
  · have := mul_lt_mul_of_pos_left hc (by positivity : (0 : ℤ) < 2 ^ a)
    nlinarith
  · have := mul_lt_mul_of_pos_left hc (by positivity : (0 : ℤ) < 2 ^ a)
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 ^ a by positivity) hr]

/-- When the gap width is at least `n`, the weighted shift cost covers `2 * n * s`
whenever both degree bounds dominate `s`. -/
theorem coppersmith_shift_cost_wall {n E h s b : ℕ} (hs : s ≤ h) (hb : s ≤ b) (hE : n ≤ E) :
    2 * n * s ≤ n * h + E * b := by
  nlinarith [Nat.mul_le_mul_left n hs, Nat.mul_le_mul_left n hb,
    Nat.mul_le_mul_right b hE]

/-! ## Probability of a clean run -/

/-- Every bit of the mask `w` in the half-open interval `[a, a + L)` is clean. -/
def CleanWindow {N : ℕ} (w : Fin N → Bool) (a L : ℕ) : Prop :=
  ∀ i : Fin N, a ≤ i.val → i.val < a + L → w i = true

/-- Sum of the weights of the masks satisfying `P`. For `0 ≤ q ≤ 1`, each bit
is independently clean with probability `q`. -/
noncomputable def bernoulliEventMass (N : ℕ) (q : ℝ) (P : (Fin N → Bool) → Prop) : ℝ := by
  classical
  exact ∑ w, if P w then ∏ i, (if w i then q else 1 - q) else 0

/-- A fixed length-`L` window contained in the mask has Bernoulli mass `q ^ L`. -/
theorem bernoulliEventMass_cleanWindow {N a L : ℕ} (h : a + L ≤ N) (q : ℝ) :
    bernoulliEventMass N q (fun w => CleanWindow w a L) = q ^ L := by
  classical
  let S := (univ : Finset (Fin N)).filter (fun i => a ≤ i.val ∧ i.val < a + L)
  have card : S.card = L := by
    let f (j : Fin L) : Fin N := ⟨a + j.val, by have := j.isLt; omega⟩
    have he : S = univ.image f := by
      ext i
      simp only [S, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨i.val - a, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨j, rfl⟩
        dsimp [f]
        have := j.isLt
        omega
    rw [he, card_image_of_injective _ (fun i j hij => Fin.ext (by
      have := congrArg Fin.val hij
      dsimp [f] at this
      omega))]
    simp
  let g (i : Fin N) (b : Bool) : ℝ :=
    if i ∈ S ∧ b = false then 0 else if b then q else 1 - q
  have factor (w : Fin N → Bool) :
      (if CleanWindow w a L then ∏ i, (if w i then q else 1 - q) else 0) =
        ∏ i, g i (w i) := by
    split_ifs with hw
    · apply prod_congr rfl
      intro i _
      have hh : ¬(i ∈ S ∧ w i = false) := by
        rintro ⟨hi, hf⟩
        have hh := (mem_filter.mp hi).2
        simp [hw i hh.1 hh.2] at hf
      simp [g, hh]
    · unfold CleanWindow at hw
      push Not at hw
      obtain ⟨i, hi, hj, hf⟩ := hw
      symm
      apply prod_eq_zero (mem_univ i)
      have hm : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi, hj⟩
      cases hv : w i <;> simp_all [g]
  unfold bernoulliEventMass
  simp_rw [factor]
  rw [← Fintype.prod_sum]
  have row (i : Fin N) : (∑ b : Bool, g i b) = if i ∈ S then q else 1 := by
    by_cases hi : i ∈ S <;> simp [g, hi]
  simp_rw [row]
  simp [prod_ite_mem, card]

/-- A clean window of length `L` starts at some offset from `0` through `d`, inclusive. -/
def HasCleanWindow {N : ℕ} (d L : ℕ) (w : Fin N → Bool) : Prop :=
  ∃ a ≤ d, CleanWindow w a L

/-- If the last permitted offset is at most the window length, each new
offset adds exactly `(1 - q) * q ^ L` to the mass. -/
theorem bernoulliEventMass_hasCleanWindow {N L d : ℕ} (hd : d ≤ L) (hn : d + L ≤ N) (q : ℝ) :
    bernoulliEventMass N q (HasCleanWindow d L) = (1 + (d : ℝ) * (1 - q)) * q ^ L := by
  classical
  induction d with
  | zero =>
    have eq0 : @HasCleanWindow N 0 L = fun w => CleanWindow w 0 L := by
      funext w
      apply propext
      simp [HasCleanWindow]
    rw [eq0, bernoulliEventMass_cleanWindow (by omega)]
    simp
  | succ d ih =>
    -- An earlier hit overlaps the new window precisely when bit d is also clean.
    have inter (w : Fin N → Bool) :
        (HasCleanWindow d L w ∧ CleanWindow w (d + 1) L) ↔ CleanWindow w d (L + 1) := by
      constructor
      · rintro ⟨⟨a, ha, hw⟩, hc⟩ i hi hj
        by_cases he : i.val = d
        · exact hw i (by omega) (by omega)
        · exact hc i (by omega) (by omega)
      · intro hw
        exact ⟨⟨d, le_rfl, fun i hi hj => hw i hi (by omega)⟩,
          fun i hi hj => hw i (by omega) (by omega)⟩
    have union' (w : Fin N → Bool) :
        HasCleanWindow (d + 1) L w ↔ HasCleanWindow d L w ∨ CleanWindow w (d + 1) L := by
      constructor
      · rintro ⟨a, ha, hc⟩
        by_cases h : a ≤ d
        · exact Or.inl ⟨a, h, hc⟩
        · obtain rfl : a = d + 1 := by omega
          exact Or.inr hc
      · rintro (⟨a, ha, hc⟩ | hc)
        · exact ⟨a, by omega, hc⟩
        · exact ⟨d + 1, le_rfl, hc⟩
    have add :
        bernoulliEventMass N q (HasCleanWindow (d + 1) L) =
          bernoulliEventMass N q (HasCleanWindow d L)
            + bernoulliEventMass N q (fun w => CleanWindow w (d + 1) L)
            - bernoulliEventMass N q (fun w => CleanWindow w d (L + 1)) := by
      unfold bernoulliEventMass
      rw [← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro w _
      by_cases a : HasCleanWindow d L w <;> by_cases b : CleanWindow w (d + 1) L <;>
        simp [union' w, ← inter w, a, b]
    rw [add, ih (by omega) (by omega), bernoulliEventMass_cleanWindow (by omega),
      bernoulliEventMass_cleanWindow (by omega), pow_succ]
    push_cast
    ring

/-- In a word of length `2 * n`, the probability of a clean run of length at
least `L` has this exact form for `n ≤ L ≤ 2 * n`. -/
theorem sliding_window_clean_run_prob {n L : ℕ} (lo : n ≤ L) (hi : L ≤ 2 * n) (q : ℝ) :
    bernoulliEventMass (2 * n) q (HasCleanWindow (2 * n - L) L) =
      (1 + ((2 * n - L : ℕ) : ℝ) * (1 - q)) * q ^ L :=
  bernoulliEventMass_hasCleanWindow (by omega) (by omega) q

/-! ## Two-block shift columns -/

/-- Sum of the entries in a bounded exponent vector. -/
def boundedExpDegree {K d : ℕ} (b : Fin K → Fin (d + 1)) : ℕ := ∑ i, (b i).val

/-- Sum `f` over pairs of exponent vectors with total degree at most `d` and
second degree at most `h`, counting each column once. -/
noncomputable def shiftColumnSum (K d h : ℕ) (f : ℕ → ℕ → ℕ) : ℕ := by
  classical
  exact ∑ i : Fin K → Fin (d + 1), ∑ j : Fin K → Fin (d + 1),
    if boundedExpDegree i + boundedExpDegree j ≤ d ∧ boundedExpDegree j ≤ h then
      f (boundedExpDegree i) (boundedExpDegree j) else 0

/-- The sum of second degrees is bounded by both the column count times `h`
and the sum of first degrees. The second bound pairs swapped exponent vectors. -/
theorem shiftColumnSum_bounds (K d h : ℕ) :
    shiftColumnSum K d h (fun _ s => s) ≤ h * shiftColumnSum K d h (fun _ _ => 1) ∧
    shiftColumnSum K d h (fun _ s => s) ≤ shiftColumnSum K d h (fun b _ => b) := by
  classical
  constructor
  · unfold shiftColumnSum
    simp_rw [mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split_ifs with hp <;> simp_all
  · -- Compare each pair of exponent vectors together with its swap.
    let w (b s v : ℕ) := if b + s ≤ d ∧ s ≤ h then v else 0
    let S (f : ℕ → ℕ → ℕ) := ∑ i : Fin K → Fin (d + 1),
      ∑ j : Fin K → Fin (d + 1), f (boundedExpDegree i) (boundedExpDegree j)
    have sw (f : ℕ → ℕ → ℕ) : S (fun b s => f s b) = S f := sum_comm
    have plus (f g : ℕ → ℕ → ℕ) : S (fun b s => f b s + g b s) = S f + S g := by
      simp [S, sum_add_distrib]
    let f := fun b s => w b s s
    let g := fun b s => w b s b
    change S f ≤ S g
    have cmp : S (fun b s => f b s + f s b) ≤ S (fun b s => g b s + g s b) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      dsimp [f, g, w]
      split_ifs <;> omega
    rw [plus f (fun b s => f s b), plus g (fun b s => g s b), sw f, sw g] at cmp
    omega

/-- The strict determinant test is equivalent to bounding the erased-bit cost
by the gain from the second degrees after subtracting the order cost. -/
theorem two_block_determinant_test_iff (n E K d h : ℕ) :
    (n * (h * shiftColumnSum K d h (fun _ _ => 1)) + E * shiftColumnSum K d h (fun b _ => b)
      < 2 * n * shiftColumnSum K d h (fun _ s => s)) ↔
    (E * shiftColumnSum K d h (fun b _ => b) <
      n * (2 * shiftColumnSum K d h (fun _ s => s) - h * shiftColumnSum K d h (fun _ _ => 1))) := by
  rw [Nat.mul_sub]
  have eq (s : ℕ) : n * (2 * s) = 2 * n * s := by ring
  rw [eq]
  omega

/-- At gap width `E ≥ n`, the support-complete two-block shift family fails
the strict determinant test for every choice of degrees. -/
theorem two_block_determinant_wall_ge_n (n E K d h : ℕ) (he : n ≤ E) :
    2 * n * shiftColumnSum K d h (fun _ s => s) ≤
      n * (h * shiftColumnSum K d h (fun _ _ => 1)) + E * shiftColumnSum K d h (fun b _ => b) :=
  coppersmith_shift_cost_wall (shiftColumnSum_bounds K d h).1 (shiftColumnSum_bounds K d h).2 he

/-- Both exceptional orders divide `x ^ 6 - 1`. The factor
`(x - 1) * (x ^ 4 + x ^ 2 + 1)` supplies the factor of 27 in the first order,
and `x + 1` supplies the factor of 17 in the second. This applies in particular to `x = 2 ^ t`. -/
theorem exceptional_two_block_order_divisibility {x : ℤ} (h27 : 27 ∣ x - 1)
    (h17 : 17 ∣ x + 1) :
    let r₁ := (x ^ 6 - 1) / (x + 1)
    let r₂ := 17 * r₁ / 27
    r₁ ∣ x ^ 6 - 1 ∧ r₂ ∣ x ^ 6 - 1 := by
  dsimp only
  let f := (x - 1) * (x ^ 4 + x ^ 2 + 1)
  have factor : x ^ 6 - 1 = f * (x + 1) := by dsimp [f]; ring
  have quotient : (x ^ 6 - 1) / (x + 1) = f := by
    rw [factor, Int.mul_ediv_cancel _ (by omega)]
  rw [quotient]
  refine ⟨⟨x + 1, factor⟩, ?_⟩
  obtain ⟨c, hc⟩ : 27 ∣ f := dvd_mul_of_dvd_left h27 _
  obtain ⟨b, hb⟩ := h17
  refine ⟨27 * b, ?_⟩
  rw [factor, hc, hb, show 17 * (27 * c) = 17 * c * 27 by ring,
    Int.mul_ediv_cancel _ (by decide)]
  ring

/-! ## Characteristic-two digit congruence and Toeplitz cutoff -/

section Digits

open Polynomial

variable {R : Type*} [CommRing R] [CharP R 2]

/-- Annihilator built from the first `k` digit positions. Each step multiplies
the preceding polynomial by its copy with a rescaled variable. -/
noncomputable def submaskAnnihilatorPoly (w : R) (b : ℕ → ℕ) : ℕ → R[X]
  | 0 => 1 + X
  | k + 1 =>
    let p := submaskAnnihilatorPoly w b k
    p * p.comp ((1 + C w ^ (2 ^ (b k))) * X)

/-- Submask exponents in the order obtained by appending each new digit. -/
def submaskExponents (b : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => submaskExponents b k ++ (submaskExponents b k).map (· + 2 ^ (b k))

/-- The recursive annihilator equals the product of one linear factor for
each entry of the submask exponent list. -/
theorem submaskAnnihilatorPoly_eq_prod (w : R) (b : ℕ → ℕ) (k : ℕ) :
    submaskAnnihilatorPoly w b k =
      ((submaskExponents b k).map (fun u => 1 + C ((1 + w) ^ u) * X)).prod := by
  induction k with
  | zero => simp [submaskAnnihilatorPoly, submaskExponents]
  | succ k ih =>
    let v := 2 ^ (b k)
    let g := fun u : ℕ => (1 + C ((1 + w) ^ u) * X : R[X])
    let z := (1 + C w ^ v) * X
    have h (l : List ℕ) : (l.map g).prod.comp z =
        (l.map (fun u => g (u + v))).prod := by
      induction l with
      | nil => simp
      | cons a tl he =>
        simp only [List.map_cons, List.prod_cons, mul_comp, he]
        congr 1
        simp only [g, add_comp, one_comp, mul_comp, C_comp, pow_comp, X_comp,
          pow_add, z, v, add_pow_char_pow, one_pow, map_add, map_one, map_pow]
        ring
    change submaskAnnihilatorPoly w b k * (submaskAnnihilatorPoly w b k).comp z = _
    rw [ih]
    simp only [submaskExponents, List.map_append, List.prod_append, List.map_map]
    exact congrArg (_ * ·) (h (submaskExponents b k))

/-- Leading polynomial at half-size `s`, including the correction of order `w ^ s`
when the lowest digit position is zero. -/
noncomputable def leadingDigitTerm (w : R) (hit : Bool) (s : ℕ) : R[X] :=
  1 + X ^ (s + s) + (if hit then C w ^ s * (X ^ s + X ^ (s + s)) else 0)

omit [CharP R 2] in
/-- Changing a polynomial's argument from `X` to `u` changes its value by
a multiple of `u - X`. -/
theorem sub_dvd_comp_sub (p u : R[X]) : u - X ∣ p.comp u - p := by
  have h := Polynomial.sub_dvd_eval_sub u (X : R[X]) (p.map C)
  simp only [Polynomial.eval_map] at h
  change u - X ∣ p.comp u - p.comp X at h
  simpa using h

/-- In characteristic two, adjoining a digit of value `k ≥ 2 * s` agrees
with squaring modulo `(C w) ^ (2 * s + 1)`. -/
theorem digit_doubling_step_congruence (w : R) (p e : R[X]) (s k : ℕ) (hs : 0 < s)
    (hk : s + s ≤ k) (hp : p = 1 + X ^ (s + s) + C w * e) :
    C w ^ (s + s + 1) ∣ p * p.comp ((1 + C w ^ k) * X) - p ^ 2 := by
  let u : R[X] := (1 + C w ^ k) * X
  have hu : C w ^ k ∣ u - X := ⟨X, by dsimp [u]; ring⟩
  -- Squaring the degree-s difference doubles its divisibility in characteristic two.
  have h1 := hu.trans (sub_dvd_pow_sub_pow u X s)
  have h2 : C w ^ (k + k) ∣ u ^ (s + s) - X ^ (s + s) := by
    simpa only [pow_add, ← sq, ← sub_pow_char] using (pow_dvd_pow_of_dvd h1 2)
  have h3 := hu.trans (sub_dvd_comp_sub e u)
  have h4 : C w ^ (s + s + 1) ∣ C w * (e.comp u - e) := by
    apply (pow_dvd_pow (C w) (show s + s + 1 ≤ k + 1 by omega)).trans
    simpa [pow_succ, mul_comm] using (mul_dvd_mul_left (C w) h3)
  have h5 := dvd_add ((pow_dvd_pow (C w) (show s + s + 1 ≤ k + k by omega)).trans h2) h4
  have hd : C w ^ (s + s + 1) ∣ p.comp u - p := by
    rw [hp]
    simpa only [add_comp, one_comp, pow_comp, X_comp, mul_comp, C_comp] using
      (show C w ^ (s + s + 1) ∣
          (1 + u ^ (s + s) + C w * e.comp u) - (1 + X ^ (s + s) + C w * e) by
        convert h5 using 1; ring)
  convert hd.mul_left p using 1; ring

/-- Squaring the leading polynomial in characteristic two doubles its half-size. -/
theorem leadingDigitTerm_sq (w : R) (h : Bool) (s : ℕ) :
    (leadingDigitTerm w h s) ^ 2 = leadingDigitTerm w h (s + s) := by
  cases h <;> simp only [leadingDigitTerm, Bool.false_eq_true, ite_false, ite_true,
    add_zero, add_pow_char, one_pow, mul_pow, pow_add] <;> ring

/-- After `j + 1` digits, the leading polynomial is exact modulo
`(C w) ^ (2 ^ j + 1)` whenever the digit positions satisfy `j ≤ b j`. -/
theorem submaskAnnihilatorPoly_leading_congruence (w : R) (b : ℕ → ℕ)
    (hb : ∀ j, j ≤ b j) (j : ℕ) :
    C w ^ (2 ^ j + 1) ∣
      submaskAnnihilatorPoly w b (j + 1) - leadingDigitTerm w (decide (b 0 = 0)) (2 ^ j) := by
  induction j with
  | zero =>
    by_cases h : b 0 = 0
    · simp [submaskAnnihilatorPoly, leadingDigitTerm, h]; ring_nf
      have hz : (2 : R[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (R[X]) 2
      rw [hz, mul_zero]
      exact dvd_zero _
    · have h2 : 2 ≤ 2 ^ (b 0) := by
        exact le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [submaskAnnihilatorPoly, pow_zero, leadingDigitTerm, decide_eq_false h,
        Bool.false_eq_true, ite_false, pow_one, add_zero, add_comp, one_comp, X_comp]
      apply dvd_trans (pow_dvd_pow (C w) h2)
      refine ⟨X + X ^ 2, ?_⟩
      have hh := add_pow_char (1 : R[X]) X 2
      ring_nf at hh ⊢
      linear_combination hh
  | succ j ih =>
    let s := 2 ^ j
    let p := submaskAnnihilatorPoly w b (j + 1)
    let a := leadingDigitTerm w (decide (b 0 = 0)) s
    have hs : 0 < s := Nat.two_pow_pos j
    change C w ^ (s + 1) ∣ p - a at ih
    have ha : C w ∣ a - (1 + X ^ (s + s)) := by
      dsimp [a, leadingDigitTerm]
      split
      · simpa using ((pow_dvd_pow (C w) (show 1 ≤ s by omega)).mul_right
          (X ^ s + X ^ (s + s)))
      · simp
    have hp : C w ∣ p - (1 + X ^ (s + s)) := by
      simpa using dvd_add
        ((dvd_pow_self (C w) (Nat.succ_ne_zero s)).trans ih) ha
    obtain ⟨e, he⟩ := hp
    have hk : s + s ≤ 2 ^ b (j + 1) := by
      simpa [s, pow_succ, Nat.mul_two] using
        Nat.pow_le_pow_right (by decide : 0 < 2) (hb (j + 1))
    have h1 := digit_doubling_step_congruence w p e s _ hs hk (by linear_combination he)
    have h2 : C w ^ (s + s + 1) ∣ p ^ 2 - a ^ 2 := by
      have z := pow_dvd_pow_of_dvd ih 2
      rw [sub_pow_char, ← pow_mul] at z
      exact (pow_dvd_pow _ (by omega)).trans z
    have zz := dvd_add h1 h2
    have square : a ^ 2 = leadingDigitTerm w (decide (b 0 = 0)) (s + s) := leadingDigitTerm_sq ..
    rw [square] at zz
    simpa [submaskAnnihilatorPoly, s, pow_succ, Nat.mul_two, p, sub_add_sub_cancel] using zz

end Digits

/-- For `B = 2 * s` and `d = s + k`, the condition `4 * k ≥ s` is the
threshold `d ≥ 5 * B / 8` in rational arithmetic. From this point the Toeplitz
valuation lower bound `s ^ 2 + 4 * s * k` reaches the truncation order `Q / 2 = 2 * s ^ 2`. -/
theorem char2_toeplitz_valuation_cutoff {s k : ℕ} (h : s ≤ 4 * k) :
    2 * s ^ 2 ≤ s ^ 2 + 4 * s * k := by
  nlinarith [Nat.mul_le_mul_left s h]

/-! ## CAMPS block projections and spectral bounds -/

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Ordered product of the first `n` operators. The last factor to be
appended acts first on the input vector. -/
def operatorChain (H : ℕ → E →ₗ[ℂ] E) : ℕ → E →ₗ[ℂ] E
  | 0 => LinearMap.id
  | n + 1 => (operatorChain H n).comp (H n)

/-- The overlap is bounded by the surviving norm plus projected losses.
Moving `P j` through the preceding factors uses commutation with each `H i` for `i < j`. -/
theorem block_projection_telescope (L : ℕ) (H P : ℕ → E →ₗ[ℂ] E) (v x : E)
    (hv : ‖v‖ ≤ 1) (hc : ∀ i y, ‖H i y‖ ≤ ‖y‖)
    (fixP : ∀ i y, inner ℂ v (P i y) = inner ℂ v y)
    (cross : ∀ i j, i < j → ∀ y, P j (H i y) = H i (P j y)) :
    ‖inner ℂ v x‖ ≤ ‖operatorChain H L x‖ +
      ∑ j ∈ range L, ‖P j (x - H j x)‖ := by
  have contract (k : ℕ) (y : E) : ‖operatorChain H k y‖ ≤ ‖y‖ := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih => exact (ih (H k y)).trans (hc k y)
  have move (k j : ℕ) (h : k ≤ j) (y : E) :
      P j (operatorChain H k y) = operatorChain H k (P j y) := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      change P j (operatorChain H k (H k y)) = operatorChain H k (H k (P j y))
      rw [ih (by omega), cross k j (by omega)]
  have one (y : E) : ‖inner ℂ v y‖ ≤ ‖y‖ :=
    (norm_inner_le_norm v y).trans
      (by simpa using mul_le_mul_of_nonneg_right hv (norm_nonneg y))
  have tel (k : ℕ) : ‖inner ℂ v x‖ ≤ ‖inner ℂ v (operatorChain H k x)‖ +
      ∑ j ∈ range k, ‖P j (x - H j x)‖ := by
    induction k with
    | zero => simp [operatorChain]
    | succ k ih =>
      have eqn : operatorChain H k x =
          operatorChain H (k + 1) x + operatorChain H k (x - H k x) := by
        simp [operatorChain, map_sub]
      have q := norm_add_le (inner ℂ v (operatorChain H (k + 1) x))
        (inner ℂ v (operatorChain H k (x - H k x)))
      rw [← inner_add_right, ← eqn] at q
      have u := one (operatorChain H k (P k (x - H k x)))
      rw [← move k k le_rfl, fixP, move k k le_rfl] at u
      rw [sum_range_succ]
      linarith [contract k (P k (x - H k x))]
  exact (tel L).trans (add_le_add (one _) le_rfl)

/-- Squared bounds on the surviving chain and each projected loss give the
block-projection overlap estimate used for Clifford-invariant CAMPS. -/
theorem clifford_camps_block_projection_bound (L K : ℕ) (H P : ℕ → E →ₗ[ℂ] E) (v x : E)
    (hv : ‖v‖ ≤ 1) (hc : ∀ i y, ‖H i y‖ ≤ ‖y‖)
    (fixP : ∀ i y, inner ℂ v (P i y) = inner ℂ v y)
    (cross : ∀ i j, i < j → ∀ y, P j (H i y) = H i (P j y))
    (D t ε u : ℝ) (hD : 0 ≤ D)
    (hG : ‖operatorChain H L x‖ ^ 2 ≤ (t⁻¹) ^ L * u)
    (hJ : ∀ j ∈ range L, ‖P j (x - H j x)‖ ^ 2 ≤ D ^ 2 * (t + 2 ^ K * ε)) :
    ‖inner ℂ v x‖ ≤ Real.sqrt ((t⁻¹) ^ L * u) + L * D * Real.sqrt (t + 2 ^ K * ε) := by
  apply (block_projection_telescope L H P v x hv hc fixP cross).trans
  apply add_le_add
  · simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hG
  · have h j (hj : j ∈ range L) := Real.sqrt_le_sqrt (hJ j hj)
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg D),
      Real.sqrt_sq hD] at h
    simpa [mul_assoc] using sum_le_sum h

end Blocks

/-- Diagonal projector for a subset of an orthonormal basis. -/
noncomputable def basisSubsetProjector {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    Matrix ι ι ℂ := Matrix.diagonal (fun i => if i ∈ s then 1 else 0)

/-- An upper bound on the selected real diagonal entries bounds the real
trace against their basis projector by the subset size times that bound. -/
theorem trace_mul_basisSubsetProjector_le {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (A : Matrix ι ι ℂ) (u : ℝ) (h : ∀ i ∈ s, (A i i).re ≤ u) :
    (A * basisSubsetProjector s).trace.re ≤ s.card * u := by
  classical
  have eqn : (A * basisSubsetProjector s).trace.re = ∑ i ∈ s, (A i i).re := by
    simp [basisSubsetProjector, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
      mul_ite, Complex.re_sum, Finset.sum_ite_mem]
  rw [eqn]
  simpa using sum_le_sum h

/-- In a product-indexed orthonormal basis, a local size bound of `t⁻¹`
bounds the projected real trace by `(t⁻¹) ^ L` times the operator norm. -/
theorem product_basis_projector_trace_le {L : ℕ} {ι : Fin L → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : ∀ i, Finset (ι i))
    (v : OrthonormalBasis ((i : Fin L) → ι i) ℂ E) (A : E →L[ℂ] E)
    (t : ℝ) (hr : ∀ i, ((s i).card : ℝ) ≤ t⁻¹) :
    ((Matrix.of fun i j => inner ℂ (v i) (A (v j))) *
      basisSubsetProjector (Fintype.piFinset s)).trace.re ≤ (t⁻¹) ^ L * ‖A‖ := by
  apply (trace_mul_basisSubsetProjector_le _ _ ‖A‖ ?_).trans
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Fintype.card_piFinset, Nat.cast_prod]
    simpa using prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (s i).card)
      (fun i _ => hr i)
  · intro i _
    calc
      _ ≤ ‖inner ℂ (v i) (A (v i))‖ := Complex.re_le_norm _
      _ ≤ ‖v i‖ * ‖A (v i)‖ := norm_inner_le_norm _ _
      _ ≤ ‖A‖ := by simpa [v.orthonormal.norm_eq_one] using A.le_opNorm (v i)

/-- For a self-adjoint contraction with low energy on its range, the frame
approximation error and the number of test vectors bound their total squared overlaps. -/
theorem local_block_low_energy_bound {E ι J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype J] (s : Finset ι) (v : ι → E) (hv : ∀ i ∈ s, ‖v i‖ = 1)
    (x : J → E) (Z A : E →ₗ[ℂ] E) (t δ D : ℝ) (hn : 0 ≤ t + δ)
    (hs : (s.card : ℝ) ≤ D ^ 2) (hc : ∀ y, ‖Z y‖ ≤ ‖y‖)
    (hz : ∀ y z, inner ℂ y (Z z) = inner ℂ (Z y) z)
    (low : ∀ y, (inner ℂ (Z y) (A (Z y))).re ≤ t * ‖Z y‖ ^ 2)
    (err : ∀ z, ‖(∑ j, (inner ℂ (x j) z) • x j) - A z‖ ≤ δ * ‖z‖) :
    ∑ i ∈ s, ∑ j, ‖inner ℂ (v i) (Z (x j))‖ ^ 2 ≤ D ^ 2 * (t + δ) := by
  have bound (i) (hi : i ∈ s) : (∑ j, ‖inner ℂ (v i) (Z (x j))‖ ^ 2) ≤ t + δ := by
    simp_rw [hz]
    let z := Z (v i)
    let r := ∑ j, (inner ℂ (x j) z) • x j
    have eqn : (inner ℂ z r).re = ∑ j, ‖inner ℂ z (x j)‖ ^ 2 := by
      simp only [r, inner_sum, inner_smul_right, Complex.re_sum]
      apply sum_congr rfl
      intro j _
      rw [← inner_conj_symm (x j) z, mul_comm, Complex.mul_conj, Complex.sq_norm]
      simp
    have hh := (Complex.re_le_norm (inner ℂ z (r - A z))).trans (norm_inner_le_norm _ _)
    rw [inner_sub_right, Complex.sub_re] at hh
    have ee := mul_le_mul_of_nonneg_left (err z) (norm_nonneg z)
    change ‖z‖ * ‖r - A z‖ ≤ _ at ee
    have h1 : ‖z‖ ≤ 1 := (hc _).trans_eq (hv i hi)
    have h2 : ‖z‖ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (1 - ‖z‖), mul_nonneg (sub_nonneg.mpr h1) (norm_nonneg z)]
    change (∑ j, ‖inner ℂ z (x j)‖ ^ 2) ≤ _
    rw [← eqn]
    have hlo := low (v i)
    change (inner ℂ z (A z)).re ≤ t * ‖z‖ ^ 2 at hlo
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]
  calc
    _ ≤ ∑ _i ∈ s, (t + δ) := sum_le_sum bound
    _ = (s.card : ℝ) * (t + δ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hn

/-! ## Fourier Pauli bit product -/

/-- Contribution of one output bit `y` to the Fourier Pauli sum, with flip
and sign bits and Fourier factors `u` and `v`. -/
noncomputable def fourierPauliBitTerm (flip sign y : Bool) (u v : ℂ) : ℂ :=
  (if y && sign then -1 else 1) * (if y then u else 1) *
    (if xor y flip then v else 1)

/-- Summing over all output words factors the Fourier Pauli expression into
one explicit two-term sum per bit. -/
theorem post_qft_pauli_bit_product {m : ℕ} (a b : Fin m → Bool) (u v : Fin m → ℂ) :
    (∑ y : Fin m → Bool, ∏ j, fourierPauliBitTerm (a j) (b j) (y j) (u j) (v j)) =
    ∏ j, (if a j then v j + (if b j then -1 else 1) * u j
        else 1 + (if b j then -1 else 1) * u j * v j) := by
  rw [← Fintype.prod_sum (fun j y => fourierPauliBitTerm (a j) (b j) y (u j) (v j))]
  apply prod_congr rfl
  intro j _
  cases a j <;> cases b j <;> simp [fourierPauliBitTerm] <;> ring

end ShorResearch.SlidingWindowDecodingAndPostQftCampsBarriers
