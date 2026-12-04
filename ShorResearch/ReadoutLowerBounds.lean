import Mathlib.Algebra.Order.Round
import Mathlib.RingTheory.RootsOfUnity.Complex
import ShorResearch.OddCycleObstructions
import ShorResearch.ScatteredReadout

/-!
# Deterministic lower bounds for scattered Fourier readout

A mask assignment is the subset of its retained positions whose bits are one.
The Fourier character uses turns, so subtracting any integer preserves it.

Equations (19)–(21) give a projection bound, its signed-digit consequence,
and a two-mask bound using the variance of uniform signs. The latter yields
`exists_mask_logOrder_sub_twoThirds`. The final two sections compute the
low-bit chi-squared endpoint and prove the discrete smoothing bound (22).
-/

namespace ShorResearch.ReadoutLowerBounds

open Finset ShorResearch.ScatteredReadout

/-! ## Mask marginals and circular distance -/

/-- The set of positions in the mask at which the word has a one. -/
def bits (F : Finset ℕ) (y : ℕ) : Finset ℕ := F.filter (fun j => y.testBit j)

/-- The probability of assignment `v` under the projection onto `F`. -/
noncomputable def maskProb (m : ℕ) (p : ℕ → ℝ) (F v : Finset ℕ) : ℝ :=
  ∑ y ∈ range (2 ^ m), if bits F y = v then p y else 0

/-- Total variation distance of the projected law from uniform fair bits. -/
noncomputable def maskTV (m : ℕ) (p : ℕ → ℝ) (F : Finset ℕ) : ℝ :=
  (1 / 2) * ∑ v ∈ F.powerset, |maskProb m p F v - (2 : ℝ)⁻¹ ^ F.card|

/-- Pearson chi-squared divergence of the projected law from uniform fair bits. -/
noncomputable def maskChiSq (m : ℕ) (p : ℕ → ℝ) (F : Finset ℕ) : ℝ :=
  2 ^ F.card * ∑ v ∈ F.powerset, (maskProb m p F v - (2 : ℝ)⁻¹ ^ F.card) ^ 2

/-- The parity moment of the positions in `S`. -/
noncomputable def walshExpect (m : ℕ) (p : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ y ∈ range (2 ^ m), p y * (-1) ^ (bits S y).card

/-- The assignment representation agrees with the cylinder convention of the
scattered-readout module on every assignment supported by the mask. -/
theorem maskProb_eq_cylinder (m : ℕ) (p : ℕ → ℝ) (F v : Finset ℕ) (hv : v ⊆ F) :
    maskProb m p F v = ∑ y ∈ range (2 ^ m),
      p y * cylinderIndicator m F (fun j => decide (j ∈ v)) y := by
  apply sum_congr rfl
  intro y hy
  have hiff : bits F y = v ↔ ∀ j ∈ F, y.testBit j = decide (j ∈ v) := by
    constructor
    · intro he j hj
      have he' : (y.testBit j = true) ↔ j ∈ v := by
        rw [← he]
        simp [bits, hj]
      by_cases h : j ∈ v <;> simp_all
    · intro h
      ext j
      by_cases hj : j ∈ F
      · simp [bits, hj, h j hj]
      · simp [bits, hj, show j ∉ v from fun hjv => hj (hv hjv)]
  simp only [cylinderIndicator, mem_range.mp hy, true_and, hiff]
  split <;> simp

/-- Fractional part centered at the nearest integer. -/
noncomputable def centeredFrac (x : ℝ) : ℝ := x - round x

/-- Distance to the nearest integer, in turns. -/
noncomputable def distToInt (x : ℝ) : ℝ := |centeredFrac x|

/-- A nearest-integer representative has magnitude at most half a turn. -/
theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

/-- Subtracting any specified integer bounds the distance to the nearest integer. -/
theorem distToInt_le (x : ℝ) (k : ℤ) : distToInt x ≤ |x - k| := round_le x k

/-- The additive circle character, with its real argument measured in turns. -/
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, mul_add, Complex.exp_add]

private theorem phase_int (k : ℤ) : phase k = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem phase_center (x : ℝ) : phase (centeredFrac x) = phase x := by
  have h := phase_add (centeredFrac x) (round x)
  simpa [centeredFrac, phase_int] using h.symm

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by simp [phase, Complex.norm_exp]

private theorem chord_le (x : ℝ) : ‖phase x - 1‖ ≤ 2 * Real.pi * |x| := by
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)])

/-- Chord length is bounded by the length of the shorter circular arc. -/
theorem norm_phase_sub_one_le (x : ℝ) : ‖phase x - 1‖ ≤ 2 * Real.pi * distToInt x := by
  simpa only [phase_center, distToInt] using chord_le (centeredFrac x)

private theorem phase_chord (x y : ℝ) : ‖phase x - phase y‖ = ‖phase (x - y) - 1‖ := by
  have h := phase_add (x - y) y
  rw [sub_add_cancel] at h
  rw [h, ← sub_one_mul, norm_mul, phase_norm, mul_one]

/-- The circular chord bound for two arbitrary arguments. -/
theorem norm_phase_sub_le (x y : ℝ) : ‖phase x - phase y‖ ≤ 2 * Real.pi * distToInt (x - y) := by
  rw [phase_chord]
  exact norm_phase_sub_one_le _

/-- A bounded complex observable distinguishes two mask laws by at most twice
its uniform norm times their total variation distance. -/
theorem tv_duality_bound (m : ℕ) (p : ℕ → ℝ) (F : Finset ℕ) (f : Finset ℕ → ℂ)
    (M : ℝ) (hf : ∀ v ∈ F.powerset, ‖f v‖ ≤ M) :
    ‖∑ v ∈ F.powerset, ((maskProb m p F v - (2 : ℝ)⁻¹ ^ F.card : ℝ) : ℂ) * f v‖ ≤
      2 * M * maskTV m p F := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∑ v ∈ F.powerset, |maskProb m p F v - (2 : ℝ)⁻¹ ^ F.card| * M :=
      sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hf v hv) (abs_nonneg _)
    _ = _ := by rw [← sum_mul, maskTV]; ring

private theorem sum_mask (m : ℕ) (p : ℕ → ℝ) (F : Finset ℕ) (f : Finset ℕ → ℂ) :
    ∑ v ∈ F.powerset, (maskProb m p F v : ℂ) * f v =
      ∑ y ∈ range (2 ^ m), (p y : ℂ) * f (bits F y) := by
  simp only [maskProb, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have h : bits F y ∈ F.powerset := mem_powerset.mpr (filter_subset _ _)
  simp [apply_ite Complex.ofReal, ite_mul, sum_ite_eq, h]

private theorem grid_phase (Q d y : ℕ) :
    phase ((d : ℝ) * y / Q) =
      Complex.exp (2 * Real.pi * Complex.I * ((d * y : ℕ) : ℂ) / (Q : ℂ)) := by
  unfold phase
  congr 1
  push_cast
  ring

/-! ## Phase projection and the two-mask bound -/

private theorem binary_residue (m y : ℕ) :
    ∑ j ∈ range m, (if y.testBit j then 2 ^ j else 0) = y % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases y.testBit m <;> simp

private theorem phase_sum (F : Finset ℕ) (t : ℕ → ℝ) :
    phase (∑ j ∈ F, t j) = ∏ j ∈ F, phase (t j) := by
  induction F using Finset.induction_on with
  | empty => simp [phase]
  | insert i F hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih]

/-- The signed sum of bit phases, with sign positive at the ones of the assignment. -/
private noncomputable def swing (t : ℕ → ℝ) (F v : Finset ℕ) : ℝ :=
  ∑ j ∈ F, if j ∈ v then t j else -t j

private theorem swing_bits (t : ℕ → ℝ) (F : Finset ℕ) (y : ℕ) :
    swing t F (bits F y) = ∑ j ∈ F, if y.testBit j then t j else -t j := by
  apply sum_congr rfl
  intro j hj
  simp [bits, hj]

private theorem swing_insert {j : ℕ} {F v : Finset ℕ} (hj : j ∉ F) (hv : v ⊆ F)
    (t : ℕ → ℝ) :
    swing t (insert j F) v = -t j + swing t F v ∧
    swing t (insert j F) (insert j v) = t j + swing t F v := by
  have hjv : j ∉ v := fun h => hj (hv h)
  simp only [swing, sum_insert hj, hjv, ↓reduceIte, mem_insert_self, true_and]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [ne_of_mem_of_not_mem hi hj]

private theorem swing_variance (t : ℕ → ℝ) (F : Finset ℕ) :
    ∑ v ∈ F.powerset, swing t F v ^ 2 = 2 ^ F.card * ∑ j ∈ F, t j ^ 2 := by
  induction F using Finset.induction_on with
  | empty => simp [swing]
  | insert j F hj ih =>
    rw [sum_powerset_insert hj, ← sum_add_distrib]
    calc
      _ = ∑ v ∈ F.powerset, (2 * t j ^ 2 + 2 * swing t F v ^ 2) := by
        apply sum_congr rfl
        intro v hv
        obtain ⟨h₀, h₁⟩ := swing_insert hj (mem_powerset.mp hv) t
        rw [h₀, h₁]
        ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ih, sum_const, card_powerset, nsmul_eq_mul,
          card_insert_of_notMem hj, pow_succ, sum_insert hj]
        push_cast
        ring

private theorem phase_half {t : ℝ} (ht : |t| = 1 / 2) : phase t = -1 := by
  rcases (abs_eq (by norm_num : 0 ≤ (1 / 2 : ℝ))).mp ht with rfl | rfl
  · unfold phase
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, mul_comm, Complex.exp_pi_mul_I]
  · unfold phase
    rw [show 2 * Real.pi * -(1 / 2) = -Real.pi by ring]
    simp [mul_comm Complex.I, Complex.exp_neg]

private theorem swing_zero_mean (t : ℕ → ℝ) {F : Finset ℕ} {j : ℕ} (hj : j ∈ F)
    (ht : |t j| = 1 / 2) (b : ℝ) :
    ∑ v ∈ F.powerset, phase (b + swing t F v / 2) = 0 := by
  let A := F.erase j
  have hjA : j ∉ A := notMem_erase _ _
  conv_lhs => rw [show F = insert j A from (insert_erase hj).symm]
  rw [sum_powerset_insert hjA, ← sum_add_distrib]
  apply sum_eq_zero
  intro v hv
  obtain ⟨h₀, h₁⟩ := swing_insert hjA (mem_powerset.mp hv) t
  rw [h₀, h₁, show b + (t j + swing t A v) / 2 =
    (b + (-t j + swing t A v) / 2) + t j by ring, phase_add _ (t j), phase_half ht]
  ring

private theorem phase_bits (m d y : ℕ) (hy : y < 2 ^ m) :
    phase ((d : ℝ) * y / 2 ^ m) =
      phase (∑ j ∈ range m, if y.testBit j then centeredFrac ((d : ℝ) * 2 ^ j / 2 ^ m) else 0) := by
  let q (j : ℕ) := (d : ℝ) * 2 ^ j / 2 ^ m
  have hcast : ∑ j ∈ range m, (if y.testBit j then (2 : ℝ) ^ j else 0) = y := by
    exact_mod_cast (binary_residue m y).trans (Nat.mod_eq_of_lt hy)
  have h : ∑ j ∈ range m, (if y.testBit j then q j else 0) = (d : ℝ) * y / 2 ^ m := by
    rw [← hcast, mul_sum, sum_div]
    apply sum_congr rfl
    intro j _
    split <;> simp [q, *]
  rw [← h, phase_sum, phase_sum]
  apply prod_congr rfl
  intro j _
  split <;> simp [q, phase_center]

private theorem swing_chord_uniform (t : ℕ → ℝ) (E : Finset ℕ) (L : ℕ)
    (ht : ∀ j ∈ E, |t j| ≤ (L : ℝ)⁻¹) :
    (2 : ℝ)⁻¹ ^ E.card * ∑ v ∈ E.powerset, ‖phase (swing t E v / 2) - 1‖ ≤
      Real.pi * Real.sqrt E.card / L := by
  let N := (2 : ℝ) ^ E.card
  have hN : 0 < N := by dsimp [N]; positivity
  have hcs := sum_mul_sq_le_sq_mul_sq E.powerset (fun _ => (1 : ℝ)) (fun v => |swing t E v|)
  simp only [one_mul, one_pow, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_one, sq_abs, swing_variance] at hcs
  have hsq : ∑ j ∈ E, t j ^ 2 ≤ (E.card : ℝ) * ((L : ℝ)⁻¹) ^ 2 := by
    calc
      _ ≤ ∑ _j ∈ E, ((L : ℝ)⁻¹) ^ 2 := sum_le_sum fun j hj =>
        (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (ht j hj) 2)
      _ = _ := by simp
  have hsum : ∑ v ∈ E.powerset, |swing t E v| ≤ N * Real.sqrt E.card * (L : ℝ)⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ N * (N * ∑ j ∈ E, t j ^ 2) := hcs
      _ ≤ N * (N * ((E.card : ℝ) * ((L : ℝ)⁻¹) ^ 2)) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hch (v : Finset ℕ) : ‖phase (swing t E v / 2) - 1‖ ≤ Real.pi * |swing t E v| := by
    convert chord_le (swing t E v / 2) using 1
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [inv_pow]
  change N⁻¹ * _ ≤ _
  apply (inv_mul_le_iff₀ hN).mpr
  calc
    _ ≤ ∑ v ∈ E.powerset, Real.pi * |swing t E v| := sum_le_sum fun v _ => hch v
    _ ≤ Real.pi * (N * Real.sqrt E.card * (L : ℝ)⁻¹) := by rw [← mul_sum]; gcongr
    _ = _ := by ring


private theorem mask_transfer (m : ℕ) (p : ℕ → ℝ) (F : Finset ℕ) (f : Finset ℕ → ℂ)
    (hf : ∀ v ∈ F.powerset, ‖f v‖ ≤ 1) :
    ‖(∑ y ∈ range (2 ^ m), (p y : ℂ) * f (bits F y)) -
      (((2 : ℝ)⁻¹ ^ F.card : ℝ) : ℂ) * ∑ v ∈ F.powerset, f v‖ ≤ 2 * maskTV m p F := by
  have h := tv_duality_bound m p F f 1 hf
  simpa only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, sum_mask, mul_one] using h

private theorem transfer_chord (m : ℕ) (p : ℕ → ℝ) (hp : ∑ y ∈ range (2 ^ m), p y = 1)
    (t : ℕ → ℝ) (E : Finset ℕ) (L : ℕ) (ht : ∀ j ∈ E, |t j| ≤ (L : ℝ)⁻¹) :
    ∑ y ∈ range (2 ^ m), p y * ‖phase (swing t E (bits E y) / 2) - 1‖ ≤
      2 * maskTV m p E + Real.pi * Real.sqrt E.card / L := by
  -- A chord has length in [0, 2]. Subtracting one gives a unit-bounded TV test.
  let h (v : Finset ℕ) := ‖phase (swing t E v / 2) - 1‖
  have hh (v : Finset ℕ) : |h v - 1| ≤ 1 := by
    have hb := norm_sub_le (phase (swing t E v / 2)) 1
    rw [phase_norm, norm_one] at hb
    exact abs_le.mpr ⟨by dsimp [h]; linarith [norm_nonneg (phase (swing t E v / 2) - 1)],
      by dsimp [h]; linarith⟩
  have htv := mask_transfer m p E (fun v => ((h v - 1 : ℝ) : ℂ))
    (fun v _ => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hh v)
  have hreal :
      |(∑ y ∈ range (2 ^ m), p y * (h (bits E y) - 1)) -
        (2 : ℝ)⁻¹ ^ E.card * ∑ v ∈ E.powerset, (h v - 1)| ≤ 2 * maskTV m p E := by
    simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using htv
  have hmass : (2 : ℝ)⁻¹ ^ E.card * (2 : ℝ) ^ E.card = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  simp only [mul_sub, mul_one, sum_sub_distrib, hp, sum_const, nsmul_eq_mul, card_powerset,
    Nat.cast_pow, Nat.cast_ofNat, hmass] at hreal
  have hU := swing_chord_uniform t E L ht
  change _ * ∑ v ∈ E.powerset, h v ≤ _ at hU
  change ∑ y ∈ _, p y * h _ ≤ _
  linarith [(le_abs_self _).trans hreal]

private theorem centered_partition (m d y : ℕ) (hy : y < 2 ^ m) {F E : Finset ℕ}
    (hF : F ⊆ range m) (hE : E ⊆ range m) (hdis : Disjoint F E)
    (t : ℕ → ℝ) (ht : ∀ j, t j = centeredFrac ((d : ℝ) * 2 ^ j / 2 ^ m)) :
    phase ((d : ℝ) * y / 2 ^ m) =
      phase (((∑ j ∈ range m, t j) + swing t F (bits F y)) / 2 +
        swing t E (bits E y) / 2 + swing t (range m \ (F ∪ E)) (bits (range m \ (F ∪ E)) y) / 2) := by
  rw [phase_bits m d y hy]
  congr 1
  let u (j : ℕ) := if y.testBit j then t j else -t j
  have hs := sum_sdiff (f := u) (union_subset hF hE)
  rw [sum_union hdis] at hs
  have he : (∑ j ∈ range m, if y.testBit j then t j else 0) * 2 =
      (∑ j ∈ range m, t j) + ∑ j ∈ range m, u j := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp only [u]
    split <;> ring
  simp_rw [← ht, swing_bits]
  change _ = ((_ + ∑ j ∈ F, u j) / 2 + (∑ j ∈ E, u j) / 2 + (∑ j ∈ _, u j) / 2)
  linarith

private theorem tail_chord (t : ℕ → ℝ) (T v : Finset ℕ) :
    ‖phase (swing t T v / 2) - 1‖ ≤ Real.pi * ∑ j ∈ T, |t j| := by
  have h : |swing t T v| ≤ ∑ j ∈ T, |t j| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro j _
    split <;> simp
  have hc := chord_le (swing t T v / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hc
  nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

/-- Keeping a half-turn bit forces cancellation under the uniform law. The small
arcs on a disjoint mask cost their root-mean-square uniform error and twice
that mask's total variation distance. -/
theorem phase_dichotomy_tv_bound {G : Type*} [Group G] [DecidableEq G] (a : G)
    (m d L : ℕ) {F E : Finset ℕ} (hF : F ⊆ range m) (hE : E ⊆ range m)
    (hdis : Disjoint F E) {j : ℕ} (hj : j ∈ F)
    (hhalf : distToInt ((d : ℝ) * 2 ^ j / 2 ^ m) = 1 / 2)
    (hsmall : ∀ i ∈ E, distToInt ((d : ℝ) * 2 ^ i / 2 ^ m) ≤ (L : ℝ)⁻¹) :
    (shorCharFunc a (2 ^ m) d).re ≤
      2 * maskTV m (shorProb a (2 ^ m)) F + 2 * maskTV m (shorProb a (2 ^ m)) E +
      Real.pi * Real.sqrt E.card / L +
      Real.pi * ∑ i ∈ range m \ (F ∪ E), distToInt ((d : ℝ) * 2 ^ i / 2 ^ m) := by
  let t (i : ℕ) := centeredFrac ((d : ℝ) * 2 ^ i / 2 ^ m)
  let p := shorProb a (2 ^ m)
  let T := range m \ (F ∪ E)
  let b := (∑ i ∈ range m, t i) / 2
  let f (v : Finset ℕ) := phase (b + swing t F v / 2)
  -- A chord has length in [0, 2]. Subtracting one gives a unit-bounded TV test.
  let h (v : Finset ℕ) := ‖phase (swing t E v / 2) - 1‖
  let tail := Real.pi * ∑ i ∈ T, |t i|
  have hp : ∑ y ∈ range (2 ^ m), p y = 1 := shorProb_sum_eq_one a (by positivity)
  have hf := mask_transfer m p F f (fun _ _ => (phase_norm _).le)
  rw [show ∑ v ∈ F.powerset, f v = 0 from swing_zero_mean t hj hhalf b, mul_zero, sub_zero] at hf
  have hg := transfer_chord m p hp t E L hsmall
  have hpoint (y : ℕ) (hy : y ∈ range (2 ^ m)) :
      ‖phase ((d : ℝ) * y / 2 ^ m) - f (bits F y)‖ ≤ h (bits E y) + tail := by
    let x := b + swing t F (bits F y) / 2
    let z := swing t E (bits E y) / 2
    let w := swing t T (bits T y) / 2
    rw [centered_partition m d y (mem_range.mp hy) hF hE hdis t (fun _ => rfl), add_div]
    change ‖phase (x + z + w) - phase x‖ ≤ _ + _
    calc
      _ ≤ ‖phase (x + z + w) - phase (x + z)‖ + ‖phase (x + z) - phase x‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ tail + h (bits E y) := by
        simp only [phase_chord, add_sub_cancel_left]
        exact add_le_add (tail_chord t T (bits T y)) le_rfl
      _ = _ := add_comm _ _
  have herr : ‖shorCharFunc a (2 ^ m) d -
      ∑ y ∈ range (2 ^ m), (p y : ℂ) * f (bits F y)‖ ≤
      (∑ y ∈ range (2 ^ m), p y * h (bits E y)) + tail := by
    unfold shorCharFunc
    simp_rw [← grid_phase (2 ^ m) d]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    change ‖(∑ y ∈ _, (p y : ℂ) * _) - ∑ y ∈ _, (p y : ℂ) * _‖ ≤ _
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ y ∈ range (2 ^ m), p y * (h (bits E y) + tail) := by
        apply sum_le_sum
        intro y hy
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (shorProb_nonneg ..)]
        exact mul_le_mul_of_nonneg_left (hpoint y hy) (shorProb_nonneg ..)
      _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hp, one_mul]
  have hh := norm_le_norm_sub_add (shorCharFunc a (2 ^ m) d)
    (∑ y ∈ range (2 ^ m), (p y : ℂ) * f (bits F y))
  change _ ≤ _ + _ + _ + tail
  change ∑ y ∈ _, p y * h _ ≤ _ at hg
  linarith [Complex.re_le_norm (shorCharFunc a (2 ^ m) d)]

/-- Replacing each omitted bit by its midpoint loses at most π times the total
omitted distance to the integers. -/
theorem phase_projection_tv_lower {G : Type*} [Group G] [DecidableEq G] (a : G)
    (m d : ℕ) {F : Finset ℕ} (hF : F ⊆ range m) {j : ℕ} (hj : j ∈ F)
    (hhalf : distToInt ((d : ℝ) * 2 ^ j / 2 ^ m) = 1 / 2) :
    (1 / 2 : ℝ) * ((shorCharFunc a (2 ^ m) d).re -
      Real.pi * ∑ i ∈ range m \ F, distToInt ((d : ℝ) * 2 ^ i / 2 ^ m)) ≤
      maskTV m (shorProb a (2 ^ m)) F := by
  have h := phase_dichotomy_tv_bound a m d 1 hF (empty_subset (range m))
    (by simp) hj hhalf (by simp)
  have he : maskTV m (shorProb a (2 ^ m)) ∅ = 0 := by
    simp [maskTV, maskProb, bits, shorProb_sum_eq_one a (by positivity : 0 < 2 ^ m)]
  simp only [he, card_empty, Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_div, add_zero,
    union_empty] at h
  linarith

/-! ## Reflected digit blocks and Walsh witnesses -/

private theorem readout_pi_lt_four : Real.pi < 4 := by
  have h := Real.lt_tan (x := Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])
  rw [Real.tan_pi_div_four] at h
  linarith

private theorem half_turn_level {d B : ℕ} (hd : 0 < d) (hB : d < 2 ^ B) :
    ∃ s ∈ Icc 1 B, distToInt ((d : ℝ) / 2 ^ s) = 1 / 2 := by
  obtain ⟨k, o, ⟨u, hu⟩, hd'⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have hk : 2 ^ k ≤ d := by rw [hd']; exact Nat.le_mul_of_pos_right _ (by omega)
  have hkB := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hk.trans_lt hB)
  refine ⟨k + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have he : (d : ℝ) / 2 ^ (k + 1) = (u : ℝ) + 2⁻¹ := by
    rw [hd', hu, pow_succ]
    push_cast
    field_simp
  simp [he, distToInt, centeredFrac]
  norm_num

private theorem reflected_phase (d m s : ℕ) (hs : s ≤ m) :
    (d : ℝ) * 2 ^ (m - s) / 2 ^ m = d / 2 ^ s := by
  have he : (2 : ℝ) ^ m = 2 ^ (m - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
  rw [he]
  field_simp

private theorem geom_prefix (n : ℕ) : ∑ i ∈ range n, (2 : ℝ) ^ i ≤ 2 ^ n := by
  have hh := geom_sum_mul (2 : ℝ) n
  linarith

/-- The reflected block for a signed digit at position `p`, clipped at bit zero. -/
def digitBlock (m L p : ℕ) : Finset ℕ := Ico (m - p - L) (m - p)

/-- The canonical union of reflected blocks fits the digit-count times width budget. -/
theorem digitBlock_union_card_le {ι : Type*} (I : Finset ι) (p : ι → ℕ) (m L : ℕ) :
    (I.biUnion (fun i => digitBlock m L (p i))).card ≤ I.card * L := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ I, L := by
      apply sum_le_sum
      intro i _
      rw [digitBlock, Nat.card_Ico]
      omega
    _ = _ := by simp

private theorem digit_tail (A : Finset ℕ) (n L : ℕ)
    (hA : ∀ j ∈ A, j ∉ Ico (n - L) n) :
    ∑ j ∈ A, (if j < n then (2 : ℝ) ^ j / 2 ^ n else 0) ≤ (2 : ℝ)⁻¹ ^ L := by
  rw [← sum_filter]
  have hs : (A.filter (· < n)) ⊆ range (n - L) := by
    intro j hj
    obtain ⟨hj, hjn⟩ := mem_filter.mp hj
    have := hA j hj
    simp only [mem_Ico, not_and] at this
    exact mem_range.mpr (by omega)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  by_cases hL : L ≤ n
  · rw [← sum_div, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ (2 : ℝ) ^ (n - L) * 2 ^ L := by gcongr; exact geom_prefix _
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hL]
  · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ L)]

private theorem sparse_tail {ι : Type*} (I : Finset ι) (s : ι → ℤ) (p : ι → ℕ)
    (m d L : ℕ) (F : Finset ℕ) (hd : (d : ℤ) = ∑ i ∈ I, s i * 2 ^ (p i))
    (hs : ∀ i ∈ I, |s i| = 1) (hp : ∀ i ∈ I, p i < m)
    (hF : ∀ i ∈ I, digitBlock m L (p i) ⊆ F) :
    ∑ j ∈ range m \ F, distToInt ((d : ℝ) * 2 ^ j / 2 ^ m) ≤ (I.card : ℝ) * (2 : ℝ)⁻¹ ^ L := by
  let n (i : ι) := m - p i
  let a (i : ι) (j : ℕ) := (s i : ℝ) * 2 ^ j / 2 ^ (n i)
  let z (i : ι) (j : ℕ) : ℤ := if n i ≤ j then s i * 2 ^ (j - n i) else 0
  let e (i : ι) (j : ℕ) : ℝ := if j < n i then 2 ^ j / 2 ^ (n i) else 0
  have he (i : ι) (hi : i ∈ I) (j : ℕ) : |a i j - (z i j : ℝ)| = e i j := by
    by_cases hlt : j < n i
    · have hsign : |(s i : ℝ)| = 1 := by exact_mod_cast hs i hi
      simp [a, z, e, hlt, not_le.mpr hlt, abs_div, abs_mul, hsign]
    · have hle := le_of_not_gt hlt
      have hj : (2 : ℝ) ^ j = 2 ^ (j - n i) * 2 ^ (n i) := by rw [← pow_add, Nat.sub_add_cancel hle]
      simp [a, z, e, hlt, hle, hj]
      field_simp
      ring
  have hrd : (d : ℝ) = ∑ i ∈ I, (s i : ℝ) * 2 ^ (p i) := by exact_mod_cast hd
  have ha (j : ℕ) : (d : ℝ) * 2 ^ j / 2 ^ m = ∑ i ∈ I, a i j := by
    rw [hrd, sum_mul, sum_div]
    apply sum_congr rfl
    intro i hi
    have hn : (2 : ℝ) ^ m = 2 ^ (p i) * 2 ^ (n i) := by rw [← pow_add]; congr 1; dsimp [n]; have := hp i hi; omega
    dsimp only [a]
    rw [hn]
    field_simp
  have hdist (j : ℕ) : distToInt ((d : ℝ) * 2 ^ j / 2 ^ m) ≤ ∑ i ∈ I, e i j := by
    refine (distToInt_le _ (∑ i ∈ I, z i j)).trans ?_
    rw [ha, Int.cast_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun i hi => he i hi j))
  refine (sum_le_sum fun j _ => hdist j).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ I, (2 : ℝ)⁻¹ ^ L := by
      apply sum_le_sum
      intro i hi
      exact digit_tail _ (n i) L fun j hj hj' => (mem_sdiff.mp hj).2 (hF i hi hj')
    _ = _ := by simp

private theorem sparse_half_of_pos {G : Type*} [Group G] [DecidableEq G] (a : G)
    (m d : ℕ) (F : Finset ℕ) (B : ℝ) (hd : 0 < d) (hdm : d < 2 ^ m)
    (ht : ∑ i ∈ range m \ F, distToInt ((d : ℝ) * 2 ^ i / 2 ^ m) ≤ B)
    (hpos : 0 < (shorCharFunc a (2 ^ m) d).re - Real.pi * B) :
    ∃ j ∈ F, distToInt ((d : ℝ) * 2 ^ j / 2 ^ m) = 1 / 2 := by
  obtain ⟨s, hs, hhalf⟩ := half_turn_level hd hdm
  obtain ⟨hs₁, hs₂⟩ := mem_Icc.mp hs
  rw [← reflected_phase d m s hs₂] at hhalf
  refine ⟨m - s, ?_, hhalf⟩
  by_contra hn
  have hj := single_le_sum (s := range m \ F) (f := fun j => distToInt ((d : ℝ) * 2 ^ j / 2 ^ m))
    (fun j _ => abs_nonneg _) (mem_sdiff.mpr ⟨mem_range.mpr (by omega), hn⟩)
  have hpi := Real.sin_lt (x := Real.pi / 2) (by positivity)
  rw [Real.sin_pi_div_two] at hpi
  have hγ := (Complex.re_le_norm _).trans (norm_shorCharFunc_le_one a (Q := 2 ^ m) (by positivity) hdm.le)
  rw [hhalf] at hj
  nlinarith [mul_le_mul_of_nonneg_left (hj.trans ht) Real.pi_pos.le]

/-- A signed sparse frequency gives a TV witness on any mask containing the
reflected blocks. The bound also permits repeated digit positions. -/
theorem sparse_multiple_tv_lower {G ι : Type*} [Group G] [DecidableEq G] (a : G)
    (I : Finset ι) (s : ι → ℤ) (p : ι → ℕ) (m d L : ℕ) (F : Finset ℕ)
    (hd₀ : 0 < d) (hdm : d < 2 ^ m) (hd : (d : ℤ) = ∑ i ∈ I, s i * 2 ^ (p i))
    (hs : ∀ i ∈ I, |s i| = 1) (hp : ∀ i ∈ I, p i < m) (hsub : F ⊆ range m)
    (hF : ∀ i ∈ I, digitBlock m L (p i) ⊆ F) :
    (1 / 2 : ℝ) * ((shorCharFunc a (2 ^ m) d).re - Real.pi * ((I.card : ℝ) * (2 : ℝ)⁻¹ ^ L)) ≤
      maskTV m (shorProb a (2 ^ m)) F := by
  have ht := sparse_tail I s p m d L F hd hs hp hF
  by_cases hpos : 0 < (shorCharFunc a (2 ^ m) d).re - Real.pi * ((I.card : ℝ) * (2 : ℝ)⁻¹ ^ L)
  · obtain ⟨j, hj, hhalf⟩ := sparse_half_of_pos a m d F _ hd₀ hdm ht hpos
    exact le_trans (by gcongr) (phase_projection_tv_lower a m d hsub hj hhalf)
  · apply le_trans _ (show 0 ≤ maskTV m (shorProb a (2 ^ m)) F by unfold maskTV; positivity)
    linarith


/-- The character on retained bits, with integral turns removed from each bit phase. -/
private noncomputable def retained (t : ℕ → ℝ) (F : Finset ℕ) (y : ℕ) : ℂ :=
  ∏ j ∈ F, if y.testBit j then phase (t j) else 1

private theorem retained_lower {G : Type*} [Group G] [DecidableEq G] (a : G)
    (m d : ℕ) {F : Finset ℕ} (hF : F ⊆ range m) :
    (shorCharFunc a (2 ^ m) d).re -
      Real.pi * ∑ j ∈ range m \ F, distToInt ((d : ℝ) * 2 ^ j / 2 ^ m) ≤
      ‖∑ y ∈ range (2 ^ m), (shorProb a (2 ^ m) y : ℂ) *
        retained (fun j => centeredFrac ((d : ℝ) * 2 ^ j / 2 ^ m)) F y‖ := by
  let t (j : ℕ) := centeredFrac ((d : ℝ) * 2 ^ j / 2 ^ m)
  let T := range m \ F
  let b := (∑ j ∈ T, t j) / 2
  let p := shorProb a (2 ^ m)
  let e := Real.pi * ∑ j ∈ T, |t j|
  have hpoint (y : ℕ) (hy : y < 2 ^ m) :
      ‖phase ((d : ℝ) * y / 2 ^ m) - phase b * retained t F y‖ ≤ e := by
    let v (j : ℕ) := if y.testBit j then t j else 0
    have hprod : retained t F y = phase (∑ j ∈ F, v j) := by
      rw [phase_sum]
      apply prod_congr rfl
      intro j _
      dsimp only [v]
      split <;> simp [phase]
    rw [phase_bits m d y hy, hprod, ← phase_add, phase_chord]
    change ‖phase ((∑ j ∈ range m, v j) - (b + ∑ j ∈ F, v j)) - 1‖ ≤ _
    rw [← sum_sdiff (f := v) hF, add_sub_add_right_eq_sub]
    have hh : (∑ j ∈ T, v j) - b = swing t T (bits T y) / 2 := by
      rw [swing_bits]
      dsimp only [b]
      rw [sum_div, sum_div, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      dsimp only [v]
      split <;> ring
    rw [hh]
    exact tail_chord t T _
  let Z := ∑ y ∈ range (2 ^ m), (p y : ℂ) * retained t F y
  have hgap : ‖shorCharFunc a (2 ^ m) d - phase b * Z‖ ≤ e := by
    unfold shorCharFunc
    dsimp only [Z]
    simp_rw [← grid_phase (2 ^ m) d]
    simp only [Nat.cast_pow, Nat.cast_ofNat, mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ y ∈ range (2 ^ m), p y * e := by
        apply sum_le_sum
        intro y hy
        change ‖(p y : ℂ) * _ - phase b * ((p y : ℂ) * _)‖ ≤ _
        rw [mul_left_comm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (shorProb_nonneg ..)]
        exact mul_le_mul_of_nonneg_left (hpoint y (mem_range.mp hy)) (shorProb_nonneg ..)
      _ = _ := by rw [← sum_mul, show ∑ y ∈ range (2 ^ m), p y = 1 from shorProb_sum_eq_one a (by positivity), one_mul]
  have hu := norm_le_norm_sub_add (shorCharFunc a (2 ^ m) d) (phase b * Z)
  rw [norm_mul, phase_norm, one_mul] at hu
  change _ - e ≤ ‖Z‖
  linarith [Complex.re_le_norm (shorCharFunc a (2 ^ m) d)]

private theorem retained_walsh_bound (m : ℕ) (p : ℕ → ℝ) (t : ℕ → ℝ) (F : Finset ℕ)
    {j : ℕ} (hj : j ∈ F) (hh : |t j| = 1 / 2) (B : ℝ) (hB : 0 ≤ B)
    (hmax : ∀ S ∈ F.powerset.erase ∅, |walshExpect m p S| ≤ B) :
    ‖∑ y ∈ range (2 ^ m), (p y : ℂ) * retained t F y‖ ≤
      Real.exp (Real.pi * ∑ i ∈ F, |t i|) * B := by
  -- Expand each one-bit character in the constant and parity basis.
  let c (i : ℕ) := (1 + phase (t i)) / 2
  let s (i : ℕ) := (1 - phase (t i)) / 2
  let coeff (S : Finset ℕ) := (∏ i ∈ S, s i) * ∏ i ∈ F \ S, c i
  let sign (i y : ℕ) : ℂ := if y.testBit i then -1 else 1
  have hsign (S : Finset ℕ) (y : ℕ) :
      ∏ i ∈ S, sign i y = ((-1 : ℝ) ^ (bits S y).card : ℝ) := by
    calc
      _ = ∏ _i ∈ bits S y, (-1 : ℂ) :=
        (prod_filter (fun i => y.testBit i = true) (fun _ => (-1 : ℂ))).symm
      _ = _ := by simp
  have he (y : ℕ) : retained t F y = ∑ S ∈ F.powerset, coeff S * ((-1 : ℝ) ^ (bits S y).card : ℝ) := by
    calc
      _ = ∏ i ∈ F, (s i * sign i y + c i) := by
        apply prod_congr rfl
        intro i _
        dsimp only [s, c, sign]
        split <;> ring
      _ = _ := by
        rw [prod_add]
        apply sum_congr rfl
        intro S _
        rw [prod_mul_distrib, hsign]
        dsimp only [coeff]
        ring
  have hid : ∑ y ∈ range (2 ^ m), (p y : ℂ) * retained t F y =
      ∑ S ∈ F.powerset, coeff S * (walshExpect m p S : ℂ) := by
    simp_rw [he, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    simp only [walshExpect, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  have hzero : coeff ∅ = 0 := by
    have hh₀ : c j = 0 := by simp [c, phase_half hh]
    simpa only [coeff, prod_empty, sdiff_empty, one_mul] using prod_eq_zero hj hh₀
  have hcoeff : ∑ S ∈ F.powerset, ‖coeff S‖ ≤ Real.exp (Real.pi * ∑ i ∈ F, |t i|) := by
    simp only [coeff, norm_mul, norm_prod, ← prod_add]
    calc
      _ ≤ ∏ i ∈ F, (1 + Real.pi * |t i|) := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro i _
        have h₁ := norm_add_le (1 : ℂ) (phase (t i))
        rw [norm_one, phase_norm] at h₁
        have h₂ := chord_le (t i)
        rw [norm_sub_rev] at h₂
        simp only [s, c, norm_div, Complex.norm_ofNat]
        linarith
      _ ≤ _ := by rw [mul_sum]; exact Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)
  rw [hid]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ S ∈ F.powerset, ‖coeff S‖ * B := by
      apply sum_le_sum
      intro S hS
      by_cases hs : S = ∅
      · simp [hs, hzero]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hmax S (mem_erase.mpr ⟨hs, hS⟩)) (norm_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hcoeff hB

/-- Some nonempty parity of the retained bits has bias at least the sparse
character signal times the reciprocal of its Walsh coefficient norm bound. -/
theorem sparse_multiple_walsh_exists {G ι : Type*} [Group G] [DecidableEq G] (a : G)
    (I : Finset ι) (s : ι → ℤ) (p : ι → ℕ) (m d L : ℕ) (F : Finset ℕ)
    (hd₀ : 0 < d) (hdm : d < 2 ^ m) (hL : 1 ≤ L) (hd : (d : ℤ) = ∑ i ∈ I, s i * 2 ^ (p i))
    (hs : ∀ i ∈ I, |s i| = 1) (hp : ∀ i ∈ I, p i < m) (hsub : F ⊆ range m)
    (hF : ∀ i ∈ I, digitBlock m L (p i) ⊆ F) :
    ∃ S ∈ F.powerset.erase ∅, ((shorCharFunc a (2 ^ m) d).re - Real.pi * ((I.card : ℝ) * (2 : ℝ)⁻¹ ^ L)) *
        Real.exp (-(Real.pi * (I.card : ℝ))) ≤ |walshExpect m (shorProb a (2 ^ m)) S| := by
  have hI : I.Nonempty := by
    by_contra! he
    simp [he] at hd
    omega
  obtain ⟨i, hi⟩ := hI
  have hmem : m - p i - 1 ∈ F := hF i hi (mem_Ico.mpr (by have := hp i hi; omega))
  have hne : (F.powerset.erase ∅).Nonempty :=
    ⟨{m - p i - 1}, mem_erase.mpr ⟨by simp, mem_powerset.mpr (singleton_subset_iff.mpr hmem)⟩⟩
  let P := shorProb a (2 ^ m)
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ (fun S => |walshExpect m P S|) hne
  refine ⟨S, hS, ?_⟩
  let B := (I.card : ℝ) * (2 : ℝ)⁻¹ ^ L
  by_cases hpos : 0 < (shorCharFunc a (2 ^ m) d).re - Real.pi * B
  · let t (j : ℕ) := centeredFrac ((d : ℝ) * 2 ^ j / 2 ^ m)
    have htail := sparse_tail I s p m d L F hd hs hp hF
    obtain ⟨j, hj, hhalf⟩ := sparse_half_of_pos a m d F B hd₀ hdm htail hpos
    have htotal := sparse_tail I s p m d 0 ∅ hd hs hp (by simp [digitBlock])
    simp only [sdiff_empty, pow_zero, mul_one] at htotal
    have hsum : ∑ k ∈ F, |t k| ≤ (I.card : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans htotal
    have hbound := retained_walsh_bound m P t F hj hhalf _ (abs_nonneg _) hmax
    have hstrong := retained_lower a m d hsub
    have hfinal : (shorCharFunc a (2 ^ m) d).re - Real.pi * B ≤
        Real.exp (Real.pi * I.card) * |walshExpect m P S| := calc
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left htail Real.pi_pos.le) _
      _ ≤ _ := hstrong
      _ ≤ _ := hbound
      _ ≤ _ := by gcongr
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm (|walshExpect m _ S|)]
    exact hfinal
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) (Real.exp_pos _).le).trans (abs_nonneg _)

/-! ## Occupancy and the deterministic mask construction -/

/-- Index of the equal arc of the circle containing a point. -/
private noncomputable def bucket (L : ℕ) (x : ℝ) : ℕ := ⌊L * Int.fract x⌋₊

private theorem bucket_lt {L : ℕ} (hL : 0 < L) (x : ℝ) : bucket L x < L := by
  apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))).mpr
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) (Nat.cast_pos.mpr hL : (0 : ℝ) < L)

private theorem bucket_close {L : ℕ} (hL : 0 < L) {x y : ℝ} (h : bucket L x = bucket L y) :
    distToInt (x - y) ≤ (L : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL
  have h₁ (z : ℝ) : (bucket L z : ℝ) ≤ L * Int.fract z :=
    Nat.floor_le (mul_nonneg hpos.le (Int.fract_nonneg _))
  have h₂ (z : ℝ) : (L : ℝ) * Int.fract z < bucket L z + 1 := Nat.lt_floor_add_one _
  refine (distToInt_le _ (⌊x⌋ - ⌊y⌋)).trans ?_
  rw [Int.cast_sub, show x - y - (↑⌊x⌋ - ↑⌊y⌋) = Int.fract x - Int.fract y by
    unfold Int.fract; ring, ← one_div, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_le]
  have hx₁ := h₁ x
  have hx₂ := h₂ x
  rw [h] at hx₁ hx₂
  constructor <;> nlinarith [h₁ y, h₂ y]

private theorem collision_count (H L : ℕ) (f : ℕ → ℕ) (hf : ∀ u ∈ range H, f u ∈ range L) :
    (H : ℝ) ^ 2 ≤ L * ∑ u ∈ range H, ∑ v ∈ range H, (if f u = f v then (1 : ℝ) else 0) := by
  let c (b : ℕ) := ((range H).filter (fun u => f u = b)).card
  have hc : ∑ b ∈ range L, c b = H := by
    dsimp only [c]
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr hf, card_range]
  have hc₂ : ∑ b ∈ range L, c b ^ 2 =
      ∑ u ∈ range H, ∑ v ∈ range H, (if f u = f v then 1 else 0) := by
    have hh := sum_fiberwise_of_maps_to hf (fun u => c (f u))
    calc
      _ = ∑ b ∈ range L, ∑ u ∈ (range H).filter (fun u => f u = b), c (f u) := by
        apply sum_congr rfl
        intro b _
        calc
          _ = ∑ _u ∈ (range H).filter (fun u => f u = b), c b := by simp [c, sq]
          _ = _ := sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]
      _ = _ := by rw [hh, sum_comm]; simp only [c, card_filter]
  have hcs := sum_mul_sq_le_sq_mul_sq (range L) (fun _ => 1) c
  simp only [one_mul, hc, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, hc₂] at hcs
  exact_mod_cast hcs

/-- Some nonzero multiplier places at least the indicated number of dyadic
levels within one arc width of an integer. -/
theorem exists_multiple_many_small_arcs (r n H L : ℕ) (_hn : 1 ≤ n) (hH : 2 ≤ H) (hL : 1 ≤ L) :
    ∃ h : ℕ, 1 ≤ h ∧ h < H ∧ (n : ℝ) * ((L : ℝ)⁻¹ - (H : ℝ)⁻¹) ≤
      (((Icc 1 n).filter (fun s => distToInt ((h : ℝ) * r / 2 ^ s) ≤ (L : ℝ)⁻¹)).card : ℝ) := by
  let A := (n : ℝ) * ((L : ℝ)⁻¹ - (H : ℝ)⁻¹)
  by_cases hA : A ≤ 0
  · exact ⟨1, by decide, by omega, hA.trans (Nat.cast_nonneg _)⟩
  have hpH : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hpL : (0 : ℝ) < L := by exact_mod_cast hL
  let b (s u : ℕ) := bucket L ((u : ℝ) * r / 2 ^ s)
  let c (s u v : ℕ) : ℝ := if b s u = b s v then 1 else 0
  let score (u v : ℕ) := ∑ s ∈ Icc 1 n, c s u v
  have hcol (s : ℕ) : (H : ℝ) ^ 2 / L ≤ ∑ u ∈ range H, ∑ v ∈ range H, c s u v := by
    rw [div_le_iff₀ hpL, mul_comm]
    exact collision_count H L (b s) (fun _ _ => mem_range.mpr (bucket_lt hL _))
  have hcard : (Icc 1 n).card = n := by simp
  have hlower : (n : ℝ) * ((H : ℝ) ^ 2 / L) ≤ ∑ u ∈ range H, ∑ v ∈ range H, score u v := by
    have hh := sum_le_sum (s := Icc 1 n) (fun s _ => hcol s)
    rw [sum_const, hcard, nsmul_eq_mul, sum_comm] at hh
    exact hh.trans_eq (sum_congr rfl fun u _ => sum_comm)
  by_contra! hno
  have hstrict (u v : ℕ) (hu : u < H) (huv : v < u) : score u v < A := by
    have hcomp : score u v ≤ (((Icc 1 n).filter
        (fun s => distToInt (((u - v : ℕ) : ℝ) * r / 2 ^ s) ≤ (L : ℝ)⁻¹)).card : ℝ) := by
      rw [card_filter, Nat.cast_sum]
      apply sum_le_sum
      intro s _
      dsimp only [c]
      split_ifs with he hsmall hsmall
      · norm_num
      · exfalso
        apply hsmall
        rw [Nat.cast_sub huv.le, sub_mul, sub_div]
        exact bucket_close hL he
      · norm_num
      · norm_num
    exact hcomp.trans_lt (hno (u - v) (by omega) (by omega))
  have hub (u v : ℕ) (hu : u < H) (hv : v < H) :
      score u v < A + (if u = v then n else 0 : ℝ) := by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [ite_eq_right huv.ne, add_zero]
      have hs : score u v = score v u := by
        apply sum_congr rfl
        intro s _
        simp only [c, eq_comm (a := b s u) (b := b s v)]
      exact hs.trans_lt (hstrict v u hv huv)
    · simp [score, c, hcard, lt_of_not_ge hA]
    · simpa [hvu.ne'] using hstrict u v hu hvu
  have hne : (range H).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have hupp := sum_lt_sum_of_nonempty hne fun u hu =>
    sum_lt_sum_of_nonempty hne fun v hv => hub u v (mem_range.mp hu) (mem_range.mp hv)
  have heq (u : ℕ) (hu : u ∈ range H) :
      (∑ v ∈ range H, (A + if u = v then (n : ℝ) else 0)) = H * A + n := by
    simp [sum_add_distrib, sum_ite_eq, hu]
  rw [sum_congr rfl heq, sum_const, card_range, nsmul_eq_mul] at hupp
  have hbad := hlower.trans_lt hupp
  dsimp only [A] at hbad
  field_simp [hpH.ne', hpL.ne'] at hbad
  nlinarith

private theorem prefix_tail (d m J : ℕ) (hJ : J ≤ m) :
    ∑ j ∈ range (m - J), distToInt ((d : ℝ) * 2 ^ j / 2 ^ m) ≤ (d : ℝ) / 2 ^ J := by
  calc
    _ ≤ ∑ j ∈ range (m - J), (d : ℝ) * 2 ^ j / 2 ^ m := by
      apply sum_le_sum
      intro j _
      simpa only [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) * 2 ^ j / 2 ^ m)]
        using distToInt_le ((d : ℝ) * 2 ^ j / 2 ^ m) 0
    _ ≤ (d : ℝ) * 2 ^ (m - J) / 2 ^ m := by rw [← sum_div, ← mul_sum]; gcongr; exact geom_prefix _
    _ = _ := reflected_phase d m J hJ

private theorem return_lower {G : Type*} [Group G] [DecidableEq G] (a : G)
    {Q d : ℕ} (hQ : 0 < Q) (hd : d ≤ Q) (hret : a ^ d = 1) :
    1 - (d : ℝ) / Q ≤ (shorCharFunc a Q d).re := by
  rw [shor_char_func_eq a hQ hd]
  have hpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR : ((((Q - d : ℕ) : ℂ) * (if a ^ d = 1 then 1 else 0) +
      (d : ℂ) * (if a ^ (Q - d) = 1 then 1 else 0)) / Q) =
      (((((Q : ℝ) - d) + d * (if a ^ (Q - d) = 1 then 1 else 0)) / Q : ℝ) : ℂ) := by
    split_ifs <;> simp_all [Nat.cast_sub hd]
  rw [hR, Complex.ofReal_re, le_div_iff₀ hpos]
  split_ifs <;> field_simp <;> linarith

private theorem large_power (b : ℕ) (hb : 16 ≤ b) : 64 * b ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih => rw [pow_succ]; omega

private theorem cube_scale (n : ℕ) (hn : 262144 ≤ n) :
    ∃ b : ℕ, 16 ≤ b ∧ 64 * b ^ 3 ≤ n ∧ (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 64 * (b : ℝ) ^ 2 := by
  let x := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hcube : x ^ 3 = n := by
    rw [show x ^ 3 = (n : ℝ) ^ ((1 / 3 : ℝ) * (3 : ℕ)) from
      (Real.rpow_mul_natCast (Nat.cast_nonneg n) _ 3).symm]
    norm_num
  have h64 : 64 ≤ x := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hx (by decide : (3 : ℕ) ≠ 0)
    rw [hcube] at hh
    exact (not_lt_of_ge (show (262144 : ℝ) ≤ n by exact_mod_cast hn)) (by linarith)
  let b := ⌊x / 4⌋₊
  have hb : 16 ≤ b := Nat.le_floor (by push_cast; linarith)
  have hlo := Nat.floor_le (by positivity : 0 ≤ x / 4)
  have hhi := Nat.lt_floor_add_one (x / 4)
  change (b : ℝ) ≤ x / 4 at hlo
  change x / 4 < b + 1 at hhi
  refine ⟨b, hb, ?_, ?_⟩
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * (b : ℝ)) (by linarith : 4 * (b : ℝ) ≤ x) 3
    rw [hcube] at hh
    exact_mod_cast (show (64 : ℝ) * b ^ 3 ≤ n by linarith)
  · have h₁ : x ≤ 8 * (b : ℝ) := by
      have : (16 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    have hh := pow_le_pow_left₀ hx h₁ 2
    rw [show (2 / 3 : ℝ) = (1 / 3 : ℝ) * (2 : ℕ) by norm_num, Real.rpow_mul_natCast (Nat.cast_nonneg _) _ 2]
    change x ^ 2 ≤ _
    linarith

/-- For every positive order of ceiling binary logarithm at least 262144, a
fixed mask saves at least one 128th of the two-thirds power of that logarithm
and has total variation distance at least one fifth. -/
theorem exists_mask_logOrder_sub_twoThirds {G : Type*} [Group G] [DecidableEq G] (a : G)
    {r n m : ℕ} (hr : r = orderOf a) (hrpos : 0 < r) (hn : n = Nat.clog 2 r)
    (hlarge : 262144 ≤ n) (hm : 2 * n ≤ m) :
    ∃ M ⊆ range m, (M.card : ℝ) ≤ (n : ℝ) - (n : ℝ) ^ ((2 : ℝ) / 3) / 128 ∧
      (1 / 5 : ℝ) ≤ maskTV m (shorProb a (2 ^ m)) M := by
  obtain ⟨b, hb, hcube, hsave⟩ := cube_scale n hlarge
  have hbR : (16 : ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0 : ℝ) < b := by linarith
  have hb₂ : b ^ 2 ≤ b ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hb₁ : b ≤ b ^ 2 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 2)
  -- With H = 64b and L = 32b, occupancy gives at least n/(64b) ≥ b² levels.
  -- Eight extra levels beyond n + b bound both the geometric tail and d/Q.
  let J := n + b + 8
  have hJ : J ≤ m := by dsimp [J]; omega
  obtain ⟨h, hh₁, hh₂, hgood⟩ := exists_multiple_many_small_arcs r n (64 * b) (32 * b)
    (by omega) (by omega) (by omega)
  let d := h * r
  let good := (Icc 1 n).filter (fun s => distToInt ((h : ℝ) * r / 2 ^ s) ≤ ((32 * b : ℕ) : ℝ)⁻¹)
  have hcards : b ^ 2 ≤ good.card := by
    change _ ≤ (good.card : ℝ) at hgood
    push_cast at hgood
    have h₁ : (64 : ℝ) * b ^ 3 ≤ n := by exact_mod_cast hcube
    have h₂ : (32 * (b : ℝ))⁻¹ - (64 * (b : ℝ))⁻¹ = (64 * (b : ℝ))⁻¹ := by field_simp; ring
    rw [h₂, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hgood
    exact_mod_cast (show (b : ℝ) ^ 2 ≤ good.card by
      by_contra! bad
      nlinarith [mul_lt_mul_of_pos_right bad (show 0 < 64 * (b : ℝ) by positivity)])
  -- Reflect the selected levels s into output positions m − s.
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hcards
  let A := Ico (m - J) m
  let E := S.image (fun s => m - s)
  let F := A \ E
  have hSm (s : ℕ) (hs : s ∈ S) := mem_Icc.mp (mem_filter.mp (hS hs)).1
  have hEA : E ⊆ A := by
    intro j hj
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hj
    obtain ⟨hs₁, hs₂⟩ := hSm s hs
    apply mem_Ico.mpr
    dsimp [J]
    omega
  have hAm : A ⊆ range m := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  have hEc : E.card = b ^ 2 := by
    rw [show E.card = S.card from card_image_of_injOn ?_, hSc]
    intro x hx y hy hxy
    have hx' := hSm x hx
    have hy' := hSm y hy
    change m - x = m - y at hxy
    omega
  have hFc : F.card = J - b ^ 2 := by rw [card_sdiff_of_subset hEA, hEc, Nat.card_Ico]; omega
  have hd : d < 2 ^ (n + b) := by
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (hh₂.trans_le (large_power b hb)) hrpos).trans_le
      (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (hn ▸ Nat.le_pow_clog (by decide) r))
  have hdm : 256 * d ≤ 2 ^ m := by
    have hpow : 2 ^ J = 256 * 2 ^ (n + b) := by dsimp [J]; rw [pow_add]; ring
    exact (by omega : 256 * d ≤ 2 ^ J).trans (Nat.pow_le_pow_right (by decide) hJ)
  obtain ⟨s, hs, hhalf⟩ := half_turn_level (d := d) (Nat.mul_pos hh₁ hrpos) hd
  have hsm : s ≤ m := by have := (mem_Icc.mp hs).2; omega
  have hdist (j : ℕ) (hj : j ∈ E) :
      distToInt ((d : ℝ) * 2 ^ j / 2 ^ m) ≤ ((32 * b : ℕ) : ℝ)⁻¹ := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
    rw [reflected_phase _ _ _ (by have := hSm u hu; omega)]
    simpa only [d, Nat.cast_mul] using (mem_filter.mp (hS hu)).2
  have hjh : distToInt ((d : ℝ) * 2 ^ (m - s) / 2 ^ m) = 1 / 2 := by
    rw [reflected_phase _ _ _ hsm, hhalf]
  have hjF : m - s ∈ F := by
    apply mem_sdiff.mpr
    constructor
    · have := mem_Icc.mp hs
      apply mem_Ico.mpr
      dsimp [J]
      omega
    · intro hj
      have hbad := hdist _ hj
      rw [hjh, ← one_div, le_div_iff₀ (by positivity)] at hbad
      push_cast at hbad
      linarith
  have hret : a ^ d = 1 := by simp [d, hr, mul_comm h, pow_mul, pow_orderOf_eq_one]
  have hγ := return_lower a (Q := 2 ^ m) (by positivity) (by omega : d ≤ 2 ^ m) hret
  have hdR : (d : ℝ) / 2 ^ m ≤ 1 / 256 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by simpa [mul_comm] using hdm : d * 256 ≤ 1 * 2 ^ m)
  have heq : range m \ (F ∪ E) = range (m - J) := by
    ext j
    simp only [F, A, mem_range, mem_sdiff, mem_union, mem_Ico]
    have hj := show j ∈ E → m - J ≤ j ∧ j < m from fun h => mem_Ico.mp (hEA h)
    by_cases hjE : j ∈ E
    · have := hj hjE
      simp [hjE]
      omega
    · simp [hjE]
      omega
  have htail := prefix_tail d m J hJ
  have hdJ : (d : ℝ) / 2 ^ J ≤ 1 / 256 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    have hpJ : (2 : ℕ) ^ J = 2 ^ (n + b) * 256 := by simp [J, pow_add]
    exact_mod_cast (show d * 256 ≤ 2 ^ J by rw [hpJ]; omega)
  have hdich := phase_dichotomy_tv_bound a m d (32 * b) ((sdiff_subset : F ⊆ A).trans hAm)
    (hEA.trans hAm) (disjoint_left.mpr fun _ hj => (mem_sdiff.mp hj).2) hjF hjh hdist
  rw [heq, hEc, Nat.cast_pow, Real.sqrt_sq (by positivity)] at hdich
  push_cast at hdich hγ
  have hnoise : Real.pi * b / (32 * b) = Real.pi / 32 := by field_simp
  rw [hnoise] at hdich
  have herror := mul_le_mul_of_nonneg_left (htail.trans hdJ) Real.pi_pos.le
  have hTV : 1 / 5 ≤ maskTV m (shorProb a (2 ^ m)) F ∨ 1 / 5 ≤ maskTV m (shorProb a (2 ^ m)) E := by
    by_contra! hbad
    obtain ⟨h₁, h₂⟩ := hbad
    dsimp only [F] at h₁
    linarith only [h₁, h₂, hγ, hdR, hdich, herror, readout_pi_lt_four]
  have hboundE : (E.card : ℝ) ≤ n - (n : ℝ) ^ ((2 : ℝ) / 3) / 128 := by
    rw [hEc, Nat.cast_pow]
    have hh : 64 * (b : ℝ) ^ 2 ≤ n := by exact_mod_cast (show 64 * b ^ 2 ≤ n by omega)
    linarith
  have hboundF : (F.card : ℝ) ≤ n - (n : ℝ) ^ ((2 : ℝ) / 3) / 128 := by
    rw [hFc, Nat.cast_sub (by dsimp [J]; omega)]
    dsimp only [J]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hbR) (by linarith : 0 ≤ (b : ℝ) + 14)]
  rcases hTV with h | h
  · exact ⟨F, sdiff_subset.trans hAm, hboundF, h⟩
  · exact ⟨E, hEA.trans hAm, hboundE, h⟩

/-! ## Parseval and the low-bit endpoint -/

private theorem parseval (Q : ℕ) (hQ : 0 < Q) (p : ℕ → ℝ) :
    ∑ y ∈ range Q, p y ^ 2 = (Q : ℝ)⁻¹ *
      ∑ d ∈ range Q, ‖∑ y ∈ range Q, (p y : ℂ) * phase ((d : ℝ) * y / Q)‖ ^ 2 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hz (d y : ℕ) : (z ^ d) ^ y = phase ((d : ℝ) * y / Q) := by
    unfold z phase
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hroot : IsPrimitiveRoot z Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have h := OddCycle.discrete_parseval hroot hQ (fun y => (p y : ℂ))
  simp_rw [hz] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_inv_mul] using h.symm

/-- Parseval for the full Shor readout with its unnormalized characteristic function. -/
theorem full_grid_parseval {G : Type*} [Group G] [DecidableEq G] (a : G) (m : ℕ) :
    ∑ y ∈ range (2 ^ m), shorProb a (2 ^ m) y ^ 2 = ((2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ d ∈ range (2 ^ m), ‖shorCharFunc a (2 ^ m) d‖ ^ 2 := by
  simpa only [grid_phase, shorCharFunc] using
    parseval (2 ^ m) (by positivity) (shorProb a (2 ^ m))

private theorem bits_mod (k y : ℕ) : bits (range k) (y % 2 ^ k) = bits (range k) y := by
  ext j
  simp [bits, Nat.testBit_mod_two_pow]

private theorem low_bits_inj (k : ℕ) : Set.InjOn (bits (range k)) (range (2 ^ k)) := by
  intro x hx y hy hxy
  have hh (z : ℕ) (hz : z < 2 ^ k) : ∑ i ∈ bits (range k) z, 2 ^ i = z := by
    rw [bits, sum_filter, binary_residue, Nat.mod_eq_of_lt hz]
  rw [← hh x (mem_range.mp hx), hxy, hh y (mem_range.mp hy)]

private theorem low_bits_image (k : ℕ) : (range (2 ^ k)).image (bits (range k)) = (range k).powerset := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨y, _, rfl⟩ := mem_image.mp hv
    exact mem_powerset.mpr (filter_subset _ _)
  · rw [card_image_of_injOn (low_bits_inj k), card_powerset, card_range, card_range]

private theorem residue_transfer (m k : ℕ) (p : ℕ → ℝ) (f : ℕ → ℂ) :
    ∑ z ∈ range (2 ^ k), (maskProb m p (range k) (bits (range k) z) : ℂ) * f z =
      ∑ y ∈ range (2 ^ m), (p y : ℂ) * f (y % 2 ^ k) := by
  simp only [maskProb, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have hy : y % 2 ^ k ∈ range (2 ^ k) := mem_range.mpr (Nat.mod_lt _ (by positivity))
  calc
    _ = ∑ z ∈ range (2 ^ k), (if y % 2 ^ k = z then (p y : ℂ) * f z else 0) := by
      apply sum_congr rfl
      intro z hz
      have hiff : bits (range k) y = bits (range k) z ↔ y % 2 ^ k = z := by
        rw [← bits_mod k y]
        exact (low_bits_inj k).eq_iff hy hz
      split_ifs <;> simp_all
    _ = _ := by rw [sum_ite_eq, ite_eq_left_iff.mpr (fun h => (h hy).elim)]

private theorem residue_spectrum {G : Type*} [Group G] [DecidableEq G] (a : G) (k b u : ℕ) :
    ∑ z ∈ range (2 ^ k), (maskProb (k + b) (shorProb a (2 ^ (k + b))) (range k) (bits (range k) z) : ℂ) *
        phase ((u : ℝ) * z / 2 ^ k) = shorCharFunc a (2 ^ (k + b)) (u * 2 ^ b) := by
  rw [residue_transfer]
  unfold shorCharFunc
  apply sum_congr rfl
  intro y _
  rw [← grid_phase]
  congr 1
  push_cast
  have h (x : ℕ) : (u : ℝ) * x / 2 ^ k + ((u * (y / 2 ^ k) : ℕ) : ℝ) =
      u * (x + 2 ^ k * ((y / 2 ^ k : ℕ) : ℝ)) / 2 ^ k := by
    push_cast
    field_simp
  have hy : (↑(y % 2 ^ k) : ℝ) + 2 ^ k * ((y / 2 ^ k : ℕ) : ℝ) = y := by exact_mod_cast Nat.mod_add_div y (2 ^ k)
  have hh := phase_add ((u : ℝ) * (y%2 ^ k : ℕ) / 2 ^ k) ((u * (y / 2 ^ k) : ℕ) : ℝ)
  rw [h, hy, show phase ((u * (y / 2 ^ k) : ℕ) : ℝ) = 1 by exact_mod_cast phase_int (u * (y / 2 ^ k) : ℕ),
    mul_one] at hh
  rw [← hh]
  congr 1
  rw [pow_add]
  field_simp

private theorem endpoint_spectrum {G : Type*} [Group G] [DecidableEq G] (a : G)
    {r k b u : ℕ} (hr : r = orderOf a) (ho : Odd r) (hlo : 2 ^ k < 2 * r) (hhi : r < 2 ^ k)
    (hu : u < 2 ^ k) :
    ‖shorCharFunc a (2 ^ (k + b)) (u * 2 ^ b)‖ ^ 2 =
      (if u = 0 then (1 : ℝ) else 0) +
      (if u = r then (1 - (r : ℝ) / 2 ^ k) ^ 2 else 0) +
      (if u = 2 ^ k - r then (1 - (r : ℝ) / 2 ^ k) ^ 2 else 0) := by
  let M := 2 ^ k
  let B := 2 ^ b
  have hpow : 2 ^ (k + b) = M * B := pow_add ..
  have hB : 0 < B := pow_pos (by decide) _
  have hM : 0 < M := pow_pos (by decide) _
  change u < M at hu
  change r < M at hhi
  change M < 2 * r at hlo
  have hc : r.Coprime B := (Nat.coprime_two_right.mpr ho).pow_right b
  have hret (z : ℕ) : a ^ (z * B) = 1 ↔ r ∣ z := by rw [← orderOf_dvd_iff_pow_eq_one, ← hr, hc.dvd_mul_right]
  have hdiv (z : ℕ) (hz : z < 2 * r) : r ∣ z ↔ z = 0 ∨ z = r := by
    constructor
    · intro h
      exact or_iff_not_imp_left.mpr fun hn => Nat.eq_of_dvd_of_lt_two_mul hn h hz
    · rintro (rfl|rfl) <;> simp
  have hsub : M * B - u * B = (M - u) * B := (Nat.sub_mul ..).symm
  have hf : (a ^ ((M - u) * B) = 1) ↔ u = M - r := by
    rw [hret, hdiv _ (by omega)]
    omega
  rw [hpow, shor_char_func_eq a (Nat.mul_pos hM hB) (Nat.mul_le_mul_right _ hu.le)]
  change ‖((↑(M * B - u * B) : ℂ) * (if a ^ (u * B) = 1 then 1 else 0) +
    ↑(u * B) * (if a ^ (M * B - u * B) = 1 then 1 else 0)) / ↑(M * B)‖ ^ 2 = _
  simp only [hsub, hf, hret, hdiv u (by omega), Nat.cast_mul, Nat.cast_sub hu.le]
  change _ = (if u = 0 then 1 else 0) + (if u = r then _ else 0) + (if u = M - r then _ else 0)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hB' : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hrR : 0 ≤ 1 - (r : ℝ) / M := by rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hhi.le
  have hz : ((M : ℂ) - r) * B / (M * B) = ((1 - (r : ℝ) / M : ℝ) : ℂ) := by push_cast; field_simp
  have hz' : ‖((M : ℂ) - r) * B / (M * B)‖ = 1 - (r : ℝ) / M := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrR]
  have hreal : ((M : ℝ)) = 2 ^ k := by simp [M]
  by_cases h₀ : u = 0
  · subst u
    simp [show 0 ≠ r by omega, show 0 ≠ M - r by omega, hM', hB']
  · by_cases h₁ : u = r
    · subst u
      simpa [h₀, show r ≠ M - r by omega, hreal] using congrArg (· ^ 2) hz'
    · by_cases h₂ : u = M - r
      · subst u
        simpa [h₀, h₁, Nat.cast_sub hhi.le, hreal] using congrArg (· ^ 2) hz'
      · simp [h₀, h₁, h₂]

/-- At the half-density endpoint the low bits see exactly two distinct nonzero
return frequencies, each of amplitude one minus the order divided by the grid size. -/
theorem low_bits_chiSq_endpoint {G : Type*} [Group G] [DecidableEq G] (a : G)
    {r k m : ℕ} (hr : r = orderOf a) (ho : Odd r) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hlo : 2 ^ (k - 1) < r) (hhi : r < 2 ^ k) :
    maskChiSq m (shorProb a (2 ^ m)) (range k) = 2 * (1 - (r : ℝ) / 2 ^ k) ^ 2 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hkm
  let p := shorProb a (2 ^ (k + b))
  let w (z : ℕ) := maskProb (k + b) p (range k) (bits (range k) z)
  let M := (2 : ℝ) ^ k
  have hM : 0 < M := by dsimp [M]; positivity
  have hcard : ((2 ^ k : ℕ) : ℝ) = M := by simp [M]
  have hw : ∑ z ∈ range (2 ^ k), w z = 1 := by
    have hh := residue_transfer (k + b) k p (fun _ => 1)
    simp only [mul_one, ← Complex.ofReal_sum, shorProb_sum_eq_one a (by positivity : 0 < 2 ^ (k + b)), p] at hh
    exact_mod_cast hh
  -- The projected frequencies lift to u·2^b on the full grid.
  have h₁ := parseval (2 ^ k) (by positivity) w
  have hlt : 2 ^ k < 2 * r := by
    have he : 2 ^ k = 2 ^ (k - 1) * 2 := by nth_rw 1 [show k = k - 1 + 1 by omega]; rw [pow_succ]
    omega
  have hspec (u : ℕ) (hu : u ∈ range (2 ^ k)) :=
    endpoint_spectrum (b := b) a hr ho hlt hhi (mem_range.mp hu)
  change (∑ z ∈ _, w z ^ 2) = _ at h₁
  dsimp only [w, p] at h₁
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h₁
  simp_rw [residue_spectrum] at h₁
  rw [sum_congr rfl hspec, sum_add_distrib, sum_add_distrib] at h₁
  have hr₀ : 0 < r := by omega
  simp only [sum_ite_eq', mem_range, show 0 < 2 ^ k by positivity, hhi, show 2 ^ k - r < 2 ^ k by omega,
    ↓reduceIte] at h₁
  rw [maskChiSq, card_range, ← low_bits_image, sum_image (low_bits_inj k)]
  change M * (∑ z ∈ range (2 ^ k), (w z - (2 : ℝ)⁻¹ ^ k) ^ 2) = _
  rw [inv_pow]
  have hexp (z : ℕ) : (w z - M⁻¹) ^ 2 = w z ^ 2 - w z * (2 * M⁻¹) + (M⁻¹) ^ 2 := by ring
  change M * (∑ z ∈ range (2 ^ k), (w z - M⁻¹) ^ 2) = _
  simp_rw [hexp]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hw, sum_const, card_range, nsmul_eq_mul, hcard]
  change (∑ z ∈ _, w z ^ 2) = _ at h₁
  rw [h₁]
  field_simp
  ring

/-! ## The Fourier cost of approximating a half interval -/

/-- Indicator of the lower half of the discrete grid. -/
def stepFn (M x : ℕ) : ℂ := if x < M / 2 then 1 else 0

/-- Normalized discrete Fourier coefficient, with negative sign in the exponential. -/
noncomputable def dftCoeff (M : ℕ) (g : ℕ → ℂ) (h : ℕ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ x ∈ range M, g x * phase (-(h : ℝ) * x / M)

private theorem dft_stability (M h : ℕ) (g f : ℕ → ℂ) :
    ‖dftCoeff M g h - dftCoeff M f h‖ ≤ (M : ℝ)⁻¹ * ∑ x ∈ range M, ‖g x - f x‖ := by
  rw [dftCoeff, dftCoeff, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans_eq ?_
  apply sum_congr rfl
  intro x _
  rw [← sub_mul, norm_mul, phase_norm, mul_one]

private theorem phase_nat_mul (x : ℝ) (n : ℕ) : phase (x * n) = phase x ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem step_odd (M h q : ℕ) (hM : 0 < M) (he : Even M) (ho : Odd h)
    (hq : 0 < q) (hd : distToInt (-(h : ℝ) / M) ≤ (q : ℝ) / M) :
    (Real.pi * q)⁻¹ ≤ ‖dftCoeff M (stepFn M) h‖ := by
  let z := phase (-(h : ℝ) / M)
  let N := M / 2
  have hhalf : N + N = M := by obtain ⟨u, hu⟩ := he; dsimp [N]; omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (N : ℝ) + (N : ℝ) = M := by exact_mod_cast hhalf
  have hp (x : ℕ) : phase (-(h : ℝ) * x / M) = z ^ x := by
    rw [← phase_nat_mul]
    congr 1
    ring
  have hsum : ∑ x ∈ range M, stepFn M x * phase (-(h : ℝ) * x / M) = ∑ x ∈ range N, z ^ x := by
    simp_rw [hp]
    nth_rw 1 [← hhalf]
    rw [sum_range_add]
    simp only [stepFn]
    have h₁ : ∀ x ∈ range N, (if x < M / 2 then (1 : ℂ) else 0) * z ^ x = z ^ x := by
      intro x hx
      simp [show x < M / 2 from mem_range.mp hx]
    rw [sum_congr rfl h₁]
    simp [show M / 2 = N from rfl]
  obtain ⟨k, hk⟩ := ho
  have hpow : z ^ N = -1 := by
    rw [← phase_nat_mul, show -(h : ℝ) / M * N = ((-(k : ℤ) : ℤ) : ℝ) + -(1 / 2) by
      push_cast; field_simp; rw [hk]; push_cast; nlinarith]
    rw [phase_add, phase_int, one_mul]
    apply phase_half
    norm_num
  have hgeom := congrArg norm (geom_sum_mul z N)
  simp only [norm_mul, hpow] at hgeom
  norm_num at hgeom
  have hz : ‖z - 1‖ ≤ 2 * Real.pi * ((q : ℝ) / M) :=
    (norm_phase_sub_one_le _).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [dftCoeff, hsum, norm_mul, norm_inv, Complex.norm_natCast]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← one_div, div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hz (norm_nonneg (∑ x ∈ range N, z ^ x))
  rw [hgeom] at hh
  linarith only [show 2 ≤ 2 * ((M : ℝ)⁻¹ * ‖∑ x ∈ range N, z ^ x‖ * (Real.pi * q)) by
    convert hh using 1; ring]

/-- Every pair of opposite odd frequencies contributes to the Fourier norm of
an approximation to the half-interval step, up to two copies of the mean error. -/
theorem step_approx_fourier_l1_lower (t : ℕ) (ht : 1 ≤ t) (g : ℕ → ℂ) (ε : ℝ)
    (herr : ((2 ^ t : ℕ) : ℝ)⁻¹ * ∑ x ∈ range (2 ^ t), ‖g x - stepFn (2 ^ t) x‖ ≤ ε)
    (K : ℕ) (hK : 2 * K ≤ 2 ^ t / 2) :
    (2 / Real.pi) * (∑ j ∈ range K, ((2 * j + 1 : ℕ) : ℝ)⁻¹) - 2 * K * ε ≤
      ∑ h ∈ range (2 ^ t), ‖dftCoeff (2 ^ t) g h‖ := by
  let M := 2 ^ t
  let q (j : ℕ) := 2 * j + 1
  let lo := (range K).image q
  let hi := (range K).image (fun j => M - q j)
  have hM : 0 < M := pow_pos (by decide) _
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hK' : 2 * K ≤ M / 2 := hK
  have he : Even M := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
  have hq (j : ℕ) (hj : j ∈ range K) : 0 < q j ∧ q j < M / 2 := by
    dsimp [q]; have := mem_range.mp hj; omega
  have hn (h : ℕ) : ‖dftCoeff M (stepFn M) h‖ ≤ ‖dftCoeff M g h‖ + ε := by
    have hh := (dft_stability M h g (stepFn M)).trans herr
    rw [norm_sub_rev] at hh
    linarith [norm_le_norm_sub_add (dftCoeff M (stepFn M) h) (dftCoeff M g h)]
  have hp (j : ℕ) (hj : j ∈ range K) :
      (2 / Real.pi) * ((q j : ℕ) : ℝ)⁻¹ - 2 * ε ≤
        ‖dftCoeff M g (q j)‖ + ‖dftCoeff M g (M - q j)‖ := by
    obtain ⟨hq₁, hq₂⟩ := hq j hj
    have hlt : q j ≤ M := by omega
    have ho : Odd (q j) := ⟨j, rfl⟩
    have h₁ := step_odd M (q j) (q j) hM he ho hq₁ (by
      simpa [abs_div] using distToInt_le (-((q j : ℕ) : ℝ) / M) 0)
    have h₂ := step_odd M (M - q j) (q j) hM he ((Nat.odd_sub' hlt).mpr ⟨fun _ => he, fun _ => ho⟩)
      hq₁ (by
        refine (distToInt_le _ (-1)).trans_eq ?_
        rw [Nat.cast_sub hlt]
        push_cast
        rw [show -((M : ℝ) - q j) / M - -1 = (q j : ℝ) / M by field_simp; ring, abs_of_nonneg (by positivity)])
    rw [mul_inv_rev] at h₁ h₂
    rw [div_eq_mul_inv]
    linarith [hn (q j), hn (M - q j)]
  have hdis : Disjoint lo hi := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, heq⟩ := mem_image.mp hv
    have := hq i hi
    have := hq j hj
    omega
  have hsub : lo ∪ hi ⊆ range M := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have := hq i hi
      exact mem_range.mpr (by omega)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have := hq i hi
      exact mem_range.mpr (by omega)
  have hh := sum_le_sum hp
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, sum_add_distrib] at hh
  have hlow : Set.InjOn q (range K) := by intro i _ j _ heq; dsimp [q] at heq; omega
  have hhigh : Set.InjOn (fun j => M - q j) (range K) := by
    intro i hi j hj heq
    apply hlow hi hj
    have := hq i hi
    have := hq j hj
    dsimp only at heq
    omega
  rw [← sum_image (f := fun h => ‖dftCoeff M g h‖) hlow,
    ← sum_image (f := fun h => ‖dftCoeff M g h‖) hhigh, ← sum_union hdis] at hh
  refine le_trans ?_ (hh.trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)))
  dsimp only [q]
  apply le_of_eq
  ring

private theorem odd_log_sum (K : ℕ) :
    Real.log (2 * (K : ℝ) + 1) ≤ 2 * ∑ j ∈ range K, ((2 * j + 1 : ℕ) : ℝ)⁻¹ := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hp : 0 < 2 * (k : ℝ) + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 2 * ((k : ℝ) + 1) + 1) hp)
    rw [Real.log_div (by positivity) hp.ne'] at h
    have he : (2 * ((k : ℝ) + 1) + 1) / (2 * k + 1) - 1 = 2 * (2 * (k : ℝ) + 1)⁻¹ := by field_simp; ring
    rw [he] at h
    push_cast at ih ⊢
    linarith

/-- The odd harmonic sum yields the logarithmic smoothing barrier with explicit constants. -/
theorem step_approx_fourier_log_lower (t : ℕ) (ht : 1 ≤ t) (g : ℕ → ℂ) (ε : ℝ)
    (herr : ((2 ^ t : ℕ) : ℝ)⁻¹ * ∑ x ∈ range (2 ^ t), ‖g x - stepFn (2 ^ t) x‖ ≤ ε)
    (K : ℕ) (hK : 2 * K ≤ 2 ^ t / 2) :
    Real.log (2 * (K : ℝ) + 1) / Real.pi - 2 * K * ε ≤ ∑ h ∈ range (2 ^ t), ‖dftCoeff (2 ^ t) g h‖ := by
  apply le_trans _ (step_approx_fourier_l1_lower t ht g ε herr K hK)
  apply sub_le_sub_right
  rw [div_le_iff₀ Real.pi_pos]
  convert odd_log_sum K using 1
  field_simp

/-- Choosing the smaller of the grid cutoff and the accuracy cutoff gives a
uniform logarithmic lower bound. The additive constant is independent of both. -/
theorem step_approx_fourier_log_min_lower (t : ℕ) (ht : 1 ≤ t) (g : ℕ → ℂ)
    (ε : ℝ) (hε : 0 < ε)
    (herr : ((2 ^ t : ℕ) : ℝ)⁻¹ * ∑ x ∈ range (2 ^ t), ‖g x - stepFn (2 ^ t) x‖ ≤ ε) :
    Real.log (min ((2 ^ t : ℕ) : ℝ) ε⁻¹) / Real.pi - (Real.log 8 + 1) / Real.pi ≤
      ∑ h ∈ range (2 ^ t), ‖dftCoeff (2 ^ t) g h‖ := by
  let M := 2 ^ t
  let x := (2 * Real.pi * ε)⁻¹
  let K := min (M / 4) ⌊x⌋₊
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hkM : K ≤ M / 4 := min_le_left ..
  have hkx : (K : ℝ) ≤ x := (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le hx)
  have hK : 2 * K ≤ M / 2 := by omega
  have hfirst := step_approx_fourier_log_lower t ht g ε herr K hK
  have hcost : 2 * (K : ℝ) * ε ≤ 1 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    change _ ≤ (2 * Real.pi * ε)⁻¹ at hkx
    rw [← one_div, le_div_iff₀ (by positivity)] at hkx
    linarith
  have hmin : min (M : ℝ) ε⁻¹ ≤ 8 * (2 * (K : ℝ) + 1) := by
    rcases le_total (M / 4) ⌊x⌋₊ with h | h
    · have h' : K = M / 4 := min_eq_left h
      have hgrid : M ≤ 8 * (2 * K + 1) := by omega
      exact (min_le_left ..).trans (by exact_mod_cast hgrid)
    · have h' : K = ⌊x⌋₊ := min_eq_right h
      have hf := Nat.lt_floor_add_one x
      rw [← h'] at hf
      change (2 * Real.pi * ε)⁻¹ < _ at hf
      rw [← one_div, div_lt_iff₀ (by positivity)] at hf
      refine (min_le_right ..).trans ?_
      rw [← one_div, div_le_iff₀ hε]
      have hp := mul_lt_mul_of_pos_left readout_pi_lt_four (by positivity : 0 < ((K : ℝ) + 1) * 2 * ε)
      nlinarith only [hp, hf, mul_nonneg (Nat.cast_nonneg K) hε.le]
  have hlog := Real.log_le_log (lt_min (by dsimp [M]; positivity) (inv_pos.mpr hε)) hmin
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  have hlog' := div_le_div_of_nonneg_right hlog Real.pi_pos.le
  change Real.log (min (M : ℝ) ε⁻¹) / Real.pi - _ ≤ _
  rw [add_div] at hlog'
  rw [add_div]
  linarith

#print axioms distToInt_le_half
#print axioms distToInt_le
#print axioms norm_phase_sub_one_le
#print axioms norm_phase_sub_le
#print axioms tv_duality_bound
#print axioms maskProb_eq_cylinder
#print axioms phase_projection_tv_lower
#print axioms digitBlock_union_card_le
#print axioms sparse_multiple_tv_lower
#print axioms sparse_multiple_walsh_exists
#print axioms exists_multiple_many_small_arcs
#print axioms phase_dichotomy_tv_bound
#print axioms exists_mask_logOrder_sub_twoThirds
#print axioms full_grid_parseval
#print axioms low_bits_chiSq_endpoint
#print axioms step_approx_fourier_l1_lower
#print axioms step_approx_fourier_log_lower
#print axioms step_approx_fourier_log_min_lower

end ShorResearch.ReadoutLowerBounds
