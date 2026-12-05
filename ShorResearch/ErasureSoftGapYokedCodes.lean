import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Erasure-contracted complementary gaps for yoked codes

H76 compares the unflagged recovery costs of two binary labels on each patch.
Summing over the patches where the decoder and the true word disagree gives the
product-distance bound, including ties. For a static parity check, the parity of
the number of disagreements also determines the cost of the repeated check reads.

For a calibrated score distribution, thresholding partitions the probability mass
and bounds the remaining silent loss. Two rational calculations certify the layout
footprints and compare the reported memory bounds plus frozen-read errors with the
full-period storage budgets.
-/

namespace ShorResearch.ErasureSoftGapYokedCodes

open Finset

variable {m : ℕ}

/-- Each patch where the labels disagree contributes its inner distance. Patches
where the labels agree contribute the same recovery cost on both sides. -/
private theorem disagreement_cost_bound
    (a t : Fin m → Bool) (M : Fin m → Bool → ℕ) (e p : Fin m → ℕ) (d : ℕ)
    (good : ∀ i, M i (t i) ≤ p i)
    (bad : ∀ i, d ≤ M i (!(t i)) + p i + e i) :
    (univ.filter (fun i => a i ≠ t i)).card * d + (∑ i, M i (t i)) ≤
      (∑ i, M i (a i)) + ∑ i, if a i ≠ t i then e i + 2 * p i else 0 := by
  rw [show (univ.filter (fun i => a i ≠ t i)).card * d =
      ∑ i : Fin m, if a i ≠ t i then d else 0 by simp [sum_ite]]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hgood := good i
  have hbad := bad i
  cases ha : a i <;> cases ht : t i <;> simp_all <;> omega

/-- The erasure–Pauli weight on the disagreement set is bounded by the total weight. -/
private theorem disagreement_weight_le_total (a t : Fin m → Bool) (e p : Fin m → ℕ) :
    (∑ i, if a i ≠ t i then e i + 2 * p i else 0) ≤ (∑ i, e i) + 2 * ∑ i, p i := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by split <;> omega

/-- If a minimum-cost feasible word differs from the true word, the total number of
erasures plus twice the number of unflagged Pauli errors is at least the outer
separation `D` times the inner distance `d`. This includes tied minima. -/
theorem erasure_soft_gap_concatenated_distance
    (C : Set (Fin m → Bool)) (a t : Fin m → Bool) (M : Fin m → Bool → ℕ)
    (e p : Fin m → ℕ) (D d : ℕ) (ha : a ∈ C) (ht : t ∈ C)
    (sep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ (univ.filter (fun i => x i ≠ y i)).card)
    (good : ∀ i, M i (t i) ≤ p i)
    (bad : ∀ i, d ≤ M i (!(t i)) + p i + e i)
    (opt : ∀ y ∈ C, ∑ i, M i (a i) ≤ ∑ i, M i (y i))
    (hne : a ≠ t) : D * d ≤ (∑ i, e i) + 2 * ∑ i, p i := by
  have hcost := disagreement_cost_bound a t M e p d good bad
  have hopt := opt t ht
  have hdist := Nat.mul_le_mul_right d (sep a ha t ht hne)
  have hweight := disagreement_weight_le_total a t e p
  omega

/-- The unflagged cost of a word equals the hard-decision cost plus the sum of the
complementary gaps at the flipped patches. A tie contributes zero to the sum. -/
theorem erasure_soft_gap_eq_cost (M : Fin m → Bool → ℕ) (b x : Fin m → Bool)
    (hb : ∀ i, M i (b i) ≤ M i (!(b i))) :
    (∑ i, M i (x i)) = (∑ i, M i (b i)) +
      ∑ i, if x i = b i then 0 else
        max (M i true) (M i false) - min (M i true) (M i false) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hmin := hb i
  cases hb' : b i <;> cases hx : x i <;> simp_all

/-- Mass of the observations whose absolute score is at most the flag threshold `z`. -/
noncomputable def scoreFlagMass (μ g : Fin m → ℝ) (z : ℝ) : ℝ :=
  ∑ i, if |g i| ≤ z then μ i else 0

/-- Total loss on observations whose absolute score exceeds `z`, weighted by their mass. -/
noncomputable def scoreAcceptedLoss (μ g loss : Fin m → ℝ) (z : ℝ) : ℝ :=
  ∑ i, if |g i| ≤ z then 0 else μ i * loss i

/-- Flagged and accepted mass sum to one. Under posterior calibration, the accepted
loss is at most the accepted mass divided by `1 + Real.exp z`. Raising the threshold
increases flagged mass and decreases accepted loss, both weakly. -/
theorem flagged_yoke_threshold_tradeoff (μ g loss : Fin m → ℝ) (z : ℝ)
    (hn : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hl : ∀ i, 0 ≤ loss i)
    (cal : ∀ i, loss i ≤ 1 / (1 + Real.exp |g i|)) :
    scoreFlagMass μ g z + scoreAcceptedLoss μ g (fun _ => 1) z = 1 ∧
      scoreAcceptedLoss μ g loss z ≤ (1 - scoreFlagMass μ g z) / (1 + Real.exp z) ∧
      Monotone (scoreFlagMass μ g) ∧ Antitone (scoreAcceptedLoss μ g loss) := by
  have part : scoreFlagMass μ g z + scoreAcceptedLoss μ g (fun _ => 1) z = 1 := by
    rw [scoreFlagMass, scoreAcceptedLoss, ← sum_add_distrib, ← hs]
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  refine ⟨part, ?_, ?_, ?_⟩
  · rw [show 1 - scoreFlagMass μ g z = scoreAcceptedLoss μ g (fun _ => 1) z by linarith,
        scoreAcceptedLoss, scoreAcceptedLoss, sum_div]
    apply sum_le_sum
    intro i _
    split_ifs with h
    · simp
    · rw [mul_one, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (hn i)
      apply (cal i).trans
      simpa [one_div] using one_div_le_one_div_of_le
        (show 0 < 1 + Real.exp z by positivity)
        (add_le_add_right (Real.exp_le_exp.mpr (le_of_not_ge h)) 1)
  · intro x y h
    apply sum_le_sum
    intro i _
    split_ifs <;> first | positivity | linarith [hn i]
  · intro x y h
    apply sum_le_sum
    intro i _
    split_ifs <;> first | positivity | linarith [mul_nonneg (hn i) (hl i)]

/-- For a static parity read `r` times, a single changed patch reverses all predicted
reads, while two changed patches already contribute distance `2 * d`. If a changed
word costs at most the true word, the combined error weight reaches the smaller
separation, counting each of the `j` wrong reads with weight `2 * w`. -/
theorem noisy_yoke_erasure_pauli_distance
    (a t : Fin m → Bool) (M : Fin m → Bool → ℕ) (e p : Fin m → ℕ) (d r w j : ℕ)
    (good : ∀ i, M i (t i) ≤ p i)
    (bad : ∀ i, d ≤ M i (!(t i)) + p i + e i) (hj : j ≤ r)
    (k : ℕ) (hk : k = (univ.filter (fun i => a i ≠ t i)).card) (changed : 0 < k)
    (opt : (∑ i, M i (a i)) + (if k % 2 = 1 then r - j else j) * w ≤
      (∑ i, M i (t i)) + j * w) :
    min (2 * d) (d + r * w) ≤ (∑ i, e i) + 2 * (∑ i, p i) + 2 * (j * w) := by
  have hcost := disagreement_cost_bound a t M e p d good bad
  rw [← hk] at hcost
  have hweight := disagreement_weight_le_total a t e p
  by_cases one : k = 1
  · rw [one, one_mul] at hcost
    rw [one, ite_eq_left (by decide : 1 % 2 = 1)] at opt
    have hreads : (r - j) * w + j * w = r * w := by rw [← Nat.add_mul, Nat.sub_add_cancel hj]
    have hmin := min_le_right (2 * d) (d + r * w)
    omega
  · have hdist := Nat.mul_le_mul_right d (show 2 ≤ k by omega)
    have hmin := min_le_left (2 * d) (d + r * w)
    omega

/-- At hot distance 11 and cold distance 5, the 257 hot and compute tiles plus
38 complete 9×9 blocks for `[[64,34,4]]` or seven complete 17×17 blocks for
`[[256,194,4]]` give the stated site counts. The block squares include the
corridors, and each site uses two bare rails. -/
theorem erasure_yoked_rsa2048_footprint :
    let small : ℚ := 257 * 2 * 12 ^ 2 + 38 * 9 ^ 2 * 2 * 6 ^ 2
    let large : ℚ := 257 * 2 * 12 ^ 2 + 7 * 17 ^ 2 * 2 * 6 ^ 2
    small = 295632 ∧ small < 300000 ∧ 500000 < 2 * small ∧
      large = 219672 ∧ large < 250000 ∧ 2 * large < 500000 := by
  norm_num

/-- Add the outward-rounded memory bound to the read-error bound for each block.
With nine independent frozen reads of error probability `q = 1/1000`, the majority
error probability `v` is the binomial tail from five through nine errors. Counting
32 checks for `[[64,34,4]]` and 64 for `[[256,194,4]]` keeps the respective totals
below their budgets at 1020 and 2020 rounds. -/
theorem erasure_yoked_static_budget_pass :
    let q : ℚ := 1 / 1000
    let v := 126 * q ^ 5 * (1 - q) ^ 4 + 84 * q ^ 6 * (1 - q) ^ 3 +
      36 * q ^ 7 * (1 - q) ^ 2 + 9 * q ^ 8 * (1 - q) + q ^ 9
    (1192 / 10 ^ 15 : ℚ) + 32 * v < 34 * 1020 / 10 ^ 15 ∧
      (3375 / 10 ^ 13 : ℚ) + 64 * v < 194 * 2020 / 10 ^ 15 := by
  norm_num

end ShorResearch.ErasureSoftGapYokedCodes
