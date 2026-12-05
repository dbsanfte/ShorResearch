import Mathlib.Tactic

/-!
# Erasure correction and BCH memory layouts for RSA-2048

H79 combines an outer support of minimum size `D` with inner patches of minimum
weight `d`. The resulting product distance gives the erasure and Pauli error
thresholds for the distance-three layouts.

The memory certificates compare H79's outward-rounded inputs and MacWilliams
enumerator envelopes with the per-block budgets. The layout certificates count
sites and bare rails for the specified cold blocks and hot patch allocations.
-/

namespace ShorResearch.ErasureBchSub100kRsaLayouts

open Finset

/-- If the smallest outer support has size `D` and each inner weight set has
least element `d`, the least total weight of an independent lift is `D * d`. -/
theorem lifted_product_min_weight {ι : Type*} (L : Set (Finset ι)) (W : ι → Set ℕ)
    {D d : ℕ} (outer : IsLeast (Finset.card '' L) D)
    (inner : ∀ i, IsLeast (W i) d) :
    IsLeast {v : ℕ | ∃ s ∈ L, ∃ w : ι → ℕ,
      (∀ i ∈ s, w i ∈ W i) ∧ v = ∑ i ∈ s, w i} (D * d) := by
  obtain ⟨s, hs, hcard⟩ := outer.1
  constructor
  · refine ⟨s, hs, fun _ => d, fun i _ => (inner i).1, ?_⟩
    simp [hcard]
  · rintro v ⟨u, hu, w, hw, rfl⟩
    calc
      D * d ≤ u.card * d := Nat.mul_le_mul_right d (outer.2 ⟨u, hu, rfl⟩)
      _ = ∑ _i ∈ u, d := by simp
      _ ≤ _ := sum_le_sum fun i hi => (inner i).2 (hw i hi)

/-- Each changed patch charges at least `d` to erasures, actual Pauli errors,
and inferred recovery costs. If the latter two each total at most `P`, changing
at least `D` patches requires erasure–Pauli weight at least `D * d`. -/
theorem erasure_pauli_support_charge {ι : Type*} (s : Finset ι) (e p q : ι → ℕ)
    {D d E P : ℕ} (sep : D ≤ s.card)
    (loc : ∀ i ∈ s, d ≤ e i + p i + q i)
    (he : ∑ i ∈ s, e i ≤ E) (hp : ∑ i ∈ s, p i ≤ P)
    (hq : ∑ i ∈ s, q i ≤ P) : D * d ≤ E + 2 * P := by
  have hsum := sum_le_sum loc
  simp only [sum_const, smul_eq_mul, sum_add_distrib] at hsum
  have hcard := Nat.mul_le_mul_right d sep
  omega

/-- At inner distance three, outer distances six and eight require weights
of at least 18 and 24 respectively. Budgets of 17 and 23 exclude the
corresponding changed supports. -/
theorem d3_bch_erasure_pauli_correction {ι : Type*} (s : Finset ι) (e p q : ι → ℕ)
    {E P : ℕ} (loc : ∀ i ∈ s, 3 ≤ e i + p i + q i)
    (he : ∑ i ∈ s, e i ≤ E) (hp : ∑ i ∈ s, p i ≤ P)
    (hq : ∑ i ∈ s, q i ≤ P) :
    (6 ≤ s.card → 18 ≤ E + 2 * P) ∧ (8 ≤ s.card → 24 ≤ E + 2 * P) ∧
    (E + 2 * P ≤ 17 → ¬ 6 ≤ s.card) ∧ (E + 2 * P ≤ 23 → ¬ 8 ≤ s.card) := by
  have charge (D : ℕ) (hs : D ≤ s.card) :=
    erasure_pauli_support_charge s e p q hs loc he hp hq
  have h₆ := charge 6
  have h₈ := charge 8
  omega

/-- Distance-five and distance-eleven tiles have respectively `9/4` and `9`
times the area of a distance-three tile. The distance product `4 * 5` is
strictly smaller than `8 * 3`. -/
theorem d3_inner_tile_area_ratios :
    (2 * (5 + 1) ^ 2 / (2 * (3 + 1) ^ 2) : ℚ) = 9 / 4 ∧
    (2 * (11 + 1) ^ 2 / (2 * (3 + 1) ^ 2) : ℚ) = 9 ∧ 4 * 5 < 8 * 3 := by
  norm_num

/-- For a nonnegative weight enumerator supported at weights at least `D`,
factor out `x ^ D` and bound each remaining power at an upper endpoint `u`. -/
theorem weight_enumerator_envelope_le (s : Finset ℕ) (A : ℕ → ℚ) {D : ℕ} {x u : ℚ}
    (hD : ∀ w ∈ s, D ≤ w) (hA : ∀ w ∈ s, 0 ≤ A w)
    (hx : 0 ≤ x) (hu : x ≤ u) :
    ∑ w ∈ s, A w * x ^ w ≤ x ^ D * ∑ w ∈ s, A w * u ^ (w - D) := by
  rw [mul_sum]
  apply sum_le_sum
  intro w hw
  calc
    A w * x ^ w = (A w * x ^ D) * x ^ (w - D) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (hD w hw)]
    _ ≤ (A w * x ^ D) * u ^ (w - D) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu _) (mul_nonneg (hA w hw) (pow_nonneg hx D))
    _ = _ := by ring

/-- If each nonnegative term is at most `r` times its predecessor and `r < 1`,
every finite partial sum is bounded by `v 0 / (1 - r)`. -/
theorem geometric_tail_sum_le (v : ℕ → ℚ) {r : ℚ} (hr : r < 1)
    (hn : ∀ j, 0 ≤ v j) (hs : ∀ j, v (j + 1) ≤ r * v j) (N : ℕ) :
    ∑ j ∈ range N, v j ≤ v 0 / (1 - r) := by
  have h (n : ℕ) : (1 - r) * (∑ j ∈ range n, v j) + v n ≤ v 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      linarith [hs n]
  apply (le_div_iff₀ (by linarith : (0 : ℚ) < 1 - r)).2
  linarith [h N, hn N]

/-- The two-sector MacWilliams envelopes meet the block budgets for
`[[128,84,8]]` at `d = 3`, 99% conversion and 600 rounds, and for
`[[256,222,6]]` at `d = 5`, 98% conversion and 2020 rounds. The last two
inequalities check the distance-five square-code bound at 98% and 2020 rounds
and the distance-five BCH bound at 95% and 600 rounds. -/
theorem erasure_bch_memory_budget_certificates :
    let x : ℚ := 108 / 10000
    let y : ℚ := 552 / 1000000
    2 * (128 / 1000 : ℚ) * (774192 * x ^ 8 + 105598976 * x ^ 10 +
      11361676032 * x ^ 12 + 828626841600 * x ^ 14 +
      93343021201262177400 * x ^ 16 / (1 - 128 * x / 17)) < 84 * 600 / 10 ^ 15 ∧
    2 * (127 / 1000 : ℚ) * (5757696 * y ^ 6 + 6246879840 * y ^ 8 +
      4254648436480 * y ^ 10 + 127309514822004424000 * y ^ 12 / (1 - 256 * y / 13)) <
        222 * 2020 / 10 ^ 15 ∧
    (3375 / 10 ^ 13 : ℚ) < 194 * 2020 / 10 ^ 15 ∧
    (119431 / 10 ^ 15 : ℚ) < 222 * 600 / 10 ^ 15 := by
  norm_num

/-- Total physical sites for `tiles` reserved cold tiles and `patches` hot and
compute patches, with `2 * (d + 1) ^ 2` sites per tile at its assigned distance. -/
def rsaLayoutSites (tiles cold hot patches : ℕ) : ℕ :=
  tiles * 2 * (cold + 1) ^ 2 + patches * 2 * (hot + 1) ^ 2

/-- Exact percentage reduction of a site or rail count `Q` from the May 2025
pre-slack baseline of 897,864. -/
def rsaPercentSaving (Q : ℕ) : ℚ := 100 * (897864 - (Q : ℚ)) / 897864

/-- The block capacities cover the specified register widths. At 98% conversion
and cold distance five, the `s = 32` layout uses 148,680 sites. At 99% and cold
distance three, the `s = 16` and `s = 32` allocations use 99,544 and 92,448
sites. Each site costs two bare rails. The final six equalities give the exact
percentage reductions for both counts in each layout. -/
theorem erasure_bch_rsa2048_layout_certificates :
    1280 ≤ 6 * 222 ∧ 1280 ≤ 16 * 84 ∧ 1152 ≤ 14 * 84 ∧ 1088 ≤ 5 * 222 ∧
    1088 ≤ 13 * 84 ∧
    rsaLayoutSites (5 * 289) 5 11 155 = 148680 ∧ 148680 < 150000 ∧
    2 * 148680 = 297360 ∧
    rsaLayoutSites (14 * 153) 3 9 155 = 99544 ∧ 99544 < 100000 ∧
    2 * 99544 = 199088 ∧
    rsaLayoutSites (13 * 153) 3 9 144 = 92448 ∧ 2 * 92448 = 184896 ∧
    rsaPercentSaving 148680 = 3121600 / 37411 ∧ rsaPercentSaving 297360 = 2502100 / 37411 ∧
    rsaPercentSaving 99544 = 9979000 / 112233 ∧ rsaPercentSaving 199088 = 8734700 / 112233 ∧
    rsaPercentSaving 92448 = 3355900 / 37411 ∧ rsaPercentSaving 184896 = 2970700 / 37411 := by
  norm_num [rsaLayoutSites, rsaPercentSaving]

end ShorResearch.ErasureBchSub100kRsaLayouts
