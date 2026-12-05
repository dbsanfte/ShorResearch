import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Soft decoding of yoked patches and distance floors for erasure–Pauli noise

H71 relates exact inner decoding costs to outer Hamming distance. For a single parity
check, the complementary gaps determine an optimal repair, and the cost of repeated
reads determines the minimum separation between static data explanations.

H74 bounds the probability that an independent chain accumulates weight at least its
length when erasures have weight one and Pauli errors have weight two. It also gives
dual-rail area comparisons and inverts an assumed exponential error budget to bound
the code distance.
-/

namespace ShorResearch.QecSoftGapYokesAndErasureFloors

open Finset

section SoftGap

variable {m : ℕ}

/-- If a minimum-cost feasible word differs from the true word, twice the physical
error weight is at least the outer separation `D` times the inner distance `d`.
The bound holds for every choice among tied minimizers. -/
theorem soft_gap_concatenated_distance
    (C : Set (Fin m → Bool)) (t a : Fin m → Bool) (M : Fin m → Bool → ℕ)
    (e : Fin m → ℕ) (D d : ℕ) (ht : t ∈ C) (ha : a ∈ C)
    (sep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ (univ.filter (fun i => x i ≠ y i)).card)
    (good : ∀ i, M i (t i) ≤ e i)
    (bad : ∀ i, d ≤ M i (!(t i)) + e i)
    (opt : ∀ x ∈ C, ∑ i, M i (a i) ≤ ∑ i, M i (x i))
    (hne : a ≠ t) : D * d ≤ 2 * ∑ i, e i := by
  have localBound (i : Fin m) :
      (if a i ≠ t i then d else 0) ≤ M i (a i) + e i := by
    by_cases h : a i = t i
    · simp [h]
    · have hflip : a i = !(t i) := by
        cases h₁ : a i <;> cases h₂ : t i <;> simp_all
      simpa [h, hflip] using bad i
  calc
    D * d ≤ (univ.filter (fun i => a i ≠ t i)).card * d :=
      Nat.mul_le_mul_right _ (sep a ha t ht hne)
    _ = ∑ i : Fin m, if a i ≠ t i then d else 0 := by simp [Finset.sum_ite]
    _ ≤ ∑ i, (M i (a i) + e i) := sum_le_sum fun i _ => localBound i
    _ ≤ (∑ i, e i) + ∑ i, e i := by
      rw [sum_add_distrib]
      exact Nat.add_le_add_right ((opt t ht).trans (sum_le_sum fun i _ => good i)) _
    _ = _ := by omega

/-- A word's total cost equals the hard-decision cost plus the sum of the complementary
gaps on flipped coordinates. Thus the two objectives have the same minimizers. -/
theorem soft_gap_eq_total_cost (M : Fin m → Bool → ℕ) (b x : Fin m → Bool)
    (hb : ∀ i, M i (b i) ≤ M i (!(b i))) :
    (∑ i, M i (x i)) = (∑ i, M i (b i)) +
      ∑ i, if x i = b i then 0 else
        max (M i true) (M i false) - min (M i true) (M i false) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := hb i
  cases h₁ : b i <;> cases h₂ : x i <;> simp_all

/-- Flipping any coordinate of minimum gap repairs an odd hard decision at cost
`g j`, a lower bound for the cost of every even word. A single scan finds such a `j`. -/
theorem single_parity_min_gap_optimal (b : Finset (Fin m)) (hb : Odd b.card)
    (g : Fin m → ℕ) (j : Fin m) (hj : ∀ i, g j ≤ g i) :
    let a := if j ∈ b then b.erase j else insert j b
    Even a.card ∧
      (∑ i ∈ univ.filter (fun i => (i ∈ a) ≠ (i ∈ b)), g i) = g j ∧
      ∀ x : Finset (Fin m), Even x.card →
        g j ≤ ∑ i ∈ univ.filter (fun i => (i ∈ x) ≠ (i ∈ b)), g i := by
  dsimp only
  constructor
  · obtain ⟨k, hk⟩ := hb
    by_cases h : j ∈ b
    · rw [ite_eq_left h, card_erase_of_mem h]
      exact ⟨k, by omega⟩
    · rw [ite_eq_right h, card_insert_of_notMem h]
      exact ⟨k + 1, by omega⟩
  constructor
  · have hdiff : univ.filter (fun i =>
        (i ∈ (if j ∈ b then b.erase j else insert j b)) ≠ (i ∈ b)) = {j} := by
      ext i
      by_cases h : j ∈ b <;> by_cases e : i = j <;> simp_all
    rw [hdiff, sum_singleton]
  intro x hx
  have hne : x ≠ b := by
    rintro rfl
    obtain ⟨k, hk⟩ := hb
    obtain ⟨l, hl⟩ := hx
    omega
  obtain ⟨i, hi⟩ : ∃ i, (i ∈ x) ≠ (i ∈ b) := by
    by_contra! hn
    exact hne (Finset.ext fun i => Iff.of_eq (hn i))
  exact (hj i).trans (single_le_sum (fun k _ => Nat.zero_le (g k))
    (mem_filter.mpr ⟨mem_univ _, hi⟩))

/-- When `j` is the unique minimum-gap coordinate, its singleton is the only
nonempty flip set with cost at most `g j`. -/
theorem single_parity_unique_min_flip (g : Fin m → ℕ) (j : Fin m)
    (hj : ∀ i, i ≠ j → g j < g i) (F : Finset (Fin m)) (hF : F.Nonempty)
    (opt : ∑ i ∈ F, g i ≤ g j) : F = {j} := by
  have onlyj : ∀ i ∈ F, i = j := by
    intro i hi
    by_contra h
    exact (not_lt_of_ge ((single_le_sum (fun k _ => Nat.zero_le (g k)) hi).trans opt))
      (hj i h)
  obtain ⟨i, hi⟩ := hF
  have hjF : j ∈ F := onlyj i hi ▸ hi
  ext k
  simp only [mem_singleton]
  exact ⟨onlyj k, fun h => h ▸ hjF⟩

/-- For one static parity check, two changed patches cost `2 * d`, while one changed
patch and all contrary reads cost `d + r * w`. The cheaper separation is attained. -/
theorem noisy_yoke_soft_distance (m d w r : ℕ) (hm : 2 ≤ m) :
    IsLeast {v : ℕ | ∃ (k : ℕ) (z : Bool), 0 < k ∧ k ≤ m ∧
      z = decide (k % 2 = 1) ∧ v = k * d + (if z then r * w else 0)}
      (min (2 * d) (d + r * w)) := by
  constructor
  · by_cases h : 2 * d ≤ d + r * w
    · exact ⟨2, false, by decide, hm, rfl, by simp [min_eq_left h]⟩
    · exact ⟨1, true, by decide, by omega, rfl, by simp [min_eq_right (le_of_not_ge h)]⟩
  rintro v ⟨k, z, hk, _, rfl, rfl⟩
  by_cases h : k = 1
  · subst k
    simp
  · exact (min_le_left _ _).trans
      ((Nat.mul_le_mul_right d (by omega : 2 ≤ k)).trans (Nat.le_add_right _ _))

/-- With one shared patch per `m` patches, rounding the half-distance up to the next
integer still yields a strict area saving for `m, d ≥ 2`. -/
theorem yoked_patch_area_advantage (m d : ℕ) (hm : 2 ≤ m) (hd : 2 ≤ d) :
    (1 + 1 / (m : ℚ)) * 2 * (((d + 1) / 2 : ℕ) : ℚ) ^ 2 < 2 * (d : ℚ) ^ 2 := by
  let k := (d + 1) / 2
  have hk : 3 * k ≤ 2 * d := by dsimp [k]; omega
  have hq : (3 : ℚ) * k ≤ 2 * d := by exact_mod_cast hk
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℚ) < m := by linarith
  have hfrac : 1 / (m : ℚ) ≤ 1 / 2 := by
    apply (div_le_div_iff₀ hp (by norm_num : (0 : ℚ) < 2)).2
    linarith
  change (1 + 1 / (m : ℚ)) * 2 * (k : ℚ) ^ 2 < 2 * (d : ℚ) ^ 2
  have hs := mul_self_le_mul_self (by positivity : (0 : ℚ) ≤ 3 * k) hq
  have hpos : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  nlinarith [mul_nonneg (sub_nonneg.mpr hfrac) (sq_nonneg (k : ℚ)), sq_pos_of_pos hpos]

/-- At even diameter `2 * k`, the ratio of standalone area to yoked area is
exactly `4 - 4 / (m + 1)`. -/
theorem yoked_even_diameter_area_ratio (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    2 * (2 * (k : ℚ)) ^ 2 / ((1 + 1 / (m : ℚ)) * 2 * (k : ℚ) ^ 2) =
      4 - 4 / ((m : ℚ) + 1) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  field_simp
  ring

end SoftGap

/-- Single-site probabilities of a clean site (weight zero), an erasure (weight one),
and an unflagged Pauli error (weight two), indexed by their weights. -/
noncomputable def erasurePauliMass (e b : ℝ) : Fin 3 → ℝ := ![1 - e - b, e, b]

/-- The mixed Chernoff objective attains its global minimum at `s = √(a / b)`,
where `a` and `b` are the clean and unflagged Pauli masses. -/
theorem mixed_erasure_pauli_chernoff_base (e b : ℝ) (_he : 0 ≤ e)
    (hb : 0 < b) (hab : e + b < 1) :
    let a := 1 - e - b
    let s := Real.sqrt (a / b)
    a * s⁻¹ + e + b * s = e + 2 * Real.sqrt (b * a) ∧
      ∀ t : ℝ, 0 < t → e + 2 * Real.sqrt (b * a) ≤ a * t⁻¹ + e + b * t := by
  dsimp only
  let a := 1 - e - b
  have ha : 0 < a := by dsimp [a]; linarith
  let s := Real.sqrt (a / b)
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos ha hb)
  have hsq : s ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le
  have hbalance : b * s ^ 2 = a := by rw [hsq]; field_simp
  have hroot : Real.sqrt (b * a) = b * s := by
    rw [← hbalance, show b * (b * s ^ 2) = (b * s) ^ 2 by ring, Real.sqrt_sq (mul_pos hb hs).le]
  change a * s⁻¹ + e + b * s = e + 2 * Real.sqrt (b * a) ∧ _
  constructor
  · rw [hroot]
    field_simp
    nlinarith [hbalance]
  · intro t ht
    change e + 2 * Real.sqrt (b * a) ≤ a * t⁻¹ + e + b * t
    rw [hroot, ← div_eq_mul_inv, ← hbalance]
    apply le_of_mul_le_mul_right _ ht
    field_simp
    nlinarith [mul_nonneg hb.le (sq_nonneg (t - s))]

/-- On `d` independent sites with Pauli mass at most the clean mass, the exact
probability of total weight at least `d` is bounded by the mixed Chernoff base
raised to the power `d`. -/
theorem erasure_pauli_chain_prob_le (d : ℕ) (e b : ℝ) (he : 0 ≤ e)
    (hb : 0 < b) (hl : b ≤ 1 - e - b) :
    (∑ w : Fin d → Fin 3, if d ≤ ∑ i, (w i).val then
      ∏ i, erasurePauliMass e b (w i) else 0) ≤ (e + 2 * Real.sqrt (b * (1 - e - b))) ^ d := by
  classical
  let a := 1 - e - b
  let s := Real.sqrt (a / b)
  have hs : 1 ≤ s := Real.one_le_sqrt.2 ((le_div_iff₀ hb).2 (by simpa [a] using hl))
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hm (j : Fin 3) : 0 ≤ erasurePauliMass e b j := by
    fin_cases j <;> simp [erasurePauliMass] <;> linarith
  let f := fun j : Fin 3 => erasurePauliMass e b j * s ^ j.val
  have hattain := (mixed_erasure_pauli_chernoff_base e b he hb (by linarith)).1
  change a * s⁻¹ + e + b * s = _ at hattain
  have hsum : (∑ j, f j) = (e + 2 * Real.sqrt (b * a)) * s := by
    rw [← hattain, Fin.sum_univ_three]
    simp [f, erasurePauliMass, a]
    field_simp
  apply (mul_le_mul_iff_left₀ (pow_pos hs0 d)).mp
  rw [sum_mul]
  calc
    _ ≤ ∑ w : Fin d → Fin 3, ∏ i, f (w i) := by
      apply sum_le_sum
      intro w _
      rw [show (∏ i, f (w i)) = (∏ i, erasurePauliMass e b (w i)) * s ^ (∑ i, (w i).val) by
        simp only [f, prod_mul_distrib, prod_pow_eq_pow_sum]]
      split_ifs with hw
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hw) (prod_nonneg fun i _ => hm _)
      · simp only [zero_mul]
        exact mul_nonneg (prod_nonneg fun i _ => hm _) (pow_nonneg hs0.le _)
    _ = (∑ j, f j) ^ d := by
      rw [← Fintype.prod_sum (fun (_ : Fin d) j => f j)]
      simp
    _ = _ := by rw [hsum, mul_pow]

/-- For physical error rate `0 < p < 1/4`, converting any positive fraction of
Pauli errors to flagged erasures strictly decreases the Chernoff base. -/
theorem erasure_conversion_beats_pure_pauli (p R : ℝ) (hp : 0 < p)
    (hu : p < 1 / 4) (hr : 0 < R) (hR : R ≤ 1) :
    R * p + 2 * Real.sqrt ((1 - R) * p * (1 - p)) < 2 * Real.sqrt (p * (1 - p)) := by
  let x := Real.sqrt (1 - R)
  let y := Real.sqrt (p * (1 - p))
  have hx : x ^ 2 = 1 - R := Real.sq_sqrt (by linarith)
  have hy : y ^ 2 = p * (1 - p) := Real.sq_sqrt (by nlinarith)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x < 1 := by nlinarith
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hpy : p < y := by nlinarith [mul_pos hp (show 0 < 1 - 2 * p by linarith)]
  rw [mul_assoc (1 - R), Real.sqrt_mul (by linarith : 0 ≤ 1 - R)]
  change R * p + 2 * (x * y) < 2 * y
  have hgap : 0 < 2 * y - (1 + x) * p := by nlinarith [mul_pos (sub_pos.mpr hx1) hp]
  nlinarith [mul_pos (sub_pos.mpr hx1) hgap, congrArg (· * p) hx]

/-- For nonnegative distances, a dual-rail patch saves area exactly when its
distance is below the single-rail distance divided by `√2`. -/
theorem dual_rail_area_breakeven (e p : ℝ) (he : 0 ≤ e) (hp : 0 ≤ p) :
    2 * e ^ 2 < p ^ 2 ↔ e < p / Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [lt_div_iff₀ hs]
  have hsq : (e * Real.sqrt 2) ^ 2 = 2 * e ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [← hsq]
  exact sq_lt_sq₀ (mul_nonneg he hs.le) hp

/-- For distances of the form `K / log L`, the dual-rail saving requires the
erasure log suppression factor to exceed the Pauli log suppression factor times `√2`. -/
theorem dual_rail_log_breakeven (K E P : ℝ) (hK : 0 < K) (hE : 1 < E) (hP : 1 < P) :
    K / Real.log E < (K / Real.log P) / Real.sqrt 2 ↔
      Real.sqrt 2 * Real.log P < Real.log E := by
  rw [div_div, div_lt_div_iff₀ (Real.log_pos hE) (mul_pos (Real.log_pos hP) (by positivity))]
  rw [mul_comm (Real.log P), mul_lt_mul_iff_right₀ hK]

private theorem log_volume_cost_sub_log_budget (A V g L d : ℝ)
    (ha : 0 < A) (hv : 0 < V) (hg : 0 < g) (hL : 0 < L) :
    Real.log (A * L ^ (-(d + 1) / 2) * V) - Real.log g =
      Real.log (A * V / g) - (d + 1) / 2 * Real.log L := by
  have hpow := Real.rpow_pos_of_pos hL (-(d + 1) / 2)
  rw [Real.log_mul (mul_pos ha hpow).ne' hv.ne', Real.log_mul ha.ne' hpow.ne',
    Real.log_rpow hL, Real.log_div (mul_pos ha hv).ne' hg.ne', Real.log_mul ha.ne' hv.ne']
  ring

/-- Meeting the exponential volume budget `A * L ^ (-(d + 1) / 2) * V ≤ g`
imposes a non-strict lower bound on the real-valued distance. -/
theorem min_code_distance_floor (A V g L d : ℝ) (ha : 0 < A) (hv : 0 < V)
    (hg : 0 < g) (hl : 1 < L) (h : A * L ^ (-(d + 1) / 2) * V ≤ g) :
    2 * Real.log (A * V / g) / Real.log L - 1 ≤ d := by
  have hL : 0 < L := zero_lt_one.trans hl
  have hlog := Real.log_le_log (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hL _)) hv) h
  rw [sub_le_iff_le_add, div_le_iff₀ (Real.log_pos hl)]
  linarith only [hlog, log_volume_cost_sub_log_budget A V g L d ha hv hg hL]

/-- If reaching the volume threshold forces collapse, survival implies that the
distance lies strictly above the logarithmic floor. -/
theorem surviving_code_distance_gt_floor (A V g L d : ℝ) (ha : 0 < A) (hv : 0 < V)
    (hg : 0 < g) (hl : 1 < L) (collapse : Prop)
    (forces : g ≤ A * L ^ (-(d + 1) / 2) * V → collapse) (survives : ¬collapse) :
    2 * Real.log (A * V / g) / Real.log L - 1 < d := by
  have h := lt_of_not_ge (fun h => survives (forces h))
  have hL : 0 < L := zero_lt_one.trans hl
  have hlog := Real.log_lt_log (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hL _)) hv) h
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (Real.log_pos hl)]
  linarith only [hlog, log_volume_cost_sub_log_budget A V g L d ha hv hg hL]

end ShorResearch.QecSoftGapYokesAndErasureFloors
