import Mathlib.Analysis.MeanInequalities

/-!
# Clean prefixes and noisy phase aliasing

The quotient and remainder of the order by the number of ideal MSB bins determine
both the total variation distance and the chi-square divergence from uniform.
The clean-prefix estimates balance the probability of retaining a prefix against
its precision. The final certificates concern shared phases, the lattice column
weight, and the dyadic shift for orders `3g` and `5g`.
-/

namespace ShorResearch

open Finset

/-! ## Ideal MSB bins -/

/-- Number of phases `k / r`, for `0 ≤ k < r`, whose ideal MSB bin among `B` bins is `j`. -/
def idealMsbBinHits (r B j : ℕ) : ℕ :=
  ((range r).filter fun k => k * B / r = j).card

/-- Each bin has the quotient number of hits or, for a nonzero remainder, one more. -/
theorem ideal_msb_bin_hits_dichotomy (r B j : ℕ) (hr : 0 < r) (hB : 0 < B) (hj : j < B) :
    idealMsbBinHits r B j = r / B ∨
      (0 < r % B ∧ idealMsbBinHits r B j = r / B + 1) := by
  let edge (i : ℕ) := (i * r + (B - 1)) / B
  have cut (i k : ℕ) : edge i ≤ k ↔ i * r ≤ k * B := by
    rw [← Nat.lt_succ_iff]
    change (i * r + (B - 1)) / B < k + 1 ↔ _
    rw [Nat.div_lt_iff_lt_mul hB, Nat.add_mul]
    omega
  have fiber : (range r).filter (fun k => k * B / r = j) = Ico (edge j) (edge (j + 1)) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico, ← not_le (a := edge (j + 1)), cut]
    have := Nat.le_div_iff_mul_le (x := j) (y := k * B) hr
    have := Nat.div_lt_iff_lt_mul (x := k * B) (y := j + 1) hr
    have := Nat.mul_le_mul_right r (show j + 1 ≤ B by omega)
    constructor
    · omega
    · intro hk
      have hkr : k * B < r * B := by rw [Nat.mul_comm r]; omega
      have := Nat.lt_of_mul_lt_mul_right hkr
      omega
  have shift (u : ℕ) : (j * r + (B - 1) + u * B) / B = edge j + u :=
    Nat.add_mul_div_right _ _ hB
  have hdiv := Nat.div_add_mod r B
  have hmod := Nat.mod_lt r hB
  rw [Nat.mul_comm B] at hdiv
  have lower : edge j + r / B ≤ edge (j + 1) := by
    rw [← shift]
    apply Nat.div_le_div_right
    simp [Nat.add_mul]
    omega
  have upper : edge (j + 1) ≤ edge j + (r / B + 1) := by
    rw [← shift]
    apply Nat.div_le_div_right
    simp [Nat.add_mul]
    omega
  have hmono : edge j ≤ edge (j + 1) := (Nat.le_add_right _ _).trans lower
  rw [idealMsbBinHits, fiber, Nat.card_Ico]
  by_cases hz : r % B = 0
  · have heq : edge (j + 1) = edge j + r / B := by
      rw [← shift]
      unfold edge
      congr 1
      simp [Nat.add_mul]
      omega
    left
    omega
  · omega

/-- Summing over all MSB bins counts each phase exactly once. -/
theorem ideal_msb_bin_hits_sum (r B : ℕ) (hr : 0 < r) (hB : 0 < B) :
    ∑ j ∈ range B, idealMsbBinHits r B j = r := by
  unfold idealMsbBinHits
  rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr, card_range]
  intro k hk
  simpa only [mem_range, Nat.div_lt_iff_lt_mul hr, Nat.mul_comm B r] using
    Nat.mul_lt_mul_of_pos_right (mem_range.mp hk) hB

/-- The error in the ideal count of any bin is strictly less than one hit. -/
theorem ideal_msb_bin_hits_strict_dev (r B j : ℕ) (hr : 0 < r) (hB : 0 < B) (hj : j < B) :
    |(idealMsbBinHits r B j : ℝ) - (r : ℝ) / B| < 1 := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hdiv : (B : ℝ) * (r / B : ℕ) + (r % B : ℕ) = r := by
    exact_mod_cast Nat.div_add_mod r B
  have hs : (0 : ℝ) ≤ (r % B : ℕ) := Nat.cast_nonneg _
  have hsB : ((r % B : ℕ) : ℝ) < B := by exact_mod_cast Nat.mod_lt r hB
  rcases ideal_msb_bin_hits_dichotomy r B j hr hB hj with h | ⟨hp, h⟩
  · rw [h, abs_lt]
    constructor <;> field_simp <;> nlinarith
  · have hs' : (0 : ℝ) < (r % B : ℕ) := by exact_mod_cast hp
    rw [h, abs_lt]
    push_cast
    constructor <;> field_simp <;> nlinarith

/-- The remainder determines twice the total variation distance and the chi-square divergence. -/
theorem ideal_msb_exact_tv_and_chi_sq (r B : ℕ) (hr : 0 < r) (hB : 0 < B) :
    let s : ℝ := (r % B : ℕ)
    let z := fun j => (idealMsbBinHits r B j : ℝ) / r - 1 / B
    (∑ j ∈ range B, |z j|) = 2 * s * (B - s) / (B * r) ∧
      (∑ j ∈ range B, (B : ℝ) * (z j) ^ 2) = s * (B - s) / r ^ 2 := by
  dsimp only
  let s : ℝ := (r % B : ℕ)
  let q : ℝ := (r / B : ℕ)
  let extra := fun j => (idealMsbBinHits r B j : ℝ) - q
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hsB : s < B := by dsimp [s]; exact_mod_cast Nat.mod_lt r hB
  have hdiv : (B : ℝ) * q + s = r := by dsimp [q, s]; exact_mod_cast Nat.div_add_mod r B
  have total : ∑ j ∈ range B, extra j = s := by
    simp only [extra, sum_sub_distrib, ← Nat.cast_sum, ideal_msb_bin_hits_sum r B hr hB,
      sum_const, card_range, nsmul_eq_mul]
    linarith
  have binary (j) (hj : j ∈ range B) : extra j = 0 ∨ extra j = 1 := by
    rcases ideal_msb_bin_hits_dichotomy r B j hr hB (mem_range.mp hj) with h | ⟨_, h⟩ <;>
      simp [extra, q, h]
  have center (j) : (idealMsbBinHits r B j : ℝ) / r - 1 / B =
      ((B : ℝ) * extra j - s) / (B * r) := by
    dsimp [extra]
    field_simp
    linarith
  -- On a binary argument both the absolute deviation and its square are affine.
  have absTerm (j) (hj : j ∈ range B) :
      |(idealMsbBinHits r B j : ℝ) / r - 1 / B| = (s + (B - 2 * s) * extra j) / (B * r) := by
    rw [center, abs_div, abs_of_pos (mul_pos hB' hr')]
    rcases binary j hj with h | h
    · simp [h, abs_of_nonneg hs]
    · rw [h, mul_one, abs_of_nonneg (by linarith), mul_one]
      ring
  have sqTerm (j) (hj : j ∈ range B) :
      (B : ℝ) * ((idealMsbBinHits r B j : ℝ) / r - 1 / B) ^ 2 =
        (s ^ 2 + ((B : ℝ) ^ 2 - 2 * B * s) * extra j) / (B * r ^ 2) := by
    rw [center]
    rcases binary j hj with h | h <;> rw [h] <;> field_simp <;> ring
  constructor
  · rw [sum_congr rfl absTerm, ← sum_div, sum_add_distrib, ← mul_sum, total]
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  · rw [sum_congr rfl sqTerm, ← sum_div, sum_add_distrib, ← mul_sum, total]
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring

/-- The quadratic remainder factor is at most `B² / 4` in both divergence formulas. -/
theorem ideal_msb_tv_and_chi_sq_bounds (s B r : ℝ) (hB : 0 < B) (hr : 0 < r) :
    s * (B - s) / (B * r) ≤ B / (4 * r) ∧
      s * (B - s) / r ^ 2 ≤ B ^ 2 / (4 * r ^ 2) := by
  constructor <;> apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  · nlinarith [mul_nonneg (mul_nonneg hB.le hr.le) (sq_nonneg (B - 2 * s))]
  · nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (B - 2 * s))]

/-! ## Clean-prefix lengths and the binomial mask -/

/-- For survival probability at least one quarter, length `n` bounds every prefix score. -/
theorem clean_prefix_minimax_balance (q : ℝ) (hq : 1 / 4 ≤ q) (hu : q ≤ 1) (L n : ℕ) :
    q ^ L * min 1 ((4 : ℝ) ^ L / 4 ^ n) ≤ q ^ n := by
  have hq₀ : 0 ≤ q := by linarith
  by_cases h : L ≤ n
  · have hpow := pow_le_pow_right₀ (a := 4 * q) (by linarith) h
    rw [mul_pow, mul_pow] at hpow
    calc
      _ ≤ q ^ L * ((4 : ℝ) ^ L / 4 ^ n) := by gcongr; exact min_le_right _ _
      _ ≤ q ^ n := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  · calc
      _ ≤ q ^ L * 1 := by gcongr; exact min_le_left _ _
      _ ≤ q ^ n := by simpa using pow_le_pow_of_le_one hq₀ hu (show n ≤ L by omega)

/-- For every survival probability below one, the prefix score has a geometric upper bound. -/
theorem clean_prefix_minimax_all_q (q : ℝ) (hq : 0 ≤ q) (hu : q < 1) (L n : ℕ) :
    q ^ L * min 1 ((4 : ℝ) ^ L / 4 ^ n) ≤ (max (1 / 4) q) ^ n ∧ max (1 / 4) q < 1 := by
  have hmax : max (1 / 4) q < 1 := max_lt (by norm_num) hu
  refine ⟨le_trans ?_ (clean_prefix_minimax_balance _ (le_max_left _ _) hmax.le L n), hmax⟩
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq (le_max_right _ _) _)
  positivity

/-- Summing the precision-weighted survival probabilities through length `n` costs
a geometric factor with ratio `1 / (4 * q)`. -/
theorem clean_prefix_kl_geometric_tail (q : ℝ) (hq : 1 / 4 < q) (_hu : q < 1) (n : ℕ) :
    ∑ l ∈ range (n + 1), q ^ l * ((4 : ℝ) ^ l / 4 ^ n) ≤ q ^ n / (1 - 1 / (4 * q)) := by
  have hratio : 1 < q * 4 := by linarith
  have hq₀ : 0 < q := by linarith
  calc
    _ = (((q * 4) ^ (n + 1) - 1) / (q * 4 - 1)) / 4 ^ n := by
      simp_rw [← mul_div_assoc, ← mul_pow]
      rw [← sum_div, geom_sum_eq hratio.ne']
    _ ≤ ((q * 4) ^ (n + 1) / (q * 4 - 1)) / 4 ^ n := by gcongr; linarith
    _ = q ^ n / (1 - 1 / (4 * q)) := by
      rw [pow_succ, mul_pow]
      field_simp

/-- Tilting the binomial mask by a factor of one half per erased bit gives `(1 - p / 2) ^ n`. -/
theorem lucky_mask_binomial_tilt (p : ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), (p / 2) ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) =
      (1 - p / 2) ^ n := by
  rw [← add_pow]
  ring

/-! ## Shared phases, column weights, and aliasing certificates -/

/-- Coprime cofactors share exactly `g` phases, with overlap weight the reciprocal
of the larger cofactor. -/
theorem common_divisor_aliasing_count_and_weight (a b g : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (hc : a.Coprime b) :
    ((range (g * a)).filter fun k => a ∣ k * b).card = g ∧
      min ((g : ℝ) / (g * a)) ((g : ℝ) / (g * b)) = 1 / max (a : ℝ) b := by
  have shared : (range (g * a)).filter (fun k => a ∣ k * b) = (range g).image (· * a) := by
    ext k
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hk, hd⟩
      obtain ⟨t, rfl⟩ := hc.dvd_of_dvd_mul_right hd
      exact ⟨t, Nat.lt_of_mul_lt_mul_right (a := a) (by simpa only [Nat.mul_comm a t] using hk),
        Nat.mul_comm ..⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_right hi ha, i * b, by ac_rfl⟩
  constructor
  · rw [shared, card_image_of_injective, card_range]
    exact fun _ _ h => Nat.eq_of_mul_eq_mul_right ha h
  · have hg' : (g : ℝ) ≠ 0 := by positivity
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_mul_eq_div_div, div_mul_eq_div_div, div_self hg']
    rcases le_total (a : ℝ) b with h | h
    · rw [max_eq_right h, min_eq_right (one_div_le_one_div_of_le ha' h)]
    · rw [max_eq_left h, min_eq_left (one_div_le_one_div_of_le hb' h)]

/-- AM–GM for one column of weight `a` and `K` residual columns of equal weight `b / K`. -/
theorem diophantine_column_weight_am_gm (K : ℕ) (hK : 0 < K) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (K + 1 : ℝ) ^ (K + 1) * (a * (b / K) ^ K) ≤ (a + b) ^ (K + 1) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hden : (0 : ℝ) < K + 1 := by positivity
  have hres : 0 ≤ b / K := by positivity
  have ham := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 1 / (K + 1 : ℝ)) (w₂ := K / (K + 1 : ℝ))
    (by positivity) (by positivity) ha hres (by field_simp; exact add_comm _ _)
  have havg : 1 / (K + 1 : ℝ) * a + K / (K + 1 : ℝ) * (b / K) = (a + b) / (K + 1) := by
    field_simp
  rw [havg] at ham
  have hp := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hres _))
    ham (K + 1)
  rw [mul_pow, ← Real.rpow_mul_natCast ha, ← Real.rpow_mul_natCast hres, Nat.cast_succ,
    div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne', Real.rpow_one, Real.rpow_natCast,
    div_pow (a + b), le_div_iff₀ (pow_pos hden _)] at hp
  rwa [mul_comm] at hp

/-- Integer certificate for the BEC coprime-affinity window at erasure probability `0.315`. -/
theorem bec_coprime_affinity_window_cert : (3 : ℕ) ^ 315 < 2 ^ 500 := by
  decide +kernel

/-- At each positive width divisible by four, the dyadic shift gives an integral odd cofactor. -/
theorem dyadic_shift_aliasing_3g_5g_witness (k : ℕ) (hk : 1 ≤ k) :
    let M : ℕ := 2 ^ (4 * k)
    15 ∣ (11 * (M / 4) + 1) ∧ Odd ((11 * (M / 4) + 1) / 15) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  dsimp only
  have hwidth : 2 ^ (4 * (t + 1)) / 4 = 4 * 16 ^ t := by
    rw [Nat.mul_succ, pow_add, pow_mul]
    change 16 ^ t * 16 / 4 = 4 * 16 ^ t
    omega
  have hmod : 16 ^ t ≡ 1 [MOD 15] := by
    simpa using (show 16 ≡ 1 [MOD 15] by decide).pow t
  change 16 ^ t % 15 = 1 at hmod
  rw [hwidth, Nat.dvd_iff_mod_eq_zero, Nat.odd_iff]
  omega

end ShorResearch
