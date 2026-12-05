import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Regev dual filtering and semiclassical prefix survival

H77 models a semiclassical shot by a causal sequence of transitions. Agreement before a
fault preserves the recorded prefix. Independent Bernoulli flags give its survival mass,
and a separate recurrence counts the additional mass recovered by a prefix fallback.

For Regev filtering, rank-nullity bounds the dimension of rational relations among clean
rows. A continuous code-distance model gives the exact gap between a fixed shot-fault
budget and one that decreases inversely with the shot count.
-/

namespace ShorResearch.RegevDualFilterAndSemiclassicalQecBarriers

/-- State after the given number of causal steps, starting from `s` with randomness fixed. -/
def causalRun {S : Type} (f : ℕ → S → S) (s : S) : ℕ → S
  | 0 => s
  | n + 1 => f n (causalRun f s n)

/-- If transitions agree before step `t`, the first `L ≤ t` post-step readouts agree. -/
theorem sequential_prefix_invariant_of_late_fault {S : Type}
    (f g : ℕ → S → S) (s : S) (read : ℕ → S → Bool) {L t : ℕ}
    (hL : L ≤ t) (h : ∀ j < t, f j = g j) :
    (fun i : Fin L => read i (causalRun f s (i.val + 1))) =
      (fun i : Fin L => read i (causalRun g s (i.val + 1))) := by
  have states : ∀ k ≤ t, causalRun f s k = causalRun g s k := by
    intro k
    induction k with
    | zero => simp [causalRun]
    | succ k ih =>
      intro hk
      simp only [causalRun, h k (by omega), ih (by omega)]
  funext i
  rw [states (i.val + 1) (Nat.le_trans i.isLt hL)]

/-- Mass surviving successive independent steps with per-step fault probability `q`. -/
def hazardLiveMass (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => hazardLiveMass q n * (1 - q)

/-- After `n` steps the surviving mass is the `n`th power of the single-step survival mass. -/
theorem hazardLiveMass_eq_pow (q : ℝ) (n : ℕ) : hazardLiveMass q n = (1 - q) ^ n := by
  induction n with
  | zero => simp [hazardLiveMass]
  | succ n ih => simp [hazardLiveMass, ih, pow_succ]

open Finset in
/-- Bernoulli product mass of flag strings satisfying `P`, with `true` denoting a fault. -/
noncomputable def faultFlagMass (m : ℕ) (q : ℝ) (P : (Fin m → Bool) → Prop) : ℝ := by
  classical
  exact ∑ w, if P w then ∏ i, (if w i then q else 1 - q) else 0

open Finset in
/-- Summing over all suffix flags leaves exactly the survival mass of the first `L` steps. -/
theorem iid_prefix_survival_mass {L m : ℕ} (h : L ≤ m) (q : ℝ) :
    faultFlagMass m q (fun w => ∀ i, i.val < L → w i = false) = hazardLiveMass q L := by
  classical
  let S := (univ : Finset (Fin m)).filter (fun i => i.val < L)
  let f (i : Fin L) : Fin m := ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  have image_eq : S = univ.image f := by
    ext i
    simp only [S, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  have card : S.card = L := by
    have inj : Function.Injective f := fun _ _ hij => Fin.ext (congrArg (Fin.val (n := m)) hij)
    rw [image_eq, card_image_of_injective _ inj]
    simp
  let g (i : Fin m) (b : Bool) : ℝ :=
    if i ∈ S ∧ b = true then 0 else if b then q else 1 - q
  have mass : faultFlagMass m q (fun w => ∀ i, i.val < L → w i = false) =
      ∑ w : Fin m → Bool, ∏ i, g i (w i) := by
    unfold faultFlagMass
    apply sum_congr rfl
    intro w _
    split_ifs with hw
    · apply prod_congr rfl
      intro i _
      have hh : ¬(i ∈ S ∧ w i = true) := by
        rintro ⟨hi, hf⟩
        simp [hw i (mem_filter.mp hi).2] at hf
      simp [g, hh]
    · push Not at hw
      obtain ⟨i, hi, hf⟩ := hw
      symm
      apply prod_eq_zero (mem_univ i)
      have hm : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
      cases hv : w i <;> simp_all [g]
  rw [mass, ← Fintype.prod_sum]
  have row (i : Fin m) : (∑ b : Bool, g i b) = if i ∈ S then 1 - q else 1 := by
    by_cases hi : i ∈ S <;> simp [g, hi]
  simp_rw [row]
  simp [prod_ite_mem, card, hazardLiveMass_eq_pow]

/-- Keeping the first `L` of `2 * n` steps gives an exact survival ratio, a linear lower
bound on that ratio, and an additive gain equal to the mass surviving only the prefix. -/
theorem prefix_survival_amplification (q : ℝ) (hq : 0 ≤ q) (hu : q < 1) (n L : ℕ)
    (hL : L ≤ 2 * n) :
    hazardLiveMass q L / hazardLiveMass q (2 * n) = ((1 - q)⁻¹) ^ (2 * n - L) ∧
    1 + ((2 * n - L : ℕ) : ℝ) * q ≤ hazardLiveMass q L / hazardLiveMass q (2 * n) ∧
    hazardLiveMass q L - hazardLiveMass q (2 * n) =
      hazardLiveMass q L * (1 - hazardLiveMass q (2 * n - L)) := by
  let b := 2 * n - L
  have split : 2 * n = L + b := by dsimp [b]; omega
  have base : 0 < 1 - q := by linarith
  have fac : hazardLiveMass q (2 * n) = hazardLiveMass q L * hazardLiveMass q b := by
    simpa only [hazardLiveMass_eq_pow, pow_add] using congrArg (fun k : ℕ => (1 - q) ^ k) split
  have ratio : hazardLiveMass q L / hazardLiveMass q (2 * n) = ((1 - q)⁻¹) ^ b := by
    rw [fac, hazardLiveMass_eq_pow, hazardLiveMass_eq_pow, inv_pow]
    field_simp
  have hb : 1 + q ≤ (1 - q)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ base).2
    nlinarith [sq_nonneg q]
  refine ⟨ratio, ?_, ?_⟩
  · rw [ratio]
    exact (one_add_mul_le_pow (by linarith : -2 ≤ q) b).trans
      (pow_le_pow_left₀ (by linarith) hb b)
  · rw [fac]
    ring

/-- The first component counts transcripts with a fast hit. The second counts transcripts
in which every shot is prefix-only. Each shot has fast-hit mass `f` and prefix-only mass `u - f`. -/
def hybridFallbackMass (f u : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let p := hybridFallbackMass f u k
    (p.1 + (1 - p.1) * f, p.2 * (u - f))

/-- The fast-hit and all-prefix-only masses each have a closed form after `k` shots. -/
theorem hybridFallbackMass_exact (f u : ℝ) (k : ℕ) :
    hybridFallbackMass f u k = (1 - (1 - f) ^ k, (u - f) ^ k) := by
  induction k with
  | zero => simp [hybridFallbackMass]
  | succ k ih =>
    simp only [hybridFallbackMass, ih, pow_succ, Prod.mk.injEq, and_true]
    ring

/-- Prefix fallback adds exactly the all-prefix-only mass to the fast-hit mass. -/
theorem hybrid_fallback_gain (f u : ℝ) (k : ℕ) :
    (hybridFallbackMass f u k).1 + (hybridFallbackMass f u k).2 - (1 - (1 - f) ^ k) =
      (u - f) ^ k := by
  rw [hybridFallbackMass_exact]
  ring

/-- The space of rational linear relations among `G` clean rows of width `d`
has dimension at least `G - d`. -/
theorem clean_relation_kernel_dim {G d : ℕ} (v : Fin G → Fin d → ℚ) :
    G - d ≤ Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin
      (Matrix.of (fun j i => v i j)))) := by
  let F := Matrix.mulVecLin (Matrix.of (fun j i => v i j))
  have h := F.finrank_range_add_finrank_ker
  have b := Submodule.finrank_le (LinearMap.range F)
  simp only [Module.finrank_pi, Fintype.card_fin] at h b
  change G - d ≤ Module.finrank ℚ (LinearMap.ker F)
  omega

/-- At least `2 * d` clean rows of width `d` yield at least `d` independent rational relations. -/
theorem oversampled_clean_relation_kernel_dim {G d : ℕ} (v : Fin G → Fin d → ℚ) (h : 2 * d ≤ G) :
    d ≤ Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin
      (Matrix.of (fun j i => v i j)))) := by
  exact le_trans (by omega : d ≤ G - d) (clean_relation_kernel_dim v)

/-- Continuous code-distance saving for suppression factor `s` when the linear shot-fault
budget changes from `a₀` to `a`. -/
noncomputable def continuousDistanceSaving (s a a₀ : ℝ) : ℝ :=
  2 / Real.log s * Real.log (a / a₀)

/-- The common reference budget cancels, so the distance-saving gap depends only on
the ratio of the two budgets `a` and `log r / k` and the suppression factor `s`. -/
theorem dual_filter_distance_gap (s a k r a₀ : ℝ) (ha : 0 < a) (hk : 0 < k)
    (hr : 1 < r) (h₀ : 0 < a₀) :
    continuousDistanceSaving s a a₀ - continuousDistanceSaving s (Real.log r / k) a₀ =
      2 / Real.log s * Real.log (a * k / Real.log r) := by
  have hl := Real.log_pos hr
  simp only [continuousDistanceSaving, Real.log_div (ne_of_gt ha) (ne_of_gt h₀),
    Real.log_div (ne_of_gt (div_pos hl hk)) (ne_of_gt h₀),
    Real.log_div (ne_of_gt hl) (ne_of_gt hk),
    Real.log_div (ne_of_gt (mul_pos ha hk)) (ne_of_gt hl),
    Real.log_mul (ne_of_gt ha) (ne_of_gt hk)]
  ring

/-- For `s > 1` and all sufficiently large real shot counts `k`, the continuous
distance-saving gap is at least `log k / log s`. -/
theorem dual_filter_distance_gap_eventually (s a r a₀ : ℝ) (hs : 1 < s)
    (ha : 0 < a) (hr : 1 < r) (h₀ : 0 < a₀) :
    ∀ᶠ k : ℝ in Filter.atTop, Real.log k / Real.log s ≤
      continuousDistanceSaving s a a₀ - continuousDistanceSaving s (Real.log r / k) a₀ := by
  have hl := Real.log_pos hr
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop
      (2 * (Real.log (Real.log r) - Real.log a))] with k hk h
  rw [dual_filter_distance_gap s a k r a₀ ha hk hr h₀,
    Real.log_div (ne_of_gt (mul_pos ha hk)) (ne_of_gt hl),
    Real.log_mul (ne_of_gt ha) (ne_of_gt hk)]
  have hs' := Real.log_pos hs
  field_simp [ne_of_gt hs']
  linarith

end ShorResearch.RegevDualFilterAndSemiclassicalQecBarriers
