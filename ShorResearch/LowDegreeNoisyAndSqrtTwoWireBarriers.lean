import ShorResearch.NoisyShorAndDephasingBarriers

/-!
# Low-degree noisy Shor readout and multiplication wire bounds

Averaging over a common hidden period and over public dithers gives a binomial
bound on the joint low-degree Walsh projection. A separate matrix calculation
identifies local depolarization with dephasing on the offset-averaged period state.

The wire bounds give the finite cut-dual inequalities for multiplication, the
resulting local-target bound, and the counting and rigidity lemmas for coupled stripes.
-/

namespace ShorResearch

open Finset

noncomputable section

section Readout

variable {R B I V : Type*} [Fintype R] [Fintype B] [Fintype I]

/-- The uniform mean of a real function on a finite type. -/
def uniformAvg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

/-- The square of the uniform mean is bounded by the uniform second moment. -/
theorem uniform_avg_sq_le_avg_sq (f : R → ℝ) :
    (uniformAvg f) ^ 2 ≤ uniformAvg (fun r => f r ^ 2) := by
  unfold uniformAvg
  rw [div_pow, sq (Fintype.card R : ℝ), ← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_of_le_mul₀ (Nat.cast_nonneg _) (sum_nonneg fun r _ => sq_nonneg (f r))
  simpa only [card_univ, mul_comm (Fintype.card R : ℝ)] using
    sq_sum_le_card_mul_sum_sq (s := (univ : Finset R)) (f := f)

/-- Independent dither weights factor the joint sum into one sum per sample. -/
theorem independent_dither_prod_sum [DecidableEq I] (p : B → ℝ) (e : I → B → ℝ) :
    (∑ b : I → B, ∏ i, p (b i) * e i (b i)) = ∏ i, ∑ b, p b * e i b :=
  (Fintype.prod_sum (fun i b => p b * e i b)).symm

/-- A product of energies in the unit interval is bounded by any selected factor,
including after summation against nonnegative weights. -/
theorem product_energy_single_active_cap (p : R → ℝ) (hp : ∀ r, 0 ≤ p r)
    (e : R → V → ℝ) (h0 : ∀ r v, 0 ≤ e r v) (h1 : ∀ r v, e r v ≤ 1)
    (v : I → V) (j : I) (C : ℝ) (h : ∑ r, p r * e r (v j) ≤ C) :
    ∑ r, p r * ∏ i, e r (v i) ≤ C := by
  classical
  refine (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hp r)).trans h
  rw [← mul_prod_erase univ (fun i => e r (v i)) (mem_univ j)]
  exact mul_le_of_le_one_right (h0 r (v j))
    (prod_le_one₀ (fun i _ => h0 r (v i)) (fun i _ => h1 r (v i)))

/-- Counting nonempty Walsh supports by their cardinality bounds a weighted shell sum. -/
theorem walsh_shell_sum_le_binomial (N D : ℕ) (q C : ℝ) (hq : 0 ≤ q)
    (a : Finset (Fin N) → ℝ) (ha : ∀ S, S.Nonempty → a S ≤ C) :
    (∑ w ∈ Icc 1 D, ∑ S ∈ (univ : Finset (Fin N)).powersetCard w, q ^ w * a S) ≤
      C * ∑ w ∈ Icc 1 D, (N.choose w : ℝ) * q ^ w := by
  rw [mul_sum]
  apply sum_le_sum
  intro w hw
  calc
    _ ≤ ∑ S ∈ (univ : Finset (Fin N)).powersetCard w, q ^ w * C := by
      apply sum_le_sum
      intro S hS
      apply mul_le_mul_of_nonneg_left (ha S _) (pow_nonneg hq w)
      exact one_le_card.mp ((mem_powersetCard.mp hS).2.symm ▸ (mem_Icc.mp hw).1)
    _ = _ := by simp [card_powersetCard]; ring

/-- Squared joint Walsh coefficient of a period mixture, averaged over independent dithers. -/
def multiSampleDitherEnergy [DecidableEq I] (p : B → ℝ) (x : R → I → B → ℝ) : ℝ :=
  ∑ b : I → B, (∏ i, p (b i)) * (uniformAvg fun r => ∏ i, x r i (b i)) ^ 2

/-- One active sample controls the independent-dither energy of the entire tuple. -/
theorem multi_sample_independent_dither_energy_le [DecidableEq I] (p : B → ℝ)
    (hp : ∀ b, 0 ≤ p b) (x : R → I → B → ℝ) (hu : ∀ r i, ∑ b, p b * x r i b ^ 2 ≤ 1)
    (j : I) (C : ℝ) (hm : uniformAvg (fun r => ∑ b, p b * x r j b ^ 2) ≤ C) :
    multiSampleDitherEnergy p x ≤ C := by
  let e (r : R) (i : I) := ∑ b, p b * x r i b ^ 2
  have factor (r : R) :
      (∑ b : I → B, (∏ i, p (b i)) * (∏ i, x r i (b i)) ^ 2) = ∏ i, e r i := by
    simpa only [e, prod_mul_distrib, ← prod_pow] using
      independent_dither_prod_sum p (fun i b => x r i b ^ 2)
  calc
    _ ≤ ∑ b : I → B, (∏ i, p (b i)) * uniformAvg (fun r => (∏ i, x r i (b i)) ^ 2) :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (uniform_avg_sq_le_avg_sq _)
        (prod_nonneg fun i _ => hp (b i))
    _ = uniformAvg (fun r => ∏ i, e r i) := by
      unfold uniformAvg
      simp_rw [mul_div_assoc', mul_sum, ← sum_div]
      rw [sum_comm]
      simp only [factor]
    _ ≤ C := by
      change uniformAvg (fun r => e r j) ≤ C at hm
      simp only [uniformAvg, div_eq_inv_mul, mul_sum] at hm ⊢
      exact product_energy_single_active_cap _ (fun _ => by positivity) e
        (fun r i => sum_nonneg fun b _ => mul_nonneg (hp b) (sq_nonneg _)) hu id j C hm

/-- Squared joint Walsh coefficient of a period mixture using one shared public dither. -/
def multiSampleSharedDitherEnergy (p : B → ℝ) (x : R → I → B → ℝ) : ℝ :=
  ∑ b, p b * (uniformAvg fun r => ∏ i, x r i b) ^ 2

/-- With a shared dither, pointwise unit bounds leave only the active sample's energy. -/
theorem multi_sample_shared_dither_energy_le (p : B → ℝ) (hp : ∀ b, 0 ≤ p b)
    (x : R → I → B → ℝ) (hu : ∀ r i b, x r i b ^ 2 ≤ 1) (j : I) (C : ℝ)
    (hm : uniformAvg (fun r => ∑ b, p b * x r j b ^ 2) ≤ C) :
    multiSampleSharedDitherEnergy p x ≤ C := by
  calc
    _ ≤ ∑ b, p b * uniformAvg (fun r => (∏ i, x r i b) ^ 2) :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (uniform_avg_sq_le_avg_sq _) (hp b)
    _ = uniformAvg (fun r => ∑ b, p b * ∏ i, x r i b ^ 2) := by
      unfold uniformAvg
      simp_rw [prod_pow, mul_div_assoc', mul_sum, ← sum_div]
      rw [sum_comm]
    _ ≤ uniformAvg (fun r => ∑ b, p b * x r j b ^ 2) := by
      apply div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) (Nat.cast_nonneg _)
      exact product_energy_single_active_cap p hp (fun b i => x r i b ^ 2)
        (fun _ _ => sq_nonneg _) (fun b i => hu r i b) id j _ le_rfl
    _ ≤ C := hm

/-- The weighted low-degree projection of the mixture inherits the bound for a single
active sample on every nonempty joint support. -/
theorem joint_multi_sample_low_degree_projection_le [DecidableEq I] (N D : ℕ)
    (q C : ℝ) (hq : 0 ≤ q) (p : B → ℝ) (hp : ∀ b, 0 ≤ p b)
    (x : Finset (Fin N) → R → I → B → ℝ) (hu : ∀ S r i, ∑ b, p b * x S r i b ^ 2 ≤ 1)
    (hm : ∀ S : Finset (Fin N), S.Nonempty → ∃ j : I,
      uniformAvg (fun r => ∑ b, p b * x S r j b ^ 2) ≤ C) :
    (∑ w ∈ Icc 1 D, ∑ S ∈ (univ : Finset (Fin N)).powersetCard w,
      q ^ w * multiSampleDitherEnergy p (x S)) ≤ C * ∑ w ∈ Icc 1 D, (N.choose w : ℝ) * q ^ w := by
  apply walsh_shell_sum_le_binomial N D q C hq
  intro S hS
  obtain ⟨j, hj⟩ := hm S hS
  exact multi_sample_independent_dither_energy_le p hp (x S) (hu S) j C hj

open SingleWalshReadout AboveHalfAndLinearReadout ReadoutPhaseTransition

/-- For independent subgroup dithers, the physical Shor mixture over odd orders has
joint degree-`D` squared projection at most the single-word spectrum cap times the
BSC-weighted number of nonconstant supports on the entire sample register. -/
theorem shor_joint_multi_sample_low_degree_physical {n : ℕ} (hn : 2 ≤ n) (T D : ℕ) (ε : ℝ) :
    let m := 2 * n
    let fiber (S : Finset (Fin (T * m))) (i : Fin T) :=
      (univ.filter (fun k : Fin m => finProdFinEquiv (i, k) ∈ S)).map Fin.valEmbedding
    let x (S : Finset (Fin (T * m))) (r : ↥(oddOrders n)) (i : Fin T) (b : Fin (4 * 2 ^ n)) :=
      walshBias m (translatedLaw m (shorOrderLaw m r) (b.val * (2 ^ (m - (n + 2)) : ℕ))) (fiber S i)
    let q := (1 - 2 * ε) ^ 2
    (∑ w ∈ Icc 1 D, ∑ S ∈ (univ : Finset (Fin (T * m))).powersetCard w,
      q ^ w * multiSampleDitherEnergy (fun _ => 1 / (4 * (2 : ℝ) ^ n)) (x S)) ≤
      (4 * maxDivisorCount (2 ^ m) / (2 : ℝ) ^ n) *
        ∑ w ∈ Icc 1 D, ((T * m).choose w : ℝ) * q ^ w := by
  intro m fiber x q
  apply joint_multi_sample_low_degree_projection_le _ D q _ (sq_nonneg _) _ (fun _ => by positivity)
  · intro S r i
    have unit (b : Fin (4 * 2 ^ n)) : x S r i b ^ 2 ≤ 1 := by
      let shift : ZMod (2 ^ m) := b.val * (2 ^ (m - (n + 2)) : ℕ)
      let p := translatedLaw m (shorOrderLaw m r) shift
      have mass : ∑ y ∈ range (2 ^ m), p y = 1 := by
        calc
          _ = ∑ y ∈ range (2 ^ m), shorOrderLaw m r y := by
            apply sum_bij' (fun (y : ℕ) _ => ((y : ZMod (2 ^ m)) + shift).val)
              (fun (z : ℕ) _ => ((z : ZMod (2 ^ m)) - shift).val)
            · exact fun _ _ => mem_range.mpr (ZMod.val_lt _)
            · exact fun _ _ => mem_range.mpr (ZMod.val_lt _)
            · intro y hy
              simpa only [ZMod.natCast_zmod_val, add_sub_cancel_right] using
                ZMod.val_natCast_of_lt (mem_range.mp hy)
            · intro z hz
              simpa only [ZMod.natCast_zmod_val, sub_add_cancel] using
                ZMod.val_natCast_of_lt (mem_range.mp hz)
            · intros; rfl
          _ = 1 := ScatteredReadout.shorProb_sum_eq_one _ (by positivity : 0 < 2 ^ m)
      have hp (y : ℕ) : 0 ≤ p y := ScatteredReadout.shorProb_nonneg _ _ _
      apply (sq_le_one_iff_abs_le_one _).2
      change |∑ y ∈ range (2 ^ m), p y * walshSign (fiber S i) (readBits (fiber S i) y)| ≤ 1
      exact (abs_sum_le_sum_abs _ _).trans (by simpa [abs_mul, abs_of_nonneg (hp _), walshSign] using mass.le)
    calc
      _ ≤ ∑ _b : Fin (4 * 2 ^ n), 1 / (4 * (2 : ℝ) ^ n) :=
        sum_le_sum fun b _ => mul_le_of_le_one_right (by positivity) (unit b)
      _ = 1 := by simp; field_simp
  · rintro S ⟨s, hs⟩
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective s
    have active : (fiber S i).Nonempty :=
      ⟨k.val, mem_map.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩⟩
    have inside : fiber S i ⊆ range m := by
      intro u hu
      obtain ⟨k, _, rfl⟩ := mem_map.mp hu
      exact mem_range.mpr k.isLt
    refine ⟨i, ?_⟩
    calc
      _ = ditheredShorWalshSpectrum n (fiber S i) := by
        let energy (r b : ℕ) := walshBias m
          (translatedLaw m (shorOrderLaw m r) (b * (2 ^ (m - (n + 2)) : ℕ))) (fiber S i) ^ 2
        unfold uniformAvg ditheredShorWalshSpectrum
        simp only [← mul_sum, Fintype.card_coe, div_eq_inv_mul, mul_one]
        congr 2
        rw [← sum_coe_sort (oddOrders n) (fun r => ∑ b ∈ range (4 * 2 ^ n), energy r b)]
        exact sum_congr rfl fun r _ => Fin.sum_univ_eq_sum_range (energy r) _
      _ ≤ _ := dithered_shor_walsh_spectrum_le hn
        (mem_erase.mpr ⟨active.ne_empty, mem_powerset.mpr inside⟩)

/-- If a common squared-bias envelope has mean at most `K`, the fraction of periods
where it reaches the squared SQ tolerance is at most `K / τ ^ 2`. -/
theorem sq_simultaneous_markov_bad_fraction (X : R → ℝ) (hX : ∀ r, 0 ≤ X r) (τ K : ℝ)
    (hτ : 0 < τ) (hK : uniformAvg X ≤ K) :
    ((univ.filter fun r => τ ^ 2 ≤ X r).card : ℝ) / Fintype.card R ≤ K / τ ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hτ)).2
  rw [div_mul_eq_mul_div]
  apply le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hK
  calc
    _ = ∑ _r ∈ univ.filter (fun r => τ ^ 2 ≤ X r), τ ^ 2 := by simp
    _ ≤ ∑ r ∈ univ.filter (fun r => τ ^ 2 ≤ X r), X r :=
      sum_le_sum fun _ hr => (mem_filter.mp hr).2
    _ ≤ ∑ r, X r := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r _ _ => hX r

end Readout

section Channels

/-- Computational basis words for an `m`-qubit register. -/
def BoolWord (m : ℕ) := Fin m → Bool

/-- The integer digit represented by a Boolean. -/
def boolBitInt (b : Bool) : ℤ := if b then 1 else 0

/-- Coordinatewise signed bit differences of two computational basis words. -/
def boolWordDiff {m : ℕ} (x y : BoolWord m) (i : Fin m) : ℤ :=
  boolBitInt (x i) - boolBitInt (y i)

/-- Flip one specified coordinate of a word. -/
def boolWordFlip {m : ℕ} (x : BoolWord m) (i : Fin m) : BoolWord m :=
  fun j => if j = i then !(x i) else x j

/-- Single-qubit depolarization of strength `g` on coordinate `i`, in the computational basis. -/
def singleQubitDepolarize {m : ℕ} (g : ℝ) (i : Fin m) (A : Matrix (BoolWord m) (BoolWord m) ℝ) :
    Matrix (BoolWord m) (BoolWord m) ℝ := fun x y =>
  if x i = y i then (1 - g / 2) * A x y + g / 2 * A (boolWordFlip x i) (boolWordFlip y i)
  else (1 - g) * A x y

/-- Single-qubit dephasing with phase-flip probability `p` on coordinate `i`. -/
def singleQubitDephase {m : ℕ} (p : ℝ) (i : Fin m) (A : Matrix (BoolWord m) (BoolWord m) ℝ) :
    Matrix (BoolWord m) (BoolWord m) ℝ := fun x y =>
  if x i = y i then A x y else (1 - 2 * p) * A x y

/-- Matrix whose entries depend on the signed coordinatewise difference through `f`. -/
def diffKernelMatrix {m : ℕ} (f : (Fin m → ℤ) → ℝ) : Matrix (BoolWord m) (BoolWord m) ℝ :=
  fun x y => f (boolWordDiff x y)

/-- Dephasing multiplier on the signed bit difference at coordinate `i`. -/
def diffKernelDephase {m : ℕ} (g : ℝ) (i : Fin m) (f : (Fin m → ℤ) → ℝ) (d : Fin m → ℤ) : ℝ :=
  if d i = 0 then f d else (1 - g) * f d

/-- Both local channels preserve the difference-kernel form and act identically on its kernel. -/
theorem single_qubit_depolarize_eq_dephase_on_diff_kernel {m : ℕ} (g : ℝ) (i : Fin m)
    (f : (Fin m → ℤ) → ℝ) :
    singleQubitDepolarize g i (diffKernelMatrix f) = diffKernelMatrix (diffKernelDephase g i f) ∧
      singleQubitDephase (g / 2) i (diffKernelMatrix f) = diffKernelMatrix (diffKernelDephase g i f) := by
  have zero_diff (x y : BoolWord m) : boolWordDiff x y i = 0 ↔ x i = y i := by
    cases hx : x i <;> cases hy : y i <;> simp [boolWordDiff, boolBitInt, hx, hy]
  constructor <;> funext x y <;> by_cases h : x i = y i
  · have flip_diff : boolWordDiff (boolWordFlip x i) (boolWordFlip y i) = boolWordDiff x y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [boolWordDiff, boolWordFlip, h]
      · simp [boolWordDiff, boolWordFlip, hj]
    simp [singleQubitDepolarize, diffKernelMatrix, diffKernelDephase, h, (zero_diff x y).2 h, flip_diff]
    ring
  · simp [singleQubitDepolarize, diffKernelMatrix, diffKernelDephase, h, mt (zero_diff x y).1 h]
  · simp [singleQubitDephase, diffKernelMatrix, diffKernelDephase, h, (zero_diff x y).2 h]
  · simp [singleQubitDephase, diffKernelMatrix, diffKernelDephase, h, mt (zero_diff x y).1 h,
      show 2 * (g / 2) = g by ring]

/-- Local depolarization and dephasing agree on difference kernels along any list of coordinates. -/
theorem fold_depolarize_eq_dephase_on_diff_kernel {m : ℕ} (g : ℝ) (l : List (Fin m))
    (f : (Fin m → ℤ) → ℝ) :
    l.foldl (fun A i => singleQubitDepolarize g i A) (diffKernelMatrix f) =
      l.foldl (fun A i => singleQubitDephase (g / 2) i A) (diffKernelMatrix f) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨dep, phase⟩ := single_qubit_depolarize_eq_dephase_on_diff_kernel g i f
    simpa only [List.foldl_cons, dep, phase] using ih (diffKernelDephase g i f)

/-- Offset-averaged pre-QFT period state. An entry is `2⁻ᵐ` when the two represented
integers agree modulo `r`, and zero otherwise. -/
def shorPeriodDensityMatrix {m : ℕ} (r : ℕ) : Matrix (BoolWord m) (BoolWord m) ℝ :=
  diffKernelMatrix fun d =>
    if (r : ℤ) ∣ ∑ i : Fin m, (2 : ℤ) ^ i.val * d i then (2 : ℝ)⁻¹ ^ m else 0

/-- Depolarizing every qubit of the Shor period state equals dephasing each at rate `g / 2`. -/
theorem shor_density_matrix_depolarizing_eq_dephasing (m r : ℕ) (g : ℝ) :
    (List.finRange m).foldl (fun A i => singleQubitDepolarize g i A) (shorPeriodDensityMatrix r) =
      (List.finRange m).foldl (fun A i => singleQubitDephase (g / 2) i A) (shorPeriodDensityMatrix r) :=
  fold_depolarize_eq_dephase_on_diff_kernel g _ _

end Channels

section WireBounds

/-- Weighted cut demands bound total capacity times the common load on each edge. -/
theorem cut_capacity_lp_weak_duality {S E : Type*} [Fintype S] [Fintype E]
    (w : S → ℝ) (c : E → ℝ) (cross : S → E → ℝ) (b : S → ℝ) (t : ℝ)
    (hw : ∀ s, 0 ≤ w s) (hc : ∀ e, ∑ s, w s * cross s e = t)
    (hb : ∀ s, b s ≤ ∑ e, cross s e * c e) :
    ∑ s, w s * b s ≤ t * ∑ e, c e := by
  calc
    _ ≤ ∑ s, w s * ∑ e, cross s e * c e :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hb s) (hw s)
    _ = ∑ e, (∑ s, w s * cross s e) * c e := by
      simp only [mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    _ = _ := by simp only [hc, mul_sum]

/-- Balancing the two cut sizes bounds the shift-copy demand by a quarter of `v * (v - 1)`. -/
theorem symmetric_shift_lp_quarter_wall (a b v : ℝ) (hv : 2 ≤ v) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hab : a + b = v) :
    4 * (a - 1) * (b - 1) ≤ (v - 2) ^ 2 ∧ (a - 1) * (b - 1) ≤ v * (v - 1) / 4 := by
  subst v
  constructor <;> nlinarith [sq_nonneg (a - b)]

/-- The finite biased-cut certificate gives an internal wire coefficient strictly above one quarter. -/
theorem unrestricted_mult_rational_break_425 (i e : ℚ)
    (h : 1 / 8 - 2 * 529 / 65536 - e ≤ (3 / 8) * i) :
    1189 / 4096 ≤ i + (8 / 3) * e ∧ (1 / 4 : ℚ) < 1189 / 4096 :=
  ⟨by linarith, by norm_num⟩

/-- The limiting cut certificate gives the internal and total multiplication wire bounds
with their explicit error coefficient. -/
theorem unrestricted_mult_sqrt_two_dual (I m err : ℝ)
    (h : (1 - 2 * (Real.sqrt 2 - 1)) * m - err ≤ (Real.sqrt 2 - 1) * I) :
    (Real.sqrt 2 - 1) * m ≤ I + (Real.sqrt 2 + 1) * err ∧
      (3 + Real.sqrt 2) * m ≤ (4 * m + I) + (Real.sqrt 2 + 1) * err := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.sqrt 2 + 1)
  have internal : (Real.sqrt 2 - 1) * m ≤ I + (Real.sqrt 2 + 1) * err := by
    nlinarith only [hh, congrArg (fun z : ℝ => z * m) hs, congrArg (fun z : ℝ => z * I) hs]
  exact ⟨internal, by linarith only [internal]⟩

/-- Charging the two designated input registers gives the local-target factoring coefficient. -/
theorem local_target_factoring_sqrt_two_bound (W s n err : ℝ) (hw : W = s + 2 * n)
    (h : (3 + Real.sqrt 2) * n ≤ W + err) :
    (1 + Real.sqrt 2) * n ≤ s + err := by
  linarith

/-- Two translated product constraints give a quadratic equation in the first coordinate. -/
theorem translated_modular_hyperbola_quadratic {R : Type*} [CommRing R] (x y a b c N : R)
    (h₁ : x * y = N) (h₂ : (x + a) * (y + b) = N + c) :
    b * x ^ 2 + (a * b - c) * x + N * a = 0 := by
  linear_combination x * h₂ - (x + a) * h₁

/-- Distinct rows of a test family require distinct messages from any correct stripe encoder. -/
theorem coupled_stripe_row_injection_cost {A T : Type*} [Fintype A] (k : ℕ)
    (msg : A → Fin (2 ^ k)) (test : A → T → Bool) (decode : Fin (2 ^ k) → T → Bool)
    (ok : ∀ a t, test a t = decode (msg a) t)
    (sep : ∀ a b, a ≠ b → ∃ t, test a t ≠ test b t) : Fintype.card A ≤ 2 ^ k := by
  have inj : Function.Injective msg := by
    intro a b h
    by_contra ne
    obtain ⟨t, ht⟩ := sep a b ne
    exact ht (by rw [ok, ok, h])
  simpa using Fintype.card_le_of_injective msg inj

/-- Summing stripe demands charges each delivered bit and each stripe credit once. -/
theorem coupled_stripe_wire_ledger {ι : Type*} [Fintype ι] (t b I : ℕ) (bits credit : ι → ℕ)
    (hc : ∀ i, t * b ≤ bits i + credit i) (budget : ∑ i, bits i ≤ I) :
    Fintype.card ι * (t * b) ≤ I + ∑ i, credit i := by
  calc
    _ = ∑ _i : ι, t * b := by simp
    _ ≤ ∑ i, (bits i + credit i) := sum_le_sum fun i _ => hc i
    _ = (∑ i, bits i) + ∑ i, credit i := sum_add_distrib
    _ ≤ _ := Nat.add_le_add_right budget _

/-- Integer dot product of two finite coordinate vectors. -/
def intVecDot {d : ℕ} (x y : Fin d → ℤ) : ℤ := ∑ i, x i * y i

/-- Polarization expresses the mixed difference through the four pairwise dot products. -/
theorem four_view_dot_product_polarization {d : ℕ} (x y X Y : Fin d → ℤ) :
    intVecDot (x - X) (y - Y) = intVecDot x y + intVecDot X Y - intVecDot x Y - intVecDot X y := by
  unfold intVecDot
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

/-- With equal vector sums the mixed difference is the negative squared distance. -/
theorem four_view_dot_product_neg_squares {d : ℕ} (x y X Y : Fin d → ℤ) (hs : x + y = X + Y) :
    intVecDot (x - X) (y - Y) = -(∑ i, (x i - X i) ^ 2) := by
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have h := congrFun hs i
  simp only [Pi.add_apply] at h
  simp only [Pi.sub_apply]
  rw [show y i - Y i = -(x i - X i) by omega]
  ring

/-- Equal vector sums and zero mixed difference determine both integer vectors. -/
theorem four_view_dot_product_rigidity {d : ℕ} (x y X Y : Fin d → ℤ)
    (hs : x + y = X + Y) (hz : intVecDot (x - X) (y - Y) = 0) : x = X ∧ y = Y := by
  rw [four_view_dot_product_neg_squares x y X Y hs, neg_eq_zero] at hz
  have zero_sq := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i - X i))).mp hz
  have ex : x = X := by
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (zero_sq i (mem_univ i)))
  exact ⟨ex, add_left_cancel (ex ▸ hs)⟩

end WireBounds

end

end ShorResearch
