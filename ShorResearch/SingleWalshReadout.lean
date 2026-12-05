import ShorResearch.ReadoutPhaseTransition
import ShorResearch.ReadoutLowerBounds

/-!
# Single Walsh characters under the finite-grid order law

The forward Walsh Fourier transform is normalized by the grid size. The
characteristic function of the probability law uses the opposite sign and
has value one at zero. Both signed lifts of a frequency are retained.
-/

namespace ShorResearch.SingleWalshReadout

open Finset ShorResearch.ScatteredReadout ShorResearch.ReadoutPhaseTransition
open private chi_eq marginal_sum run_bounds maskWord mask_length mask_count wordMass
  word_as_norm avg_at_integer list_amgm pairedSlope slope_nonneg from
  ShorResearch.ReadoutPhaseTransition

private abbrev generator (r : ℕ) := Multiplicative.ofAdd (1 : ZMod r)

private theorem generator_order (r : ℕ) : orderOf (generator r) = r := ZMod.addOrderOf_one r

/-- The finite-grid order law for a generator of the cyclic group of order `r`. -/
noncomputable def shorOrderLaw (m r : ℕ) : ℕ → ℝ := shorProb (generator r) (2 ^ m)

/-- Odd orders in the upper half of the dyadic order window. -/
def oddOrders (n : ℕ) : Finset ℕ :=
  (Ioc (2 ^ (n-1)) (2 * 2 ^ (n-1))).filter (fun r => Odd r)

/-- Maximum divisor count of a positive integer strictly below the grid size. -/
noncomputable def maxDivisorCount (Q : ℕ) : ℕ := (Ico 1 Q).sup fun d => d.divisors.card

/-- Sparse Walsh Fourier norm bound, with the empty word assigned cost one. -/
noncomputable def walshL1Upper (m w : ℕ) : ℝ := (2 * (1 + (m : ℝ) / w)) ^ w

private theorem law_mass (m r : ℕ) : ∑ y ∈ range (2^m), shorOrderLaw m r y = 1 :=
  shorProb_sum_eq_one _ (by positivity)

private theorem law_nonneg (m r y : ℕ) : 0 ≤ shorOrderLaw m r y := shorProb_nonneg _ _ _

private theorem grid_sum {Q : ℕ} [NeZero Q] {A : Type*} [AddCommMonoid A]
    (f : ZMod Q → A) : ∑ y, f y = ∑ i ∈ range Q, f (i : ZMod Q) := by
  cases Q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    change ∑ y : Fin (q+1), f y = _
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    congr 1
    exact (ZMod.natCast_zmod_val (n := q+1) i).symm

private noncomputable def phase (Q : ℕ) [NeZero Q] : AddChar (ZMod Q) ℂ :=
  AddChar.zmodChar Q (Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)).pow_eq_one

private theorem phase_nat {Q : ℕ} [NeZero Q] (a : ℕ) :
    phase Q a = Complex.exp (2 * Real.pi * Complex.I * a / Q) := by
  rw [phase, AddChar.zmodChar_apply', ← Complex.exp_nat_mul]
  congr 1
  ring

private theorem phase_neg_nat {Q : ℕ} [NeZero Q] (a : ℕ) :
    phase Q (-(a : ZMod Q)) = Complex.exp (-(2 * Real.pi * Complex.I * a / Q)) := by
  rw [AddChar.map_neg_eq_inv, phase_nat, Complex.exp_neg]

private theorem phase_sum {Q : ℕ} [NeZero Q] (a : ZMod Q) :
    ∑ d, phase Q (d*a) = if a = 0 then (Q : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · simpa [phase, ha] using AddChar.sum_mulShift a
      (AddChar.zmodChar_primitive_of_primitive_root Q (Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)))

private noncomputable def coeff {Q : ℕ} [NeZero Q] (f : ZMod Q → ℂ) (d : ZMod Q) :=
  (∑ y, f y * phase Q (-(d*y))) / (Q : ℂ)

private theorem inversion {Q : ℕ} [NeZero Q] (f : ZMod Q → ℂ) (y : ZMod Q) :
    ∑ d, coeff f d * phase Q (d*y) = f y := by
  simp only [coeff, div_mul_eq_mul_div, ← sum_div, sum_mul, mul_assoc,
    ← AddChar.map_add_eq_mul, ← sub_eq_neg_add, ← mul_sub]
  rw [sum_comm]
  simp only [← mul_sum, phase_sum, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq]
  simp [NeZero.ne Q]

private noncomputable def word (S : Finset ℕ) (y : ℕ) : ℝ := walshSign S (readBits S y)

private theorem word_abs (S : Finset ℕ) (y : ℕ) : |word S y| = 1 := by
  simp [word, walshSign]

/-- Normalized cyclic Fourier transform of the sign of a Walsh word. -/
noncomputable def walshFourier (m : ℕ) (S : Finset ℕ) : ZMod (2^m) → ℂ :=
  coeff fun y => (word S y.val : ℂ)

/-- Real characteristic function of the finite-grid order law, with both triangular lifts. -/
noncomputable def shorFourierCoeff (m r : ℕ) (d : ZMod (2^m)) : ℝ :=
  (if r ∣ d.val then ((2^m - d.val : ℕ) : ℝ) / (2:ℝ)^m else 0) +
  (if r ∣ 2^m - d.val then (d.val : ℝ) / (2:ℝ)^m else 0)

private theorem char_eq (m r : ℕ) (d : ZMod (2^m)) :
    (shorFourierCoeff m r d : ℂ) = shorCharFunc (generator r) (2^m) d.val := by
  rw [shor_char_func_eq _ (by positivity) (ZMod.val_lt d).le]
  simp only [← orderOf_dvd_iff_pow_eq_one, generator_order, shorFourierCoeff]
  split_ifs <;> push_cast <;> ring

private theorem char_sum (m r : ℕ) (d : ZMod (2^m)) :
    ∑ y, (shorOrderLaw m r y.val : ℂ) * phase (2^m) (d*y) = shorFourierCoeff m r d := by
  rw [char_eq, grid_sum]
  apply sum_congr rfl
  intro y hy
  rw [ZMod.val_natCast_of_lt (mem_range.mp hy)]
  conv_lhs => arg 2; rw [← ZMod.natCast_zmod_val d, ← Nat.cast_mul, phase_nat]
  rfl

private theorem bias_fourier (m r : ℕ) (S : Finset ℕ) :
    (walshBias m (shorOrderLaw m r) S : ℂ) =
      ∑ d, walshFourier m S d * (shorFourierCoeff m r d : ℂ) := by
  simp only [← char_sum, mul_sum]
  rw [sum_comm]
  have term (y : ZMod (2^m)) :
      ∑ d, walshFourier m S d * (shorOrderLaw m r y.val * phase (2^m) (d*y)) =
        (shorOrderLaw m r y.val : ℂ) * word S y.val := by
    rw [← inversion (fun z : ZMod (2^m) => (word S z.val : ℂ)) y, mul_sum]
    apply sum_congr rfl
    intro d _
    unfold walshFourier
    ring
  rw [sum_congr rfl (fun y _ => term y), grid_sum]
  simp only [walshBias, Complex.ofReal_sum, Complex.ofReal_mul]
  apply sum_congr rfl
  intro y hy
  rw [ZMod.val_natCast_of_lt (mem_range.mp hy)]
  rfl


private theorem cylinder_iff {m y : ℕ} (hy : y < 2^m) {S V : Finset ℕ} (hV : V ⊆ S) :
    cylinderIndicator m S (fun j => decide (j ∈ V)) y =
      if readBits S y = V then 1 else 0 := by
  simp only [cylinderIndicator, hy, true_and]
  congr 1
  apply propext
  constructor
  · intro h
    ext j
    by_cases hj : j ∈ S
    · simp [readBits, hj, h j hj]
    · simp [readBits, hj, show j ∉ V from fun hv => hj (hV hv)]
  · rintro rfl j hj
    simp [readBits, hj]

private theorem fourier_cylinders (m : ℕ) (S : Finset ℕ) (d : ZMod (2^m)) :
    walshFourier m S d = ∑ V ∈ S.powerset, (walshSign S V : ℂ) *
      cylinderFourierCoeff m S (fun j => decide (j ∈ V)) d.val := by
  unfold walshFourier coeff cylinderFourierCoeff
  rw [grid_sum]
  simp only [← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [ZMod.val_natCast_of_lt (mem_range.mp hy)]
  conv_lhs => arg 2; rw [← ZMod.natCast_zmod_val d, ← Nat.cast_mul, phase_neg_nat]
  push_cast
  rw [sum_eq_single (readBits S y)]
  · rw [cylinder_iff (V := readBits S y) (mem_range.mp hy) (filter_subset ..), ite_eq_left rfl]
    simp [word]
  · intro V hV hne
    rw [cylinder_iff (mem_range.mp hy) (mem_powerset.mp hV), ite_eq_right (Ne.symm hne)]
    simp
  · simp [mem_powerset, readBits]

private theorem fourier_zero {m : ℕ} {S : Finset ℕ} (hs : S ⊆ range m) (hne : S.Nonempty) :
    walshFourier m S 0 = 0 := by
  rw [fourier_cylinders]
  simp only [ZMod.val_zero, cylinderFourierCoeff_zero S hs rfl, ← sum_mul, ← Complex.ofReal_sum]
  have hz : ∑ V ∈ S.powerset, walshSign S V = 0 := by
    have hterm (V : Finset ℕ) (hV : V ∈ S.powerset) : walshSign S V = ∏ _j ∈ V, (-1 : ℝ) := by
      rw [walshSign, ← prod_sdiff (mem_powerset.mp hV)]
      simp +contextual [prod_congr rfl (fun j (hj : j ∈ S \ V) =>
        ite_eq_right (mem_sdiff.mp hj).2 : ∀ j ∈ S \ V, (if j ∈ V then (-1:ℝ) else 1) = 1)]
    rw [sum_congr rfl hterm, ← prod_one_add]
    simp [hne.ne_empty]
  simp [hz]

private theorem sign_abs (S V : Finset ℕ) : |walshSign S V| = 1 := by simp [walshSign]

-- At zero translation the unpaired leading run costs one. Only the runs paired
-- with active bits enter the arithmetic mean, so its denominator is the weight.
private theorem cylinder_run_cost {m : ℕ} {S : Finset ℕ} (hs : S ⊆ range m) (hne : S.Nonempty)
    (v : ℕ → Bool) : ∑ d ∈ range (2^m), ‖cylinderFourierCoeff m S v d‖ ≤
      (1 + (m : ℝ) / S.card)^S.card := by
  obtain ⟨t,L,hl,hsum,h⟩ := run_bounds (maskWord S m)
  rw [mask_length] at hsum
  rw [mask_count, filter_mem_eq_inter, inter_eq_right.mpr hs] at hl
  have hmass := h 0
  simp only [wordMass, mask_length, add_zero, word_as_norm m S hs v, avg_at_integer, one_mul] at hmass
  let cost (n : ℕ) := 1 + pairedSlope * n
  have hmean := list_amgm (L.map cost) (by simpa [hl] using card_pos.mpr hne) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    dsimp [cost]
    have := slope_nonneg
    positivity)
  have hslope : pairedSlope ≤ 1 := by
    unfold pairedSlope
    rw [div_le_one Real.pi_pos]
    have ha : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hb : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hpi := Real.sin_le (Real.pi_div_two_pos.le)
    rw [Real.sin_pi_div_two] at hpi
    linarith [mul_le_mul ha hb (Real.log_nonneg (by norm_num)) (by norm_num)]
  have hcost (l : List ℕ) : (l.map cost).sum ≤ (l.length : ℝ) + l.sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, cost]
      linarith [mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg (α := ℝ) a)]
  have hm : (L.sum : ℝ) ≤ m := by exact_mod_cast (show L.sum ≤ m by omega)
  have hw : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
  rw [List.length_map, hl] at hmean
  refine hmass.trans (hmean.trans (pow_le_pow_left₀ ?_ ?_ _))
  · apply div_nonneg _ hw.le
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    have := slope_nonneg
    dsimp [cost]
    positivity
  · rw [div_le_iff₀ hw, add_mul, div_mul_cancel₀ _ hw.ne', one_mul]
    have hL := hcost L
    rw [hl] at hL
    exact hL.trans (add_le_add_right hm _)

/-- The cyclic Fourier norm of a nonempty word of weight `w` is at most `[2(1+m/w)]^w`. -/
theorem walsh_fourier_l1_le_run_prod {m : ℕ} {S : Finset ℕ} (hs : S ⊆ range m)
    (hne : S.Nonempty) :
    ∑ d, ‖walshFourier m S d‖ ≤ (2 : ℝ)^S.card * (1 + (m : ℝ) / S.card)^S.card := by
  calc
    _ ≤ ∑ d : ZMod (2^m), ∑ V ∈ S.powerset,
        ‖cylinderFourierCoeff m S (fun j => decide (j ∈ V)) d.val‖ := by
      apply sum_le_sum
      intro d _
      rw [fourier_cylinders]
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, sign_abs, one_mul] using
        norm_sum_le S.powerset (fun V => (walshSign S V : ℂ) *
          cylinderFourierCoeff m S (fun j => decide (j ∈ V)) d.val)
    _ = ∑ V ∈ S.powerset, ∑ d ∈ range (2^m),
        ‖cylinderFourierCoeff m S (fun j => decide (j ∈ V)) d‖ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro V _
      rw [grid_sum]
      exact sum_congr rfl fun d hd => by rw [ZMod.val_natCast_of_lt (mem_range.mp hd)]
    _ ≤ _ := by simpa using sum_le_sum (s := S.powerset) fun V _ =>
        cylinder_run_cost hs hne (fun j => decide (j ∈ V))

private theorem coeff_nonneg (m r : ℕ) (d : ZMod (2^m)) : 0 ≤ shorFourierCoeff m r d := by
  unfold shorFourierCoeff
  split_ifs <;> positivity

private theorem divisor_column {Q : ℕ} (R : Finset ℕ) {d : ℕ} (hd : d ∈ Ico 1 Q) :
    (∑ r ∈ R, if r ∣ d then (1 : ℝ) else 0) ≤ maxDivisorCount Q := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
  refine (card_le_card ?_).trans (le_sup (f := fun j : ℕ => j.divisors.card) hd)
  intro r hr
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2, by have := (mem_Ico.mp hd).1; omega⟩

private theorem coeff_column {m : ℕ} (R : Finset ℕ) {d : ZMod (2^m)} (hd : d ≠ 0) :
    ∑ r ∈ R, shorFourierCoeff m r d ≤ 2 * (maxDivisorCount (2^m) : ℝ) := by
  have ht := ZMod.val_lt d
  have hp : 0 < d.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero d).mp hd)
  have hQ : (0 : ℝ) < 2^m := by positivity
  have hb (a : ℕ) (ha : a ≤ 2^m) : (a : ℝ) / 2^m ≤ 1 := by
    rw [div_le_one hQ]
    exact_mod_cast ha
  calc
    _ ≤ ∑ r ∈ R, ((if r ∣ d.val then (1:ℝ) else 0) + (if r ∣ 2^m-d.val then 1 else 0)) := by
      apply sum_le_sum
      intro r _
      unfold shorFourierCoeff
      gcongr <;> split_ifs <;> first | exact le_rfl | exact hb _ ht.le | exact hb _ (Nat.sub_le ..)
    _ ≤ _ := by
      rw [sum_add_distrib, two_mul]
      exact add_le_add (divisor_column R (mem_Ico.mpr ⟨hp,ht⟩))
        (divisor_column R (mem_Ico.mpr ⟨by omega, by omega⟩))

/-- Divisor counting bounds the unnormalized second moment of one nonconstant character. -/
theorem singleWalsh_sq_mean_le_l1 (n : ℕ) {S : Finset ℕ} (hs : S ⊆ range (2*n))
    (hne : S.Nonempty) :
    ∑ r ∈ oddOrders n, (walshBias (2*n) (shorOrderLaw (2*n) r) S)^2 ≤
      2 * (maxDivisorCount (2^(2*n)) : ℝ) * ∑ d, ‖walshFourier (2*n) S d‖ := by
  let m := 2*n
  let F := walshFourier m S
  let B (r : ℕ) := walshBias m (shorOrderLaw m r) S
  have small (r : ℕ) : |B r| ≤ 1 := by
    rw [← law_mass m r]
    change |∑ y ∈ _, shorOrderLaw m r y * word S y| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [abs_mul, abs_of_nonneg (law_nonneg ..), word_abs, mul_one]
  have bound (r : ℕ) : B r ^ 2 ≤ ∑ d, ‖F d‖ * shorFourierCoeff m r d := by
    calc
      _ ≤ |B r| := by nlinarith [sq_abs (B r), mul_nonneg (abs_nonneg (B r)) (sub_nonneg.mpr (small r))]
      _ = ‖∑ d, F d * (shorFourierCoeff m r d : ℂ)‖ := by
        rw [← bias_fourier, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coeff_nonneg ..)]
          using norm_sum_le univ (fun d => F d * (shorFourierCoeff m r d : ℂ))
  refine (sum_le_sum fun r (_ : r ∈ oddOrders n) => bound r).trans ?_
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro d _
  rw [← mul_sum, mul_comm (2 * _)]
  by_cases hd : d = 0
  · simp [hd, F, m, fourier_zero hs hne]
  · exact mul_le_mul_of_nonneg_left (coeff_column _ hd) (norm_nonneg _)

/-- The mean square bias of a sparse character, including the order-window normalization. -/
theorem singleWalsh_sparse_bound (n : ℕ) {S : Finset ℕ} (hs : S ⊆ range (2*n)) (hne : S.Nonempty) :
    (1 / ((oddOrders n).card : ℝ)) * ∑ r ∈ oddOrders n, (walshBias (2*n) (shorOrderLaw (2*n) r) S)^2 ≤
      (2 * maxDivisorCount (2^(2*n)) / ((oddOrders n).card : ℝ)) * walshL1Upper (2*n) S.card := by
  have h := (singleWalsh_sq_mean_le_l1 n hs hne).trans
    (mul_le_mul_of_nonneg_left (walsh_fourier_l1_le_run_prod hs hne) (by positivity))
  simpa only [walshL1Upper, mul_pow, div_eq_mul_inv, one_mul, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (oddOrders n).card))

/-- Two arbitrary bit positions cost at most the square of the grid depth plus two. -/
theorem singleWalsh_twoBit_bound (n : ℕ) {S : Finset ℕ} (hs : S ⊆ range (2*n)) (hw : S.card = 2) :
    (1 / ((oddOrders n).card : ℝ)) * ∑ r ∈ oddOrders n, (walshBias (2*n) (shorOrderLaw (2*n) r) S)^2 ≤
      2 * maxDivisorCount (2^(2*n)) * ((2*n : ℕ) + 2 : ℝ)^2 / (oddOrders n).card := by
  refine (singleWalsh_sparse_bound n hs (card_pos.mp (by omega))).trans_eq ?_
  rw [walshL1Upper, hw]
  push_cast
  ring


private theorem window_image (s : ℕ) :
    oddOrders (s+2) = (range (2^s)).image (fun i => 2*2^s + 2*i + 1) := by
  ext r
  simp only [oddOrders, show s+2-1 = s+1 by omega, pow_succ, mem_filter, mem_Ioc, mem_image, mem_range]
  constructor
  · rintro ⟨⟨hl, hu⟩, ⟨i, hi⟩⟩
    exact ⟨i-2^s, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨2^s+i, by omega⟩⟩

private theorem window_card (s : ℕ) : (oddOrders (s+2)).card = 2^s := by
  rw [window_image, card_image_of_injective _ (by intro i j h; dsimp at h; omega), card_range]

private theorem window_scale (n : ℕ) : (1 / ((oddOrders n).card : ℝ)) ≤ 4 * (2:ℝ)^(-(n:ℝ)) := by
  rcases n with _ | (_ | s)
  · rw [show oddOrders 0 = ∅ by decide]
    norm_num
  · rw [show oddOrders 1 = ∅ by decide]
    norm_num
  · rw [show s+1+1 = s+2 by omega, window_card, Real.rpow_neg (by norm_num)]
    push_cast
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_add, Real.rpow_natCast, pow_add]
    field_simp
    norm_num

private theorem sparse_scale {m w k : ℕ} (hk : 0 < k) (hw : k*w ≤ m) :
    walshL1Upper m w ≤ (2*(1+(k:ℝ))) ^ ((m:ℝ)/k) := by
  rcases w with _ | w
  · simp only [walshL1Upper, pow_zero]
    apply Real.one_le_rpow
    · linarith [Nat.cast_nonneg (α := ℝ) k]
    · positivity
  let u : ℝ := w+1
  have hu : 0 < u := by dsimp [u]; positivity
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let x : ℝ := (m:ℝ)/k/u
  have hx : 1 ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ hu, one_mul, le_div_iff₀ hk']
    simpa only [u, ← Nat.cast_succ, ← Nat.cast_mul, Nat.cast_le, mul_comm] using hw
  have hbern := one_add_mul_self_le_rpow_one_add (s := 1 + 2*(k:ℝ)) (by linarith) hx
  have he : (k:ℝ)*x = m/u := by dsimp [x]; field_simp
  have hh : 2 * (1 + (m:ℝ)/u) ≤ (2*(1+(k:ℝ)))^x := by
    rw [show 2*(1+(k:ℝ)) = 1+(1+2*k) by ring, ← he]
    linarith
  have h := pow_le_pow_left₀ (by positivity) hh (w+1)
  rw [← Real.rpow_mul_natCast (by positivity)] at h
  simpa only [walshL1Upper, Nat.cast_succ, ← show x*u = (m:ℝ)/k by
    dsimp [x]; exact div_mul_cancel₀ _ hu.ne', u] using h

private theorem base_scale {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : a^2 ≤ (2:ℝ)^k) {x : ℝ} (hx : 0 ≤ x) :
    a^x ≤ (2:ℝ)^((k:ℝ)*x/2) := by
  have h := Real.rpow_le_rpow (sq_nonneg a) hk (show 0 ≤ x/2 by positivity)
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha, ← Real.rpow_natCast 2 k,
    ← Real.rpow_mul (by norm_num)] at h
  convert h using 2 <;> push_cast <;> ring

/-- Weight at most one forty-second of the depth gives decay exponent `29/84 > 14/41`. -/
theorem singleWalsh_light_bound (n : ℕ) {S : Finset ℕ} (hs : S ⊆ range (2*n)) (hne : S.Nonempty)
    (hw : 42*S.card ≤ 2*n) :
    (1 / ((oddOrders n).card : ℝ)) * ∑ r ∈ oddOrders n, (walshBias (2*n) (shorOrderLaw (2*n) r) S)^2 ≤
      8 * maxDivisorCount (2^(2*n)) * (2:ℝ)^((-29:ℝ)*(2*n)/84) ∧ (14/41 : ℝ) < 29/84 := by
  refine ⟨(singleWalsh_sparse_bound n hs hne).trans ?_, by norm_num⟩
  have ha := sparse_scale (by decide : 0 < 42) hw
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one, Nat.reduceMul] at ha
  have hb := base_scale (a := 2*(1+42)) (by norm_num) (k := 13) (by norm_num)
    (x := (2*(n:ℝ))/42) (by positivity)
  norm_num only [show (2*(1+42):ℝ) = 86 by norm_num] at hb
  have h := mul_le_mul (window_scale n) (ha.trans hb) (by unfold walshL1Upper; positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(maxDivisorCount (2^(2*n)):ℝ) by positivity)
  rw [show (4*(2:ℝ)^(-(n:ℝ)))*(2:ℝ)^((13:ℝ)*(2*n/42)/2) =
      4*(2:ℝ)^((-29:ℝ)*(2*n)/84) by rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring] at hh
  convert hh using 1 <;> ring

/-! ## Collision lower bounds -/

private def ramp (Q r d : ℕ) : ℝ := if r ∣ d then ((Q:ℝ)-d) else 0

-- Removing the first interval of width r leaves the same squared ramp at Q-r.
-- The cubic lower bound closes under this recurrence with slack r³.
private theorem ramp_energy (Q r : ℕ) (hr : 0 < r) :
    2 * (Q:ℝ)^3 ≤ 3*r*(2 * (∑ d ∈ range Q, (ramp Q r d)^2) - (Q:ℝ)^2) := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    by_cases hQ : r ≤ Q
    · let q := Q-r
      have he : Q = r+q := by dsimp [q]; omega
      have hrec := ih q (by dsimp [q]; omega)
      have step : ∑ d ∈ range Q, (ramp Q r d)^2 = (Q:ℝ)^2 + ∑ d ∈ range q, (ramp q r d)^2 := by
        conv_lhs => rw [he, sum_range_add]
        congr 1
        · rw [sum_eq_single 0]
          · simp [ramp, he]
          · intro i hi hn
            have hnd : ¬r ∣ i := fun hd => (mem_range.mp hi).not_ge (Nat.le_of_dvd (by omega) hd)
            simp [ramp, hnd]
          · simp [hr]
        · apply sum_congr rfl
          intro d _
          simp [ramp, add_sub_add_left_eq_sub]
      rw [step, he, Nat.cast_add]
      nlinarith only [hrec, pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]
    · by_cases hz : Q = 0
      · simp [hz]
      have h0 := single_le_sum (fun i (_ : i ∈ range Q) => sq_nonneg (ramp Q r i))
        (mem_range.mpr (show 0 < Q by omega))
      rw [show ramp Q r 0 = Q by simp [ramp]] at h0
      have hQr : (Q:ℝ) ≤ r := by exact_mod_cast (by omega : Q ≤ r)
      nlinarith only [mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) r),
        mul_le_mul_of_nonneg_right hQr (sq_nonneg (Q:ℝ)), pow_nonneg (Nat.cast_nonneg (α := ℝ) Q) 3]

private theorem reflected_sum {A : Type*} [AddCommGroup A] (f : ℕ → A) (Q : ℕ) :
    (∑ d ∈ range Q, f (Q-d)) + f 0 = (∑ d ∈ range Q, f d) + f Q := by
  rw [← sum_range_succ, ← sum_range_reflect (fun d => f (Q-d)) Q]
  have he : (∑ d ∈ range Q, f (Q-(Q-1-d))) = ∑ d ∈ range Q, f (d+1) :=
    sum_congr rfl fun d hd => congrArg f (by have := mem_range.mp hd; omega)
  rw [he, ← sum_range_succ']

private theorem law_collision (m r : ℕ) (hr : 0 < r) :
    2 / (3*(r:ℝ)) ≤ ∑ y ∈ range (2^m), shorOrderLaw m r y ^ 2 := by
  let Q := 2^m
  have hp : 0 < Q := by dsimp [Q]; positivity
  have hQ : (0:ℝ) < Q := by exact_mod_cast hp
  have hR : (0:ℝ) < r := by exact_mod_cast hr
  let f (d : ℕ) := (ramp Q r d)^2
  have point (d : ℕ) (hd : d ∈ range Q) :
      f d + f (Q-d) ≤ (Q:ℝ)^2 * ‖shorCharFunc (generator r) Q d‖^2 := by
    have hd' := (mem_range.mp hd).le
    have eqc : shorCharFunc (generator r) Q d =
        (((ramp Q r d + ramp Q r (Q-d))/Q : ℝ) : ℂ) := by
      rw [shor_char_func_eq _ hp hd']
      simp only [← orderOf_dvd_iff_pow_eq_one, generator_order, ramp, Nat.cast_sub hd']
      split_ifs <;> push_cast <;> ring
    rw [eqc, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hQ.ne')]
    have hn (i : ℕ) (hi : i ≤ Q) : 0 ≤ ramp Q r i := by
      unfold ramp
      split_ifs <;> first | exact le_rfl | exact sub_nonneg.mpr (by exact_mod_cast hi)
    dsimp [f]
    nlinarith [mul_nonneg (hn d hd') (hn (Q-d) (Nat.sub_le Q d))]
  have hsum := sum_le_sum point
  rw [sum_add_distrib, ← mul_sum] at hsum
  have href := reflected_sum f Q
  have hzero : f 0 = (Q:ℝ)^2 := by simp [f, ramp]
  have hend : f Q = 0 := by simp [f, ramp]
  rw [hzero, hend, add_zero] at href
  have hparse := ReadoutLowerBounds.full_grid_parseval (generator r) m
  change _ ≤ ∑ y ∈ range Q, shorProb (generator r) Q y ^ 2
  rw [hparse]
  change 2/(3*(r:ℝ)) ≤ (Q:ℝ)⁻¹ * _
  rw [← div_eq_inv_mul, div_le_div_iff₀ (by positivity) hQ]
  apply le_of_mul_le_mul_left (a := (Q:ℝ)^2) _ (by positivity)
  have henergy := ramp_energy Q r hr
  change 2*(Q:ℝ)^3 ≤ 3*r*(2*(∑ d ∈ range Q, f d)-(Q:ℝ)^2) at henergy
  nlinarith only [henergy, mul_le_mul_of_nonneg_left hsum hR.le, congrArg (· * (r:ℝ)) href]

/-- Every mask retains at least the full-grid collision mass, scaled by its assignment count.
The inequality also holds for even orders and for masks containing redundant positions. -/
theorem marginalChiSq_ge_two_pow_div_order_sub_one (m : ℕ) {r : ℕ} (hr : 0 < r) (F : Finset ℕ) :
    (2:ℝ)^(F.card+1) / (3*r) ≤ 1 + marginalChiSq m (shorOrderLaw m r) F := by
  let p := shorOrderLaw m r
  have hf (v : Finset ℕ) : marginalProb m (fun y => (p y)^2) F v ≤ marginalProb m p F v ^ 2 := by
    let f (y : ℕ) := if readBits F y = v then p y else 0
    have hn (y : ℕ) : 0 ≤ f y := by dsimp [f]; split_ifs <;> first | exact law_nonneg .. | exact le_rfl
    change _ ≤ (∑ y ∈ range (2^m), f y)^2
    rw [sq, sum_mul]
    apply sum_le_sum
    intro y hy
    have h := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => hn i) hy) (hn y)
    simpa [f, sq, apply_ite (fun x : ℝ => x * x)] using h
  have hh := sum_le_sum fun v (_ : v ∈ F.powerset) => hf v
  rw [marginal_sum] at hh
  rw [chi_eq _ _ (law_mass m r), pow_succ]
  have h := mul_le_mul_of_nonneg_left ((law_collision m r hr).trans hh) (by positivity : 0 ≤ (2:ℝ)^F.card)
  linarith only [h, mul_div_assoc ((2:ℝ)^F.card) 2 (3*r)]

/-- At half density the lowest eighth of the odd-order window forces mean chi-square at least `5/216`. -/
theorem oddWindow_halfDensity_chiSq_ge_five_over_216 {n : ℕ} (hn : 5 ≤ n) {F : Finset ℕ}
    (hk : F.card = n) :
    (5/216 : ℝ) ≤ (1 / ((oddOrders n).card : ℝ)) *
      ∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
  let K := 2^s
  let f (i : ℕ) := 16*K + 2*i + 1
  let X (r : ℕ) := marginalChiSq (2*(5+s)) (shorOrderLaw (2*(5+s)) r) F
  have hK : 0 < K := by dsimp [K]; positivity
  have hwin : oddOrders (5+s) = (range (8*K)).image f := by
    rw [show 5+s = (s+3)+2 by omega, window_image, pow_add]
    norm_num [f,K,mul_comm, mul_left_comm, mul_assoc]
    congr 1
    funext i
    ring
  have hinj : Function.Injective f := by intro i j he; dsimp [f] at he; omega
  have hl (i : ℕ) (hi : i ∈ range K) : (5/27:ℝ) ≤ X (f i) := by
    have h := marginalChiSq_ge_two_pow_div_order_sub_one (2*(5+s)) (r := f i) (by dsimp [f]; omega) F
    rw [hk, show 5+s+1 = s+6 by omega, pow_add] at h
    have he : (2:ℝ)^s = K := by simp [K]
    rw [he, div_le_iff₀ (by dsimp [f]; positivity)] at h
    have hf : f i ≤ 18*K := by have := mem_range.mp hi; dsimp [f]; omega
    have hpos : (0:ℝ) < f i := by dsimp [f]; positivity
    change _ ≤ (1+X (f i)) * _ at h
    have hlow : (32/27 : ℝ)*(3*(f i:ℝ)) ≤ K*64 := by
      have hf' : (f i:ℝ) ≤ 18*K := by exact_mod_cast hf
      linarith
    have hle := le_of_mul_le_mul_right (hlow.trans (by norm_num at h; exact h)) (by positivity : 0 < 3*(f i:ℝ))
    linarith
  have hall : ∑ i ∈ range K, X (f i) ≤ ∑ i ∈ range (8*K), X (f i) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => by unfold X marginalChiSq; positivity
  change _ ≤ _ * ∑ r ∈ oddOrders (5+s), X r
  rw [hwin, card_image_of_injective _ hinj, card_range, sum_image (fun _ _ _ _ he => hinj he),
    one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have hh := (sum_le_sum hl).trans hall
  simp only [sum_const, card_range, nsmul_eq_mul] at hh
  push_cast
  linarith


/-! ## Additive autocorrelation on low-bit residue classes -/

/-- Exact additive autocorrelation on the cyclic readout grid. -/
noncomputable def additiveAutocorr (m r : ℕ) (t : ZMod (2^m)) : ℝ :=
  ∑ y : ZMod (2^m), shorOrderLaw m r y.val * shorOrderLaw m r (y+t).val

private theorem sum_blocks {A : Type*} [AddCommMonoid A] (K L : ℕ) (f : ℕ → A) :
    ∑ y ∈ range (K*L), f y = ∑ a ∈ range L, ∑ j ∈ range K, f (a+j*L) := by
  rw [sum_comm]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    simp [add_comm]

private theorem signed_lift {m r : ℕ} {d : ZMod (2^m)} (hd : shorFourierCoeff m r d ≠ 0) :
    ∃ z : ℤ, (z : ZMod (2^m)) = d ∧ z.natAbs < 2^m ∧ (r:ℤ) ∣ z := by
  have ht := ZMod.val_lt d
  by_cases h : r ∣ d.val
  · exact ⟨d.val, by simp, ht, by exact_mod_cast h⟩
  have hb : r ∣ 2^m-d.val := by contrapose! hd; simp [shorFourierCoeff, h, hd]
  have hp : d.val ≠ 0 := fun he => h (he ▸ dvd_zero _)
  refine ⟨-((2^m-d.val : ℕ) : ℤ), ?_, by simpa using (show 2^m-d.val < 2^m by omega), ?_⟩
  · rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub ht.le, ZMod.natCast_self, zero_sub, neg_neg,
      ZMod.natCast_zmod_val]
  · exact dvd_neg.mpr (by exact_mod_cast hb)

private theorem law_coeff_lift {m r : ℕ} {d : ZMod (2^m)}
    (hd : coeff (fun y : ZMod (2^m) => (shorOrderLaw m r y.val : ℂ)) d ≠ 0) :
    ∃ z : ℤ, (z : ZMod (2^m)) = d ∧ z.natAbs < 2^m ∧ (r:ℤ) ∣ z := by
  have hn : shorFourierCoeff m r (-d) ≠ 0 := by
    intro h
    apply hd
    simp only [coeff, ← neg_mul, char_sum, h, Complex.ofReal_zero, zero_div]
  obtain ⟨z,hz,hl,hr⟩ := signed_lift hn
  exact ⟨-z, by simp [hz], by simpa using hl, dvd_neg.mpr hr⟩

-- Each nonzero coefficient has a signed lift of magnitude less than Q. If the
-- sum of two lifts survives the coset average, both r and Q/L divide it.
private theorem pair_no_alias {m b r : ℕ} (hb : b ≤ m) (ho : Odd r) (hr : 2*2^b ≤ r)
    {d e : ZMod (2^m)} (hd : coeff (fun y : ZMod (2^m) => (shorOrderLaw m r y.val : ℂ)) d ≠ 0)
    (he : coeff (fun y : ZMod (2^m) => (shorOrderLaw m r y.val : ℂ)) e ≠ 0)
    (hc : (d+e)*(2^b:ℕ) = 0) : d+e = 0 := by
  obtain ⟨z, hz, hzb, hzr⟩ := law_coeff_lift hd
  obtain ⟨w, hw, hwb, hwr⟩ := law_coeff_lift he
  let K := 2^(m-b)
  let L := 2^b
  have hQ : K*L = 2^m := by dsimp [K,L]; rw [← pow_add, Nat.sub_add_cancel hb]
  have hL : 0 < L := by dsimp [L]; positivity
  have hmod : (((z+w)*L : ℤ) : ZMod (2^m)) = 0 := by push_cast; simpa only [hz,hw] using hc
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hmod
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, ← hQ] at hdiv
  have hk : K ∣ (z+w).natAbs := (Nat.mul_dvd_mul_iff_right hL).mp hdiv
  have hkr : K.Coprime r := ho.coprime_two_left.pow_left _
  have hprod := hkr.mul_dvd_of_dvd_of_dvd hk (show r ∣ (z+w).natAbs from
    Int.natAbs_dvd_natAbs.mpr (dvd_add hzr hwr))
  have hlt : (z+w).natAbs < K*r := by
    have hle := Nat.mul_le_mul_left K hr
    change K*(2*L) ≤ K*r at hle
    rw [show K*(2*L) = 2*(K*L) by ring, hQ] at hle
    have := Int.natAbs_add_le z w
    omega
  have hzero : z+w = 0 := by
    by_contra hn
    exact hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hprod)
  rw [← hz, ← hw, ← Int.cast_add, hzero, Int.cast_zero]

private theorem subgroup_sum {Q K L : ℕ} [NeZero Q] (hQ : K*L = Q) (s : ZMod Q) :
    ∑ j ∈ range K, phase Q (s*(j:ℕ)*L) = if s*L = 0 then (K:ℂ) else 0 := by
  let z := phase Q (s*L)
  have hpow (j : ℕ) : phase Q (s*(j:ℕ)*L) = z^j := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    congr 1
    ring
  rw [sum_congr rfl fun j _ => hpow j]
  split_ifs with hs
  · simp [z,hs]
  · have hprim := AddChar.zmodChar_primitive_of_primitive_root Q (Complex.isPrimitiveRoot_exp Q (NeZero.ne Q))
    have hn : z ≠ 1 := mt ((hprim.zmod_char_eq_one_iff Q _).mp) hs
    have he : z^K = 1 := by
      rw [← hpow, mul_assoc, ← Nat.cast_mul, hQ, ZMod.natCast_self, mul_zero, AddChar.map_zero_eq_one]
    exact (mul_eq_zero.mp ((geom_sum_mul z K).trans (by rw [he, sub_self]))).resolve_right (sub_ne_zero.mpr hn)

private theorem pair_coset {m b r : ℕ} (hb : b ≤ m) (ho : Odd r) (hr : 2*2^b ≤ r)
    (a t : ZMod (2^m)) :
    (2:ℝ)^b * ∑ j ∈ range (2^(m-b)), shorOrderLaw m r (a+j*(2^b:ℕ)).val *
      shorOrderLaw m r (a+j*(2^b:ℕ)+t).val = additiveAutocorr m r t := by
  let K := 2^(m-b)
  let L := 2^b
  let Q := 2^m
  have hQ : K*L = Q := by dsimp [K,L,Q]; rw [← pow_add, Nat.sub_add_cancel hb]
  let P (y : ZMod Q) : ℂ := shorOrderLaw m r y.val
  let C := coeff P
  let W (d e : ZMod Q) := C d * C e * phase Q (e*t)
  have expand (y : ZMod Q) : P y * P (y+t) = ∑ d, ∑ e, W d e * phase Q ((d+e)*y) := by
    rw [← inversion P y, ← inversion P (y+t), sum_mul]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    simp only [W,C,add_mul,mul_add,AddChar.map_add_eq_mul]
    ring
  have term (d e : ZMod Q) :
      (L:ℂ) * ∑ j ∈ range K, W d e * phase Q ((d+e)*(a+j*(L:ℕ))) =
        ∑ y : ZMod Q, W d e * phase Q ((d+e)*y) := by
    rw [← mul_sum]
    rw [← mul_sum, show (∑ y : ZMod Q, phase Q ((d+e)*y)) = _ from
      (sum_congr rfl (fun y _ => congrArg (phase Q) (mul_comm (d+e) y))).trans (phase_sum (d+e))]
    simp only [mul_add, ← mul_assoc (d+e), AddChar.map_add_eq_mul, ← mul_sum, subgroup_sum hQ]
    by_cases h : d+e = 0
    · simp [h, ← hQ, Nat.cast_mul]
      ring
    · rw [ite_eq_right h]
      by_cases hc : (d+e)*(L:ℕ) = 0
      · by_cases hd : C d = 0
        · simp [W,hd]
        · have he : C e = 0 := by by_contra he; exact h (pair_no_alias hb ho hr hd he hc)
          simp [W,he]
      · simp [hc]
  have total : (L:ℂ) * ∑ j ∈ range K, P (a+j*(L:ℕ))*P (a+j*(L:ℕ)+t) = ∑ y, P y * P (y+t) := by
    simp_rw [expand]
    rw [sum_comm (s := range K), sum_comm (s := univ) (f := fun y d : ZMod Q => ∑ e, _), mul_sum]
    apply sum_congr rfl
    intro d _
    rw [sum_comm (s := range K), sum_comm (s := univ) (f := fun y e : ZMod Q => W d e * _), mul_sum]
    exact sum_congr rfl fun e _ => term d e
  unfold P at total
  unfold additiveAutocorr
  exact_mod_cast total

/-- A low-bit XOR shift has exactly the mean additive autocorrelation of its residue-class shifts. -/
theorem oddOrder_xor_autocorr_eq_avg_additive {m b r z : ℕ} (hb : b ≤ m) (ho : Odd r)
    (hr : 2*2^b ≤ r) (hz : z < 2^b) :
    ∑ y : Fin (2^m), shorOrderLaw m r y.val * shorOrderLaw m r (y.val ^^^ z) =
      (1 / (2:ℝ)^b) * ∑ a : Fin (2^b),
        additiveAutocorr m r (((a.val ^^^ z : ℕ) : ZMod (2^m)) - a.val) := by
  let L := 2^b
  let K := 2^(m-b)
  have hQ : K*L = 2^m := by dsimp [K,L]; rw [← pow_add, Nat.sub_add_cancel hb]
  rw [Fin.sum_univ_eq_sum_range (fun y => shorOrderLaw m r y * shorOrderLaw m r (y ^^^ z)),
    Fin.sum_univ_eq_sum_range (fun a => additiveAutocorr m r (((a ^^^ z : ℕ) : ZMod (2^m))-a))]
  conv_lhs => rw [← hQ, sum_blocks]
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  have h := pair_coset hb ho hr (a:ZMod (2^m)) (((a ^^^ z : ℕ) : ZMod (2^m))-a)
  rw [← h, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]
  apply sum_congr rfl
  intro j hj
  have hlim (a' : ℕ) (ha' : a' < L) : a' + j*L < 2^m := by
    have hh := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (mem_range.mp hj))
    rw [Nat.succ_mul, hQ] at hh
    omega
  have hx : a ^^^ z < L := Nat.xor_lt_two_pow (mem_range.mp ha) hz
  have he : (a+j*L) ^^^ z = (a ^^^ z)+j*L := by
    have eqn := Nat.mod_add_div ((a+j*L) ^^^ z) L
    simp only [L, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt hz, Nat.add_mul_div_right _ _ (by positivity : 0 < 2^b),
      Nat.div_eq_of_lt (mem_range.mp ha), Nat.div_eq_of_lt hz, zero_add, Nat.xor_zero] at eqn
    simpa only [mul_comm] using eqn.symm
  rw [he]
  have e₁ : (a:ZMod (2^m)) + j*(L:ℕ) = ((a+j*L:ℕ) : ZMod (2^m)) := by push_cast; rfl
  have e₂ : (a:ZMod (2^m)) + j*(L:ℕ) + (((a ^^^ z : ℕ) : ZMod (2^m))-a) =
      (((a ^^^ z)+j*L : ℕ) : ZMod (2^m)) := by push_cast; ring
  rw [e₁, ZMod.val_natCast_of_lt (hlim a (mem_range.mp ha)), ← e₁, e₂, ZMod.val_natCast_of_lt (hlim _ hx)]


/-! ## Fourier sampling for a translated interval -/

open private norm_dirichletNorm_le_left norm_dirichletNorm_le_right harmonic_sum_le_one_add_log
  from ShorResearch.ScatteredReadout

private noncomputable def kernel (Q : ℕ) [NeZero Q] (d y : ℕ) : ℂ :=
  phase Q (-((d*y : ℕ) : ZMod Q))

private noncomputable def transform (Q : ℕ) [NeZero Q] (f : ℕ → ℂ) (d : ℕ) : ℂ :=
  (∑ y ∈ range Q, f y * kernel Q d y) / Q

private theorem fourier_nat (m : ℕ) (S : Finset ℕ) (d : ℕ) :
    walshFourier m S (d : ℕ) = transform (2^m) (fun y => (word S y : ℂ)) d := by
  rw [walshFourier, coeff, grid_sum, transform]
  congr 1
  apply sum_congr rfl
  intro y hy
  simp only [kernel, Nat.cast_mul, ZMod.val_natCast_of_lt (mem_range.mp hy)]

private theorem kernel_split {Q : ℕ} [NeZero Q] (d y z : ℕ) :
    kernel Q d (y+z) = kernel Q d y * kernel Q d z := by
  simp only [kernel, mul_add, Nat.cast_add, neg_add, AddChar.map_add_eq_mul]

private theorem kernel_scale {Q H : ℕ} [NeZero Q] [NeZero H] {D : ℕ} (hQ : D*H = Q) (q y : ℕ) :
    kernel Q (D*q) y = kernel H q y := by
  unfold kernel
  rw [phase_neg_nat, phase_neg_nat]
  push_cast
  congr 2
  have hD : (D:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul (hQ ▸ NeZero.ne Q))
  rw [← hQ, Nat.cast_mul]
  field_simp

private theorem period_reduce {Q H : ℕ} [NeZero Q] [NeZero H] {D : ℕ} (hQ : D*H = Q)
    (f : ℕ → ℂ) (hf : ∀ s ∈ range H, ∀ j ∈ range D, f (s+j*H) = f s) (d : ℕ) :
    transform Q f d = if D ∣ d then transform H f (d/D) else 0 := by
  have hD : 0 < D := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hQ ▸ NeZero.ne Q))
  have hg : (∑ j ∈ range D, kernel Q d (j*H)) = if D ∣ d then (D:ℂ) else 0 := by
    have h := subgroup_sum hQ (-(d:ZMod Q))
    have ht : (-(d:ZMod Q))*(H:ℕ) = 0 ↔ D ∣ d := by
      rw [neg_mul, neg_eq_zero, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← hQ,
        Nat.mul_dvd_mul_iff_right (NeZero.pos H)]
    simp only [ht] at h
    simpa only [kernel, Nat.cast_mul, neg_mul, mul_assoc] using h
  rw [transform]
  conv_lhs => arg 1; rw [← show range (D*H) = range Q from congrArg range hQ, sum_blocks]
  have he (s : ℕ) (hs : s ∈ range H) :
      ∑ j ∈ range D, f (s+j*H) * kernel Q d (s+j*H) =
        f s * kernel Q d s * (if D ∣ d then (D:ℂ) else 0) := by
    rw [← hg, mul_sum]
    exact sum_congr rfl fun j hj => by rw [hf s hs j hj, kernel_split, mul_assoc]
  rw [sum_congr rfl he, ← sum_mul]
  split_ifs with h
  · obtain ⟨q,rfl⟩ := h
    simp only [Nat.mul_div_cancel_left _ hD, kernel_scale hQ, transform]
    rw [show (Q:ℂ) = D*H by exact_mod_cast hQ.symm]
    field_simp [Nat.cast_ne_zero.mpr hD.ne']
  · simp

private theorem transform_energy {T : ℕ} [NeZero T] (u : ℕ → ℂ) (hu : ∀ a, ‖u a‖ = 1) :
    ∑ a ∈ range T, ‖transform T u a‖^2 = 1 := by
  let z := Complex.exp (2*Real.pi*Complex.I/T)
  have hz : IsPrimitiveRoot z T := Complex.isPrimitiveRoot_exp T (NeZero.ne T)
  have he (a y : ℕ) : kernel T a y = (z⁻¹ ^ a)^y := by
    rw [kernel, AddChar.map_neg_eq_inv, phase, AddChar.zmodChar_apply', pow_mul]
    simp [z]
  have hp := OddCycle.discrete_parseval hz.inv (NeZero.pos T) u
  simp only [hu, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hp
  simp only [transform, norm_div, Complex.norm_natCast, div_pow, he, ← sum_div]
  rw [div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne T))), one_mul, sq]
  exact (div_eq_iff (by exact_mod_cast NeZero.ne T)).mp hp

private theorem word_period {b ℓ : ℕ} {v : Finset ℕ} (hv : v ⊆ Ico b (b+ℓ))
    (s j : ℕ) (hs : s < 2^(b+ℓ)) : word v (s+j*2^(b+ℓ)) = word v s := by
  unfold word
  congr 1
  apply filter_congr
  intro i hi
  rw [show s+j*2^(b+ℓ) = 2^(b+ℓ)*j+s by ring, Nat.testBit_two_pow_mul_add j hs,
    ite_eq_left (mem_Ico.mp (hv hi)).2]

private theorem word_block {b ℓ : ℕ} {v : Finset ℕ} (hv : v ⊆ Ico b (b+ℓ))
    (s a : ℕ) (hs : s < 2^b) : word v (s+a*2^b) = word v (a*2^b) := by
  unfold word
  congr 1
  apply filter_congr
  intro i hi
  have hlo := (mem_Ico.mp (hv hi)).1
  simp [show s+a*2^b = 2^b*a+s by ring, Nat.testBit_two_pow_mul_add a hs, hlo.not_gt,
    Nat.testBit_mul_two_pow, hlo]

private theorem kernel_mod {T : ℕ} [NeZero T] (j a y : ℕ) :
    kernel T (a+j*T) y = kernel T a y := by simp [kernel]

private theorem block_transform {b ℓ : ℕ} {v : Finset ℕ} (hv : v ⊆ Ico b (b+ℓ))
    (q a j : ℕ) (hq : q = a+j*2^ℓ) :
    transform (2^(b+ℓ)) (fun y => (word v y : ℂ)) q =
      transform (2^ℓ) (fun y => (word v (y*2^b) : ℂ)) a *
      ((∑ s ∈ range (2^b), kernel (2^(b+ℓ)) q s) / ((2^b:ℕ):ℂ)) := by
  let H := 2^(b+ℓ)
  let L := 2^b
  let T := 2^ℓ
  have hH : T*L = H := by simp [T,L,H,pow_add,mul_comm]
  have he (i : ℕ) : kernel H q (i*L) = kernel T a i := by
    rw [show kernel H q (i*L) = kernel H (L*q) i by unfold kernel; congr 3; ring]
    rw [kernel_scale ((mul_comm L T).trans hH), hq, kernel_mod]
  unfold transform
  conv_lhs => arg 1; rw [← show range (T*L) = range (2^(b+ℓ)) from congrArg range hH, sum_blocks]
  have term (s : ℕ) (hs : s ∈ range L) :
      ∑ i ∈ range T, (word v (s+i*L) : ℂ) * kernel H q (s+i*L) =
        (∑ i ∈ range T, (word v (i*L) : ℂ) * kernel T a i) * kernel H q s := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [word_block hv _ _ (mem_range.mp hs), kernel_split, he]
    ring
  rw [sum_congr rfl term, ← mul_sum]
  change _ / (H:ℂ) = _ / (T:ℂ) * (_ / (L:ℂ))
  rw [show (H:ℂ) = T*L by exact_mod_cast hH.symm]
  ring

private noncomputable def envelope (L j : ℕ) : ℝ := 1 / ((j:ℝ)+1) + 1 / ((L-j:ℕ):ℝ)

private theorem envelope_nonneg (L j : ℕ) : 0 ≤ envelope L j := by unfold envelope; positivity

private theorem envelope_mass (b : ℕ) : ∑ j ∈ range (2^b), envelope (2^b) j ≤ 2*(1+(b:ℝ)) := by
  let L := 2^b
  let f (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hh := harmonic_sum_le_one_add_log L (show 1 ≤ L by exact Nat.one_le_two_pow)
  rw [sum_Ico_eq_sum_range] at hh
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hh
  have hsum : ∑ j ∈ range L, f j ≤ 1+b := by
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    simp only [L,Nat.cast_pow,Nat.cast_ofNat, Real.log_pow] at hh
    simpa only [f,add_comm] using hh.trans (add_le_add_right
      (show (b:ℝ)*Real.log 2 ≤ b by nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) b)]) 1)
  have href : ∑ j ∈ range L, 1/((L-j:ℕ):ℝ) = ∑ j ∈ range L, f j := by
    rw [← sum_range_reflect f L]
    exact sum_congr rfl fun j hj => by
      dsimp [f]
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, show L-1-j+1 = L-j by have := mem_range.mp hj; omega]
  change ∑ j ∈ range L, (f j + _) ≤ _
  rw [sum_add_distrib, href]
  linarith

private theorem kernel_envelope {L T : ℕ} [NeZero (T*L)] (hL : 0 < L) (hT : 0 < T)
    {j a : ℕ} (hj : j < L) (ha : a < T) :
    ‖(∑ s ∈ range L, kernel (T*L) (a+j*T) s) / (L:ℂ)‖ ≤ envelope L j := by
  let x : ℝ := (a+j*T : ℕ) / ((T:ℝ)*L)
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hx : x*L = j + (a:ℝ)/T := by dsimp [x]; push_cast; field_simp; ring
  have frac : (a:ℝ)/T < 1 := (div_lt_one hT').mpr (by exact_mod_cast ha)
  have hpos : 0 ≤ (a:ℝ)/T := by positivity
  have he : (∑ s ∈ range L, kernel (T*L) (a+j*T) s) / (L:ℂ) = starRingEnd ℂ (dirichletNorm L x) := by
    rw [dirichletNorm, map_div₀, map_sum, Complex.conj_natCast]
    congr 1
    apply sum_congr rfl
    intro s _
    rw [kernel, phase_neg_nat, ← Complex.exp_conj]
    congr 1
    dsimp [x]
    push_cast
    simp only [map_mul, map_div₀, map_add, map_ofNat, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [he, Complex.norm_conj]
  have hleft : 0 ≤ 1/((j:ℝ)+1) := by positivity
  have hright : 0 ≤ 1/((L-j:ℕ):ℝ) := by positivity
  unfold envelope
  by_cases hhalf : x ≤ 1/2
  · by_cases hj0 : j = 0
    · simp only [hj0, Nat.cast_zero, zero_add, div_one] at *
      linarith [norm_dirichletNorm_le_one hL x]
    · have hj1 : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
      have hxp : 0 < x := by nlinarith only [hx,hj1,hpos,hL']
      have hh := norm_dirichletNorm_le_left hL hxp hhalf
      refine hh.trans ((one_div_le_one_div_of_le (by positivity) ?_).trans (le_add_of_nonneg_right hright))
      linarith
  · by_cases ht : j+1 = L
    · rw [show L-j = 1 by omega]
      norm_num only [Nat.cast_one, div_one]
      linarith [norm_dirichletNorm_le_one hL x]
    · have hjl : (j:ℝ)+2 ≤ L := by exact_mod_cast (show j+2 ≤ L by omega)
      have hx1 : x < 1 := by nlinarith only [hx,frac,hjl,hL']
      have hh := norm_dirichletNorm_le_right hL (le_of_not_ge hhalf) hx1
      rw [Nat.cast_sub hj.le]
      refine hh.trans ((one_div_le_one_div_of_le (by linarith) ?_).trans (le_add_of_nonneg_left hleft))
      linarith


private noncomputable def cutCoeff (m r : ℕ) (d : ZMod (2^m)) : ℝ :=
  if d = 0 then 0 else shorFourierCoeff m r d

private theorem cut_nonneg (m r : ℕ) (d : ZMod (2^m)) : 0 ≤ cutCoeff m r d := by
  unfold cutCoeff
  split_ifs <;> first | exact le_rfl | exact coeff_nonneg ..

private theorem cut_column {m : ℕ} (R : Finset ℕ) (d : ZMod (2^m)) :
    ∑ r ∈ R, cutCoeff m r d ≤ 2*(maxDivisorCount (2^m):ℝ) := by
  by_cases hd : d = 0
  · simp [hd, cutCoeff]
  · simpa only [cutCoeff, ite_eq_right hd] using coeff_column R hd

private theorem cut_le_one (m r : ℕ) (d : ZMod (2^m)) : cutCoeff m r d ≤ 1 := by
  have h := norm_shorCharFunc_le_one (generator r) (by positivity : 0 < 2^m) (ZMod.val_lt d).le
  rw [← char_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coeff_nonneg ..)] at h
  unfold cutCoeff
  split_ifs <;> linarith

-- Unwrapping a frequency in one cell gives three possible multiples of Q to
-- subtract. For each multiple, coprimality fixes the sample index modulo r,
-- and the cell width T ≤ 2r leaves at most two representatives.
private theorem cell_row {m r D T : ℕ} (u : ZMod (2^m)) (hr : 0 < r) (hT : T ≤ 2*r)
    (hcop : D.Coprime r) (hDT : D*T ≤ 2^m) :
    ∑ a ∈ range T, cutCoeff m r (u+(D*a:ℕ)) ≤ 6 := by
  let Q := 2^m
  let cell (s : ℕ) := (range T).filter fun a => ((u.val+D*a : ℕ) : ZMod r) = (s*Q:ℕ)
  have small (s : ℕ) : (cell s).card ≤ 2 := by
    have hi : Set.MapsTo (fun a : ℕ => a/r) (cell s) (range 2) := by
      intro a ha
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr ((mem_range.mp (mem_filter.mp ha).1).trans_le hT))
    refine (card_le_card_of_injOn _ hi ?_).trans_eq (card_range 2)
    intro a ha b hb he
    have eqn := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    simp only [Nat.cast_add, Nat.cast_mul, add_right_inj] at eqn
    have hm := (ZMod.natCast_eq_natCast_iff' a b r).mp (((ZMod.isUnit_iff_coprime D r).mpr hcop).mul_left_cancel eqn)
    have h₁ := Nat.mod_add_div a r
    change a/r = b/r at he
    rw [hm, he, Nat.mod_add_div] at h₁
    exact h₁.symm
  have cover (a : ℕ) (ha : a ∈ range T) (hn : cutCoeff m r (u+(D*a:ℕ)) ≠ 0) :
      ∃ s ∈ range 3, a ∈ cell s := by
    let x := u.val + D*a
    let y := x % Q
    let k := x / Q
    have hx : x < 2*Q := by
      have hu := ZMod.val_lt u
      have hmul := (Nat.mul_le_mul_left D (mem_range.mp ha).le).trans hDT
      dsimp [x,Q]
      omega
    have hk : k < 2 := (Nat.div_lt_iff_lt_mul (by dsimp [Q]; positivity)).mpr hx
    have hy : y ≤ Q := (Nat.mod_lt _ (by dsimp [Q]; positivity)).le
    have hval : (u+(D*a:ℕ)).val = y := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    have hcases : r ∣ y ∨ r ∣ Q-y := by
      by_contra! h
      apply hn
      unfold cutCoeff
      split_ifs
      · rfl
      · dsimp only [Q] at h
        simp only [shorFourierCoeff, hval, ite_eq_right h.1, ite_eq_right h.2, add_zero]
    have hcast : (x : ZMod r) = (y:ZMod r) + k*Q := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
      exact congrArg (fun i : ℕ => (i:ZMod r)) (show x = y+k*Q by rw [mul_comm k, Nat.mod_add_div])
    rcases hcases with h | h
    · refine ⟨k, mem_range.mpr (by omega), mem_filter.mpr ⟨ha, ?_⟩⟩
      rw [(ZMod.natCast_eq_zero_iff ..).mpr h, zero_add] at hcast
      simpa only [Nat.cast_mul] using hcast
    · refine ⟨k+1, mem_range.mpr (by omega), mem_filter.mpr ⟨ha, ?_⟩⟩
      have he := (ZMod.natCast_eq_zero_iff ..).mpr h
      rw [Nat.cast_sub hy, sub_eq_zero] at he
      change (x:ZMod r) = _
      rw [hcast, ← he]
      push_cast
      ring
  calc
    _ ≤ ∑ a ∈ range T, ∑ s ∈ range 3, if a ∈ cell s then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro a ha
      by_cases hn : cutCoeff m r (u+(D*a:ℕ)) = 0
      · rw [hn]
        positivity
      · obtain ⟨s,hs,hc⟩ := cover a ha hn
        refine (cut_le_one ..).trans ?_
        have hh := single_le_sum (f := fun i => if a ∈ cell i then (1:ℝ) else 0)
          (fun _ _ => by positivity) hs
        simpa only [ite_eq_left hc] using hh
    _ ≤ _ := by
      rw [sum_comm]
      have hh (s : ℕ) : (∑ a ∈ range T, if a ∈ cell s then (1:ℝ) else 0) ≤ 2 := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show cell s ⊆ range T from filter_subset ..)]
        simpa only [sum_const, nsmul_eq_mul, mul_one] using (show ((cell s).card : ℝ) ≤ 2 by exact_mod_cast small s)
      exact (sum_le_sum (s := range 3) fun s _ => hh s).trans_eq (by norm_num)

private theorem weighted_sq {ι : Type*} (S : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * f i)^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i*(f i)^2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul S hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun _ _ => le_of_eq (by ring))

-- First apply weighted Cauchy–Schwarz within each cell, using the six-sample
-- row bound. Summing over orders then uses the divisor bound on each column.
private theorem interval_sampling {ι : Type*} (R : Finset ι) (L T : ℕ) (E U : ℕ → ℝ)
    (c : ι → ℕ → ℕ → ℝ) (hE : ∀ j, 0 ≤ E j)
    (hc : ∀ r j a, 0 ≤ c r j a) (hrow : ∀ r ∈ R, ∀ j, ∑ a ∈ range T, c r j a ≤ 6)
    {D : ℝ} (hcol : ∀ j a, ∑ r ∈ R, c r j a ≤ 2*D)
    (energy : ∑ a ∈ range T, (U a)^2 = 1) :
    (∑ r ∈ R, (∑ j ∈ range L, E j * ∑ a ∈ range T, c r j a * U a)^2) ≤
      12*D*(∑ j ∈ range L, E j)^2 := by
  let g (r : ι) (j : ℕ) := ∑ a ∈ range T, c r j a * U a
  have inner (j : ℕ) : ∑ r ∈ R, (g r j)^2 ≤ 12*D := by
    calc
      _ ≤ ∑ r ∈ R, 6 * ∑ a ∈ range T, c r j a * (U a)^2 := by
        apply sum_le_sum
        intro r hr
        exact (weighted_sq _ _ _ (fun a _ => hc r j a)).trans
          (mul_le_mul_of_nonneg_right (hrow r hr j) (sum_nonneg fun a _ => mul_nonneg (hc ..) (sq_nonneg _)))
      _ = 6 * ∑ a ∈ range T, (∑ r ∈ R, c r j a) * (U a)^2 := by
        rw [← mul_sum, sum_comm]
        simp only [sum_mul]
      _ ≤ 6 * ∑ a ∈ range T, (2*D)*(U a)^2 := by
        gcongr with a
        exact hcol j a
      _ = _ := by rw [← mul_sum, energy]; ring
  calc
    _ ≤ ∑ r ∈ R, (∑ j ∈ range L, E j) * ∑ j ∈ range L, E j * (g r j)^2 :=
      sum_le_sum fun r _ => weighted_sq _ E (g r) (fun j _ => hE j)
    _ = (∑ j ∈ range L, E j) * ∑ j ∈ range L, E j * ∑ r ∈ R, (g r j)^2 := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ (∑ j ∈ range L, E j) * ∑ j ∈ range L, E j * (12*D) := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun j _ => hE j)
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (inner j) (hE j)
    _ = _ := by rw [← sum_mul]; ring


private theorem cut_sum (m r : ℕ) (f : ZMod (2^m) → ℂ) :
    ∑ d ∈ (univ : Finset (ZMod (2^m))).erase 0, (shorFourierCoeff m r d : ℂ)*f d =
      ∑ d, (cutCoeff m r d : ℂ)*f d := by
  rw [← add_sum_erase _ (fun d => (cutCoeff m r d : ℂ)*f d) (mem_univ 0)]
  simp only [cutCoeff, ite_true, Complex.ofReal_zero, zero_mul, zero_add]
  exact sum_congr rfl fun d hd => by rw [ite_eq_right (mem_erase.mp hd).1]

-- Periodicity kills the frequencies off the D-spaced grid. Write each remaining
-- grid index as a+jT to separate the interval spectrum from the Dirichlet weight.
private theorem sample_interval {m b ℓ : ℕ} (hbm : b+ℓ ≤ m) {v : Finset ℕ} (hv : v ⊆ Ico b (b+ℓ))
    (g : ZMod (2^m) → ℂ) (t : ZMod (2^m)) :
    let D := 2^(m-(b+ℓ))
    let T := 2^ℓ
    ∑ d, g d * walshFourier m v (d-t) =
      ∑ j ∈ range (2^b), ∑ a ∈ range T, g (t+(D*(a+j*T):ℕ)) *
        transform (2^(b+ℓ)) (fun y => (word v y : ℂ)) (a+j*T) := by
  dsimp only
  let Q := 2^m
  let H := 2^(b+ℓ)
  let D := 2^(m-(b+ℓ))
  let T := 2^ℓ
  let L := 2^b
  have hQ : D*H = Q := by dsimp [D,H,Q]; rw [← pow_add, Nat.sub_add_cancel hbm]
  have hH : L*T = H := (pow_add 2 b ℓ).symm
  let f (y : ℕ) := (word v y : ℂ)
  have hp (d : ℕ) : walshFourier m v (d:ℕ) = if D ∣ d then transform H f (d/D) else 0 :=
    (fourier_nat m v d).trans (period_reduce hQ f
      (fun s hs j _ => congrArg (fun x : ℝ => (x:ℂ)) (word_period hv s j (mem_range.mp hs))) d)
  have hs := Equiv.sum_comp (Equiv.addLeft t) (fun d => g d * walshFourier m v (d-t))
  simp only [Equiv.coe_addLeft, add_sub_cancel_left] at hs
  rw [← hs, grid_sum]
  rw [← show range (H*D) = range (2^m) from congrArg range ((mul_comm H D).trans hQ), sum_blocks]
  rw [sum_eq_single 0]
  · have hd : 0 < D := by dsimp [D]; positivity
    simp only [zero_add, hp, dvd_mul_left, ite_true, Nat.mul_div_cancel _ hd]
    rw [← show range (L*T) = range H from congrArg range hH, sum_blocks, sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl fun a _ => by rw [mul_comm (a+j*T) D]
  · intro s hs hn
    apply sum_eq_zero
    intro j _
    have hnd : ¬D ∣ s+j*D := by
      intro h
      have hds : D ∣ s := (Nat.dvd_add_iff_left (dvd_mul_left D j)).mpr h
      exact (mem_range.mp hs).not_ge (Nat.le_of_dvd (by omega) hds)
    rw [hp, ite_eq_right hnd, mul_zero]
  · simp [D]

private theorem translated_interval_inside {n b ℓ : ℕ} (hbm : b+ℓ ≤ 2*n) (hℓ : ℓ ≤ n)
    {v : Finset ℕ} (hv : v ⊆ Ico b (b+ℓ)) (t : ZMod (2^(2*n))) :
    ∑ r ∈ oddOrders n, ‖∑ d ∈ (univ : Finset (ZMod (2^(2*n)))).erase 0,
      (shorFourierCoeff (2*n) r d : ℂ)*walshFourier (2*n) v (d-t)‖^2 ≤
      100*((2*n:ℕ)+2:ℝ)^2*maxDivisorCount (2^(2*n)) := by
  let m := 2*n
  let L := 2^b
  let T := 2^ℓ
  let H := 2^(b+ℓ)
  let D := 2^(m-(b+ℓ))
  let U (a : ℕ) := ‖transform T (fun y => (word v (y*L) : ℂ)) a‖
  let E := envelope L
  let c (r j a : ℕ) := cutCoeff m r (t+(D*(a+j*T):ℕ))
  have hQ : D*H = 2^m := by dsimp [D,H]; rw [← pow_add, Nat.sub_add_cancel hbm]
  have hH : T*L = H := by simp [H,L,T,pow_add,mul_comm]
  have hnorm (j a : ℕ) (hj : j ∈ range L) (ha : a ∈ range T) :
      ‖transform H (fun y => (word v y : ℂ)) (a+j*T)‖ ≤ U a * E j := by
    rw [block_transform hv _ a j rfl, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hh := kernel_envelope (L := L) (T := T) (by dsimp [L]; positivity) (by dsimp [T]; positivity)
      (mem_range.mp hj) (mem_range.mp ha)
    simpa only [hH] using hh
  have hrow (r : ℕ) (hr : r ∈ oddOrders n) (j : ℕ) : ∑ a ∈ range T, c r j a ≤ 6 := by
    obtain ⟨hwin,ho⟩ := mem_filter.mp hr
    have hlow := (mem_Ioc.mp hwin).1
    have ht : T ≤ 2*r := by
      have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hℓ
      have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ n-1+1 by omega)
      rw [pow_succ] at h₂
      dsimp [T]
      omega
    have hdt : D*T ≤ 2^m := by
      rw [← hQ, ← hH, ← mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by dsimp [L]; positivity)
    have hh := cell_row (m := m) (D := D) (t+((D*(j*T):ℕ):ZMod (2^m)))
      (Nat.zero_lt_of_lt hlow) ht (ho.coprime_two_left.pow_left _) hdt
    convert hh using 1
    apply sum_congr rfl
    intro a _
    dsimp [c]
    congr 1
    push_cast
    ring
  have henergy : ∑ a ∈ range T, (U a)^2 = 1 := transform_energy _ (fun a => by
    simp only [Complex.norm_real, Real.norm_eq_abs, word_abs])
  have bound := interval_sampling (oddOrders n) L T E U c (envelope_nonneg L)
    (fun _ _ _ => cut_nonneg ..) hrow (fun _ _ => cut_column ..) henergy
  calc
    _ ≤ ∑ r ∈ oddOrders n, (∑ j ∈ range L, E j * ∑ a ∈ range T, c r j a * U a)^2 := by
      apply sum_le_sum
      intro r _
      rw [cut_sum, sample_interval hbm hv]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg ..)]
      change c r j a * _ ≤ _
      rw [mul_left_comm (E j), mul_comm (E j)]
      exact mul_le_mul_of_nonneg_left (hnorm j a hj ha) (cut_nonneg ..)
    _ ≤ _ := bound.trans ?_
  have hh := envelope_mass b
  have hm : (b:ℝ) ≤ (2*n:ℕ) := by exact_mod_cast (show b ≤ 2*n by omega)
  have hsum : ∑ j ∈ range L, E j ≤ 2*((2*n:ℕ)+2:ℝ) := by dsimp only [E,L]; linarith
  have h := pow_le_pow_left₀ (sum_nonneg fun j _ => envelope_nonneg L j) hsum 2
  have hD : (0:ℝ) ≤ maxDivisorCount (2^m) := Nat.cast_nonneg _
  change 12*(maxDivisorCount (2^m):ℝ)*_ ≤ _ * maxDivisorCount (2^m)
  nlinarith only [mul_le_mul_of_nonneg_right h hD, mul_nonneg (sq_nonneg ((2*n:ℕ)+2:ℝ)) hD]


private theorem word_union {A B : Finset ℕ} (h : Disjoint A B) (y : ℕ) :
    word (A ∪ B) y = word A y * word B y := by
  have eval (S : Finset ℕ) : word S y = ∏ j ∈ S, if y.testBit j then (-1:ℝ) else 1 := by
    unfold word walshSign
    exact prod_congr rfl fun j hj => by simp [readBits,hj]
  rw [eval, eval, eval, prod_union h]

private theorem fourier_clip (m : ℕ) (S : Finset ℕ) :
    walshFourier m S = walshFourier m (S ∩ range m) := by
  unfold walshFourier
  congr 1
  funext y
  congr 1
  let A := S ∩ range m
  let B := S \ range m
  have hd : Disjoint A B := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (mem_inter.mp ha).2
  have hab : A ∪ B = S := by ext j; simp only [A,B,mem_union,mem_inter,mem_sdiff]; tauto
  have hb : word B y.val = 1 := by
    apply prod_eq_one
    intro j hj
    have hpos : m ≤ j := by have := (mem_sdiff.mp hj).2; simpa using this
    have hbit := Nat.testBit_eq_false_of_lt ((ZMod.val_lt y).trans_le (Nat.pow_le_pow_right (by decide) hpos))
    simp [readBits, hbit]
  change word S y.val = word A y.val
  conv_lhs => rw [← hab, word_union hd, hb, mul_one]

/-- The nonzero-frequency pairing of an interval word and any cyclic translate has bounded
order energy. Bits beyond the readout grid may be included in the interval. -/
theorem translated_interval_walsh_sum_sq_le {n b ℓ : ℕ} (hℓ : ℓ ≤ n)
    {v : Finset ℕ} (hv : v ⊆ Ico b (b+ℓ)) (t : ZMod (2^(2*n))) :
    ∑ r ∈ oddOrders n, ‖∑ d ∈ (univ : Finset (ZMod (2^(2*n)))).erase 0,
      (shorFourierCoeff (2*n) r d : ℂ)*walshFourier (2*n) v (d-t)‖^2 ≤
      100*((2*n:ℕ)+2:ℝ)^2*maxDivisorCount (2^(2*n)) := by
  let m := 2*n
  let b' := min b m
  let ℓ' := min ℓ (m-b)
  have hb : b'+ℓ' ≤ m := by dsimp [b',ℓ']; omega
  have hsub : v ∩ range m ⊆ Ico b' (b'+ℓ') := by
    intro j hj
    obtain ⟨hvj,hmj⟩ := mem_inter.mp hj
    have h₁ := mem_Ico.mp (hv hvj)
    have h₂ := mem_range.mp hmj
    apply mem_Ico.mpr
    dsimp [b',ℓ']
    omega
  rw [fourier_clip (2*n) v]
  exact translated_interval_inside hb ((min_le_left ..).trans hℓ) hsub t

private theorem coeff_product {Q : ℕ} [NeZero Q] (f g : ZMod Q → ℂ) (d : ZMod Q) :
    coeff (fun y => f y * g y) d = ∑ t, coeff g t * coeff f (d-t) := by
  unfold coeff
  simp only [← mul_div_assoc, ← sum_div]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  conv_lhs => rw [← inversion g y]
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro t _
  have he : phase Q (t*y) * phase Q (-(d*y)) = phase Q (-((d-t)*y)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  change f y * (coeff g t * _) * _ = coeff g t * (f y * _)
  rw [← he]
  ring

private theorem fourier_empty (m : ℕ) (d : ZMod (2^m)) :
    walshFourier m ∅ d = if d = 0 then 1 else 0 := by
  simp only [walshFourier, coeff, word, walshSign, prod_empty, Complex.ofReal_one, one_mul]
  have he (y : ZMod (2^m)) : -(d*y) = y*(-d) := by ring
  simp only [he, phase_sum, neg_eq_zero]
  split_ifs <;> simp

private theorem fourier_cost {m : ℕ} {S : Finset ℕ} (hs : S ⊆ range m) :
    ∑ d, ‖walshFourier m S d‖ ≤ walshL1Upper m S.card := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp [fourier_empty, walshL1Upper, apply_ite norm]
  · simpa only [walshL1Upper, mul_pow] using walsh_fourier_l1_le_run_prod hs h

/-- Squared bias over the odd-order window for a word with arbitrarily positioned exterior bits. -/
theorem singleWalsh_interval_outside_bound {n b ℓ : ℕ} (hℓ : ℓ ≤ n)
    {S : Finset ℕ} (hs : S ⊆ range (2*n)) (hne : S.Nonempty) :
    ∑ r ∈ oddOrders n, (walshBias (2*n) (shorOrderLaw (2*n) r) S)^2 ≤
      100*((2*n:ℕ)+2:ℝ)^2*maxDivisorCount (2^(2*n)) *
        (walshL1Upper (2*n) (S \ Ico b (b+ℓ)).card)^2 := by
  let m := 2*n
  let I := Ico b (b+ℓ)
  let A := S ∩ I
  let B := S \ I
  let W := walshFourier m B
  let V := walshFourier m A
  let C (r : ℕ) (d : ZMod (2^m)) := (shorFourierCoeff m r d : ℂ)
  let Z (r : ℕ) (t : ZMod (2^m)) := ∑ d ∈ univ.erase 0, C r d * V (d-t)
  let K : ℝ := 100*((2*n:ℕ)+2:ℝ)^2*maxDivisorCount (2^m)
  have hconv (d : ZMod (2^m)) : walshFourier m S d = ∑ t, W t * V (d-t) := by
    have hab : A ∪ B = S := by ext j; simp [A,B]; tauto
    have hd : Disjoint A B := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (mem_inter.mp ha).2
    dsimp only [W,V,walshFourier]
    rw [← coeff_product (fun y : ZMod (2^m) => (word A y.val : ℂ)) (fun y => (word B y.val : ℂ)) d]
    congr 1
    funext y
    rw [← Complex.ofReal_mul, ← word_union hd, hab]
  have hbias (r : ℕ) : (walshBias m (shorOrderLaw m r) S : ℂ) = ∑ t, W t * Z r t := by
    rw [bias_fourier, ← add_sum_erase _ _ (mem_univ 0), fourier_zero hs hne, zero_mul, zero_add]
    simp only [hconv, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    dsimp only [Z]
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by dsimp [C]; ring
  have hsingle (t : ZMod (2^m)) : ∑ r ∈ oddOrders n, ‖Z r t‖^2 ≤ K :=
    translated_interval_walsh_sum_sq_le hℓ (v := A) inter_subset_right t
  let M := ∑ t, ‖W t‖
  have hM : 0 ≤ M := sum_nonneg fun _ _ => norm_nonneg _
  have row (r : ℕ) : (walshBias m (shorOrderLaw m r) S)^2 ≤ M * ∑ t, ‖W t‖*‖Z r t‖^2 := by
    calc
      _ = ‖∑ t, W t * Z r t‖^2 := by rw [← hbias, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ (∑ t, ‖W t‖*‖Z r t‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (by
        simpa only [norm_mul] using norm_sum_le univ (fun t => W t * Z r t)) 2
      _ ≤ _ := weighted_sq _ _ _ fun _ _ => norm_nonneg _
  calc
    _ ≤ ∑ r ∈ oddOrders n, M * ∑ t, ‖W t‖*‖Z r t‖^2 := sum_le_sum fun r _ => row r
    _ = M * ∑ t, ‖W t‖ * ∑ r ∈ oddOrders n, ‖Z r t‖^2 := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ M * ∑ t, ‖W t‖ * K := by
      apply mul_le_mul_of_nonneg_left _ hM
      exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hsingle t) (norm_nonneg _)
    _ = K * M^2 := by rw [← sum_mul]; dsimp only [M]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM (fourier_cost (S := B) (sdiff_subset.trans hs)) 2)
      (by dsimp [K]; positivity)

/-- Localizing all but one bit per 144 positions gives exponential mean chi-square decay
at mask density `3/8 > 14/41`, with prefactor `400 (m+2)^2 D_Q`. -/
theorem fixedMask_localized_three_eighths_mean_chiSq {n b ℓ : ℕ} (hℓ : ℓ ≤ n)
    {F : Finset ℕ} (hF : F ⊆ range (2*n)) (hk : 8*F.card ≤ 3*(2*n))
    (hout : 144*(F \ Ico b (b+ℓ)).card ≤ 2*n) :
    (1 / ((oddOrders n).card : ℝ)) *
      ∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
      400*((2*n:ℕ)+2:ℝ)^2 * maxDivisorCount (2^(2*n)) * (2:ℝ)^(-(2*(n:ℝ))/144) := by
  let m := 2*n
  let I := Ico b (b+ℓ)
  let K : ℝ := 100*((2*n:ℕ)+2:ℝ)^2 * maxDivisorCount (2^m)
  let X : ℝ := 2*(n:ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hcast : (m:ℝ) = X := by simp [m,X]
  have bound (S : Finset ℕ) (hS : S ∈ F.powerset.erase ∅) :
      ∑ r ∈ oddOrders n, (walshBias m (shorOrderLaw m r) S)^2 ≤ K * (2:ℝ)^(17*X/144) := by
    obtain ⟨hn,hs⟩ := mem_erase.mp hS
    have hsub := mem_powerset.mp hs
    have hu : 144*(S \ I).card ≤ m :=
      (Nat.mul_le_mul_left _ (card_le_card (sdiff_subset_sdiff_left I hsub))).trans hout
    refine (singleWalsh_interval_outside_bound (b := b) hℓ (hsub.trans hF) (nonempty_iff_ne_empty.mpr hn)).trans
      (mul_le_mul_of_nonneg_left ?_ hK)
    have ha := sparse_scale (by decide : 0 < 144) hu
    rw [hcast] at ha
    norm_num only [Nat.cast_ofNat, Nat.reduceMul] at ha
    have hh := pow_le_pow_left₀ (by unfold walshL1Upper; positivity) ha 2
    have hb := base_scale (a := 290) (by norm_num) (k := 17) (by norm_num) (x := X/144) (by positivity)
    refine hh.trans ((pow_le_pow_left₀ (by positivity) hb 2).trans_eq ?_)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    push_cast
    ring
  have hsum : ∑ r ∈ oddOrders n, marginalChiSq m (shorOrderLaw m r) F ≤
      (2:ℝ)^F.card * (K * (2:ℝ)^(17*X/144)) := by
    simp_rw [marginalChiSq_eq_walsh_sum m _ (law_mass m _) F]
    rw [sum_comm]
    refine (sum_le_sum bound).trans ?_
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (card_le_card (erase_subset ∅ F.powerset)).trans_eq (card_powerset F)
  have hsize : (F.card:ℝ) ≤ 3*X/8 := by
    have h := (show (8:ℝ)*F.card ≤ 3*(m:ℝ) by exact_mod_cast hk)
    rw [hcast] at h
    linarith
  have hz := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hsize
  rw [Real.rpow_natCast] at hz
  have hh := mul_le_mul (window_scale n) (hsum.trans (mul_le_mul_of_nonneg_right hz (by positivity)))
    (sum_nonneg fun r _ => by unfold marginalChiSq; positivity) (by positivity)
  refine hh.trans_eq ?_
  have he : (2:ℝ)^(-(n:ℝ)) * (2:ℝ)^(3*X/8) * (2:ℝ)^(17*X/144) = (2:ℝ)^(-X/144) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    dsimp [X]
    congr 1
    ring
  change _ = 400*((2*n:ℕ)+2:ℝ)^2 * maxDivisorCount (2^m) * (2:ℝ)^(-X/144)
  rw [← he]
  dsimp only [K]
  ring


#print axioms walsh_fourier_l1_le_run_prod
#print axioms singleWalsh_sq_mean_le_l1
#print axioms singleWalsh_sparse_bound
#print axioms singleWalsh_twoBit_bound
#print axioms singleWalsh_light_bound
#print axioms translated_interval_walsh_sum_sq_le
#print axioms singleWalsh_interval_outside_bound
#print axioms fixedMask_localized_three_eighths_mean_chiSq
#print axioms oddOrder_xor_autocorr_eq_avg_additive
#print axioms marginalChiSq_ge_two_pow_div_order_sub_one
#print axioms oddWindow_halfDensity_chiSq_ge_five_over_216

end ShorResearch.SingleWalshReadout
