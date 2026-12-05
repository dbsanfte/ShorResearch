import ShorResearch.SingleWalshReadout
import ShorResearch.ReadoutPhaseTransition

/-!
# Uniform Walsh bounds and hybrid readout bases

A Fourier transform at a real frequency can be lifted one binary digit or one
cyclic block at a time. All transforms below use turns and grid-size normalization.
-/

namespace ShorResearch.UniformWalshAndHybridBasis

open Finset SingleWalshReadout ReadoutPhaseTransition ScatteredReadout
open ReadoutLowerBounds (phase)
open private phase_add phase_int grid_phase phase_norm readout_pi_lt_four from ShorResearch.ReadoutLowerBounds
open private word word_abs grid_sum fourier_nat transform kernel phase_neg_nat sum_blocks
  word_union coeff_column coeff_nonneg fourier_zero bias_fourier window_scale law_mass law_nonneg
  generator coeff coeff_product weighted_sq fourier_empty fourier_cylinders sign_abs
  from ShorResearch.SingleWalshReadout
open private norm_pair grid_norm walsh_orthogonal digitWeight wordWeight wordMass word_step maskWord
  mask_length mask_count word_as_norm run_bounds list_amgm pairedSlope slope_nonneg avg_at_integer
  avg_zero avg_step from ShorResearch.ReadoutPhaseTransition

/-! ## Lifting a Fourier transform through a binary digit -/

private noncomputable def lift (N : ℕ) (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  (∑ y ∈ range N, f y * phase (-x * y / N)) / N

private noncomputable def mass (N : ℕ) (f : ℕ → ℂ) (θ : ℝ) : ℝ :=
  ∑ d ∈ range N, ‖lift N f (d + θ)‖

private theorem walsh_mass (m : ℕ) (S : Finset ℕ) :
    ∑ d, ‖walshFourier m S d‖ = mass (2^m) (fun y => (word S y : ℂ)) 0 := by
  rw [grid_sum]
  apply sum_congr rfl
  intro d _
  simp only [fourier_nat, transform, kernel, phase_neg_nat, lift, add_zero]
  congr 2
  apply sum_congr rfl
  intro y _
  congr 2
  push_cast
  ring

private theorem lift_split {K N : ℕ} (hK : 0 < K) (hN : 0 < N)
    {f u v : ℕ → ℂ} (hf : ∀ a < N, ∀ j < K, f (a+j*N) = u a * v j)
    (i h : ℕ) (θ : ℝ) :
    lift (K*N) f ((h+i*K:ℕ)+θ) =
      lift N u (i+((h:ℝ)+θ)/K) * lift K v (h+θ) := by
  have hk : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have term (a j : ℕ) :
      phase (-((h+i*K:ℕ)+θ) * (a+j*N:ℕ) / ((K:ℝ)*N)) =
        phase (-(i+((h:ℝ)+θ)/K)*a/N) * phase (-(h+θ)*j/K) := by
    have he : -((h+i*K:ℕ)+θ) * (a+j*N:ℕ) / ((K:ℝ)*N) =
        (-(i+((h:ℝ)+θ)/K)*a/N + -(h+θ)*j/K) + ((-(i*j:ℕ):ℤ):ℝ) := by
      push_cast
      field_simp
      ring
    rw [he, phase_add, phase_int, mul_one, phase_add]
  unfold lift
  rw [sum_blocks, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm, mul_comm (N:ℂ), sum_mul]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [hf a (mem_range.mp ha) j (mem_range.mp hj), term]
  ring

private theorem mass_split {K N : ℕ} (hK : 0 < K) (hN : 0 < N)
    {f u v : ℕ → ℂ} (hf : ∀ a < N, ∀ j < K, f (a+j*N) = u a * v j) (θ : ℝ) :
    mass (K*N) f θ = ∑ h ∈ range K, ‖lift K v (h+θ)‖ * mass N u ((h+θ)/K) := by
  unfold mass
  rw [Nat.mul_comm K N, sum_blocks, Nat.mul_comm N K]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [lift_split hK hN hf, norm_mul, mul_comm]

private noncomputable def signDigit (b : Bool) (j : ℕ) : ℂ :=
  if b && j.testBit 0 then -1 else 1

private theorem word_digit (m : ℕ) (S : Finset ℕ) (a : ℕ) (ha : a < 2^m) (j : ℕ) :
    (word (S ∩ range (m+1)) (a+j*2^m) : ℂ) =
      (word (S ∩ range m) a : ℂ) * signDigit (decide (m ∈ S)) j := by
  have he : S ∩ range (m+1) = (S ∩ range m) ∪ (if m ∈ S then {m} else ∅) := by
    ext i
    by_cases h : m ∈ S <;> simp [h, range_add_one]
  have hd : Disjoint (S ∩ range m) (if m ∈ S then {m} else ∅) := by
    split <;> simp
  have hv : word (S ∩ range m) (a+j*2^m) = word (S ∩ range m) a := by
    unfold word
    congr 1
    apply filter_congr
    intro i hi
    rw [show a+j*2^m = 2^m*j+a by ring, Nat.testBit_two_pow_mul_add j ha,
      ite_eq_left (mem_range.mp (mem_inter.mp hi).2)]
  rw [he, word_union hd, hv, Complex.ofReal_mul]
  congr 1
  by_cases h : m ∈ S <;>
    simp [signDigit, h, word, walshSign, readBits, show a+j*2^m = 2^m*j+a by ring,
      Nat.testBit_two_pow_mul_add j ha, apply_ite Complex.ofReal]

private theorem lift_digit (b : Bool) (x : ℝ) :
    ‖lift 2 (signDigit b) x‖ = if b then |Real.sin (Real.pi*x/2)| else |Real.cos (Real.pi*x/2)| := by
  have hp : phase (-x/2) = Complex.exp (-2*((Real.pi*x/2:ℝ):ℂ)*Complex.I) := by
    unfold phase
    congr 1
    push_cast
    ring
  have hn : ‖1 - phase (-x/2)‖ = 2*|Real.sin (Real.pi*x/2)| := by
    rw [norm_sub_rev, phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      show 2*Real.pi*(-x/2)/2 = -(Real.pi*x/2) by ring, Real.sin_neg, abs_mul, abs_neg]
    norm_num
  have hc := norm_pair (Real.pi*x/2)
  rw [← hp] at hc
  have hz : phase 0 = 1 := by simp [phase]
  cases b <;> simp [lift, sum_range_succ, signDigit, hz, ← sub_eq_add_neg, hc, hn]


private noncomputable def walshMass (S : Finset ℕ) (m : ℕ) : ℝ → ℝ :=
  mass (2^m) fun y => (word (S ∩ range m) y : ℂ)

private theorem mass_zero (S : Finset ℕ) (x : ℝ) : walshMass S 0 x = 1 := by
  simp [walshMass, mass, lift, word, walshSign, phase]

private theorem mass_step (S : Finset ℕ) (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    walshMass S (m+1) x =
      (if m ∈ S then Real.sin (Real.pi*x/2) else Real.cos (Real.pi*x/2)) * walshMass S m (x/2) +
      (if m ∈ S then Real.cos (Real.pi*x/2) else Real.sin (Real.pi*x/2)) * walshMass S m ((1+x)/2) := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi*x/2)
    (div_nonneg (mul_nonneg Real.pi_pos.le hx.1) (by norm_num))
    (by linarith only [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le, Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (x := Real.pi*x/2)
    (show Real.pi*x/2 ∈ Set.Icc _ _ from ⟨by nlinarith [mul_nonneg Real.pi_pos.le hx.1, Real.pi_pos],
      by linarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le]⟩)
  unfold walshMass
  rw [pow_succ', mass_split (by decide : 0 < 2) (by positivity)
    (fun a ha j _ => word_digit m S a ha j)]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, lift_digit,
    show Real.pi*(1+x)/2 = Real.pi*x/2+Real.pi/2 by ring,
    Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, abs_neg, abs_of_nonneg hc, abs_of_nonneg hs,
    decide_eq_true_eq, Nat.cast_ofNat]

-- Squaring the sine and cosine sum gives 1 + t. The square centered at 70/53
-- gives the upper tangent, and the chord with slope 105/256 gives the lower bound.
private theorem transfer_bounds {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    let s := Real.sin (Real.pi*x/2)
    let c := Real.cos (Real.pi*x/2)
    let t := Real.sin (Real.pi*x)
    0 ≤ s ∧ 0 ≤ c ∧
      c*(1+2/7*s)+s*(1+2/7*c) ≤ 53/40*(1+2/7*t) ∧
      s*(1+2/7*s)+c*(1+2/7*c) ≤ 53/40*(1+2/7*t) ∧
      21/16*(1+5/16*t) ≤ s*(1+5/16*s)+c*(1+5/16*c) := by
  dsimp only
  let s := Real.sin (Real.pi*x/2)
  let c := Real.cos (Real.pi*x/2)
  let t := Real.sin (Real.pi*x)
  have ht : t = 2*s*c := by
    dsimp [s,c,t]
    conv_lhs => rw [show Real.pi*x = 2*(Real.pi*x/2) by ring, Real.sin_two_mul]
  have hangle : 0 ≤ Real.pi*x/2 := div_nonneg (mul_nonneg Real.pi_pos.le hx.1) (by norm_num)
  have hangle' : Real.pi*x/2 ≤ Real.pi/2 := by linarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le]
  have hs : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi hangle (by linarith [Real.pi_pos])
  have hc : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hangle'⟩
  have hsc : s^2+c^2 = 1 := Real.sin_sq_add_cos_sq _
  have ht0 : 0 ≤ t := ht ▸ by positivity
  have ht1 : t ≤ 1 := Real.sin_le_one _
  have hsq : (s+c)^2 = 1+t := by nlinarith only [ht,hsc]
  have hu : s+c ≤ 53/40-2/7+(53/140)*t := by
    nlinarith only [sq_nonneg (s+c-70/53),hsq]
  have hl : 1+105/256*t ≤ s+c := by
    have h : (1+105/256*t)^2 ≤ (s+c)^2 := by
      nlinarith only [hsq, ht0, mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    exact le_of_sq_le_sq h (add_nonneg hs hc)
  refine ⟨hs,hc,?_,?_,?_⟩
  · change c*(1+2/7*s)+s*(1+2/7*c) ≤ 53/40*(1+2/7*t)
    nlinarith only [hu,ht,ht1]
  · change s*(1+2/7*s)+c*(1+2/7*c) ≤ 53/40*(1+2/7*t)
    nlinarith only [hu,hsc]
  · change 21/16*(1+5/16*t) ≤ s*(1+5/16*s)+c*(1+5/16*c)
    nlinarith only [hl,hsc]

private theorem mass_upper (S : Finset ℕ) (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    walshMass S m x ≤ (53/40:ℝ)^m * (1+2/7*Real.sin (Real.pi*x)) := by
  induction m generalizing x with
  | zero =>
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
      (by linarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le])
    rw [mass_zero, pow_zero, one_mul]
    linarith
  | succ m ih =>
    obtain ⟨hs,hc,h0,h1,_⟩ := transfer_bounds hx
    have ha := ih (x := x/2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hb := ih (x := (1+x)/2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [show Real.pi*(x/2) = Real.pi*x/2 by ring] at ha
    rw [show Real.pi*((1+x)/2) = Real.pi*x/2+Real.pi/2 by ring, Real.sin_add_pi_div_two] at hb
    rw [mass_step S m hx, pow_succ]
    by_cases hm : m ∈ S
    · simp only [hm, ↓reduceIte]
      exact (add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb hc)).trans
        (by convert mul_le_mul_of_nonneg_left h1 (show 0 ≤ (53/40:ℝ)^m by positivity) using 1 <;> ring)
    · simp only [hm, ↓reduceIte]
      exact (add_le_add (mul_le_mul_of_nonneg_left ha hc) (mul_le_mul_of_nonneg_left hb hs)).trans
        (by convert mul_le_mul_of_nonneg_left h0 (show 0 ≤ (53/40:ℝ)^m by positivity) using 1 <;> ring)

/-- Every binary Walsh word satisfies the same elementary cyclic Fourier norm bound. -/
theorem walsh_fourier_l1_le_53_over_40_pow {m : ℕ} {S : Finset ℕ} (hs : S ⊆ range m) :
    ∑ d, ‖walshFourier m S d‖ ≤ (53/40:ℝ)^m := by
  rw [walsh_mass]
  simpa [walshMass, inter_eq_left.mpr hs] using mass_upper S m (x := 0) (by constructor <;> norm_num)

private theorem mass_lower (S : Finset ℕ) (m : ℕ) (hS : range m ⊆ S) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (21/16:ℝ)^m * (1+5/16*Real.sin (Real.pi*x)) ≤ 21/16 * walshMass S m x := by
  induction m generalizing x with
  | zero => rw [mass_zero, pow_zero, one_mul, mul_one]; linarith [Real.sin_le_one (Real.pi*x)]
  | succ m ih =>
    obtain ⟨hs,hc,_,_,h1⟩ := transfer_bounds hx
    have hsub := (range_mono (Nat.le_succ m)).trans hS
    have ha := ih hsub (x := x/2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hb := ih hsub (x := (1+x)/2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [show Real.pi*(x/2) = Real.pi*x/2 by ring] at ha
    rw [show Real.pi*((1+x)/2) = Real.pi*x/2+Real.pi/2 by ring, Real.sin_add_pi_div_two] at hb
    rw [mass_step S m hx, ite_eq_left (hS (mem_range.mpr (Nat.lt_succ_self m))),
      ite_eq_left (hS (mem_range.mpr (Nat.lt_succ_self m))), pow_succ]
    have h := add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb hc)
    linear_combination (norm := ring_nf) h + (21/16:ℝ)^m * h1
    exact le_rfl

/-- The all-active word has exponential cyclic Fourier norm already at finite depth. -/
theorem thueMorse_fourier_l1_ge_21_over_16_pow {m : ℕ} (hm : 1 ≤ m) :
    (21/16:ℝ)^(m-1) ≤ ∑ d, ‖walshFourier m (range m) d‖ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h := mass_lower (range (k+1)) (k+1) (Subset.rfl) (x := 0) (by constructor <;> norm_num)
  rw [walsh_mass]
  simp only [walshMass, inter_self, mul_zero, Real.sin_zero, add_zero, mul_one] at h
  rw [pow_succ (21/16:ℝ)] at h
  change (21/16:ℝ)^k ≤ _
  linarith


/-- The Thue–Morse lower base exceeds the divisor-column threshold for saving `7/64`. -/
theorem thueMorse_base_comparison : (2:ℕ)^25 * 16^64 < 21^64 := by decide

private theorem column_first {m : ℕ} {S : Finset ℕ} (hs : S ⊆ range m) (hne : S.Nonempty) (R : Finset ℕ) :
    ∑ r ∈ R, |walshBias m (shorOrderLaw m r) S| ≤
      2 * (maxDivisorCount (2^m) : ℝ) * ∑ d, ‖walshFourier m S d‖ := by
  have row (r : ℕ) : |walshBias m (shorOrderLaw m r) S| ≤
      ∑ d, ‖walshFourier m S d‖ * shorFourierCoeff m r d := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, bias_fourier]
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coeff_nonneg ..)]
      using norm_sum_le univ (fun d => walshFourier m S d * (shorFourierCoeff m r d : ℂ))
  refine (sum_le_sum fun r (_ : r ∈ R) => row r).trans ?_
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro d _
  rw [← mul_sum, mul_comm (2*_)]
  by_cases hd : d = 0
  · simp [hd, fourier_zero hs hne]
  · exact mul_le_mul_of_nonneg_left (coeff_column _ hd) (norm_nonneg _)

private theorem normalized_column (n : ℕ) {A : ℝ} {S : Finset ℕ} (hs : S ⊆ range (2*n))
    (ha : 0 ≤ A) (h : A ≤ 2 * (maxDivisorCount (2^(2*n)) : ℝ) * ∑ d, ‖walshFourier (2*n) S d‖) :
    (1 / ((oddOrders n).card : ℝ)) * A ≤
      8 * maxDivisorCount (2^(2*n)) * (2:ℝ)^(-3*(2*n:ℕ)/32:ℝ) := by
  have hc : (53/40:ℝ) ≤ (2:ℝ)^(13/32:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 32) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num), show (13/32:ℝ)*(32:ℕ) = ((13:ℕ):ℝ) by norm_num,
      Real.rpow_natCast, div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast (show (53:ℕ)^32 < 2^13*40^32 by decide).le
  have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (53/40:ℝ)) hc (2*n)
  rw [← Real.rpow_mul_natCast (by norm_num)] at hp
  have ht := h.trans (mul_le_mul_of_nonneg_left ((walsh_fourier_l1_le_53_over_40_pow hs).trans hp)
    (by positivity))
  refine (mul_le_mul (window_scale n) ht ha (by positivity)).trans_eq ?_
  rw [show (4 * (2:ℝ)^(-(n:ℝ))) * (2*maxDivisorCount (2^(2*n))*2^((13/32:ℝ)*(2*n:ℕ))) =
      8*maxDivisorCount (2^(2*n))*(2^(-(n:ℝ))*2^((13/32:ℝ)*(2*n:ℕ))) by ring,
    ← Real.rpow_add (by norm_num)]
  push_cast
  ring_nf

/-- First absolute moment for every nonconstant Walsh word in the odd-order window. -/
theorem singleWalsh_uniform_l1_power_saving (n : ℕ) {S : Finset ℕ} (hs : S ⊆ range (2*n))
    (hne : S.Nonempty) :
    (1 / ((oddOrders n).card : ℝ)) * ∑ r ∈ oddOrders n, |walshBias (2*n) (shorOrderLaw (2*n) r) S| ≤
      8 * maxDivisorCount (2^(2*n)) * (2:ℝ)^(-3*(2*n:ℕ)/32:ℝ) :=
  normalized_column n hs (sum_nonneg fun _ _ => abs_nonneg _) (column_first hs hne _)

/-- Mean square bound with exponent `3/32` uniform in the nonempty choice of bits. -/
theorem singleWalsh_uniform_power_saving (n : ℕ) {S : Finset ℕ} (hs : S ⊆ range (2*n))
    (hne : S.Nonempty) :
    (1 / ((oddOrders n).card : ℝ)) * ∑ r ∈ oddOrders n, (walshBias (2*n) (shorOrderLaw (2*n) r) S)^2 ≤
      8 * maxDivisorCount (2^(2*n)) * (2:ℝ)^(-3*(2*n:ℕ)/32:ℝ) :=
  normalized_column n hs (sum_nonneg fun _ _ => sq_nonneg _) (singleWalsh_sq_mean_le_l1 n hs hne)

/-- Markov's inequality for the order-dependent threshold `r^(-δ)`. -/
theorem singleWalsh_typical_order_decay {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ}
    (hs : S ⊆ range (2*n)) (hne : S.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    (((oddOrders n).filter fun r : ℕ => (r:ℝ)^(-δ) < |walshBias (2*n) (shorOrderLaw (2*n) r) S|).card : ℝ) /
      (oddOrders n).card ≤ 8 * maxDivisorCount (2^(2*n)) *
        (2:ℝ)^(-(3/32:ℝ)*(2*n:ℕ) + (δ/2)*(2*n:ℕ)) := by
  classical
  let B (r : ℕ) := |walshBias (2*n) (shorOrderLaw (2*n) r) S|
  let E := (oddOrders n).filter fun r : ℕ => (r:ℝ)^(-δ) < B r
  have row (r : ℕ) (hr : r ∈ E) : (2:ℝ)^(-(n:ℝ)*δ) ≤ B r := by
    obtain ⟨hw,he⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hw).1
    have hpow : 2 * 2^(n-1) = 2^n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have upper : (r:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hu.trans_eq hpow
    have pos : (0:ℝ) < r := by exact_mod_cast (Nat.zero_lt_of_lt hl)
    rw [show -(n:ℝ)*δ = (n:ℝ)*(-δ) by ring, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_nonpos pos upper (by linarith)).trans he.le
  have hsum : (E.card:ℝ)*(2:ℝ)^(-(n:ℝ)*δ) ≤ ∑ r ∈ oddOrders n, B r := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum row).trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => abs_nonneg _)
  have har := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1/((oddOrders n).card:ℝ) by positivity)
  have h := har.trans (singleWalsh_uniform_l1_power_saving n hs hne)
  change (E.card:ℝ)/_ ≤ _
  have hpos : 0 < (2:ℝ)^(-(n:ℝ)*δ) := by positivity
  apply (le_of_mul_le_mul_right (a := (2:ℝ)^(-(n:ℝ)*δ)) · hpos)
  rw [mul_assoc, ← Real.rpow_add (by norm_num)]
  convert h using 1
  · ring
  · push_cast
    ring_nf


/-! ## Two collections of positive Thue–Morse bins at the exceptional order -/

private theorem pi_square_lt_ten : Real.pi^2 < 10 := by
  have h := Real.sin_ge_sub_cube (x := Real.pi/6) (by positivity)
  rw [Real.sin_pi_div_six] at h
  have step (a : ℝ) (ha : Real.pi ≤ a) : Real.pi ≤ 3 + a^3/216 := by
    linarith [pow_le_pow_left₀ Real.pi_pos.le ha 3]
  have h₁ := step _ readout_pi_lt_four.le
  have h₂ := step _ h₁
  have h₃ := step _ h₂
  exact (pow_le_pow_left₀ Real.pi_pos.le h₃ 2).trans_lt (by norm_num)

private theorem dirichlet_neg (Q : ℕ) (x : ℝ) : ‖dirichletSum Q (-x)‖ = ‖dirichletSum Q x‖ := by
  rw [← RCLike.norm_conj (dirichletSum Q x)]
  congr 1
  unfold dirichletSum
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [← Complex.exp_conj]
  simp [map_ofNat]

private theorem fejer_lower {Q : ℕ} (hQ : 0 < Q) {x t : ℝ} (hx : |x| ≤ t)
    (ht : t ≤ 3/4) :
    (1-5*t^2/3)^2 ≤ (‖dirichletSum Q (x/Q)‖ / Q)^2 := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have ht0 := (abs_nonneg x).trans hx
  have hpos : 0 ≤ 1-5*t^2/3 := by nlinarith [pow_le_pow_left₀ ht0 ht 2]
  apply pow_le_pow_left₀ hpos
  have he : ‖dirichletSum Q (x/Q)‖ = ‖dirichletSum Q (|x|/Q)‖ := by
    rcases le_or_gt 0 x with hh | hh
    · rw [abs_of_nonneg hh]
    · rw [abs_of_neg hh, neg_div, dirichlet_neg]
  rw [he]
  by_cases hz : x = 0
  · simp [hz, dirichletSum, hq.ne']
    positivity
  have hp := abs_pos.mpr hz
  have hg := grid_norm (N := Q) (h := 0) (mem_range.mpr hQ)
    (θ := |x|) ⟨hp,by linarith⟩
  simp only [Nat.cast_zero, zero_add] at hg
  rw [hg, le_div_iff₀ hq]
  have hu : 0 < Real.pi*(|x|/Q) := by positivity
  have hv : |x|/(Q:ℝ) < 1 := (div_lt_one hq).mpr (by
    have : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    linarith)
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (mul_lt_of_lt_one_right Real.pi_pos hv)
  rw [le_div_iff₀ hs]
  have ha := Real.sin_le hu.le
  have hb := Real.sin_ge_sub_cube (mul_pos Real.pi_pos hp).le
  have hc : Real.pi^2 * |x|^2 ≤ 10*t^2 :=
    mul_le_mul pi_square_lt_ten.le (pow_le_pow_left₀ hp.le hx 2) (sq_nonneg _) (by norm_num)
  calc
    _ ≤ ((1-5*t^2/3)*Q)*(Real.pi*(|x|/Q)) :=
      mul_le_mul_of_nonneg_left ha (mul_nonneg hpos hq.le)
    _ = (1-5*t^2/3)*(Real.pi*|x|) := by field_simp
    _ ≤ _ := by nlinarith only [hb, mul_le_mul_of_nonneg_right hc (mul_pos Real.pi_pos hp).le]

private theorem single_peak {Q r : ℕ} (hr : 0 < r) (j y : ℕ) :
    (‖dirichletSum Q ((y:ℝ)/Q-(j:ℝ)/r)‖ / Q)^2 ≤ (r:ℝ)*shorProb (generator r) Q y := by
  let : NeZero r := ⟨hr.ne'⟩
  let a := generator r
  let V := (range Q).image (a ^ ·)
  let f (x : ℕ) := phase ((y:ℝ)*x/Q)
  let g (z : Multiplicative (ZMod r)) := phase (-(j:ℝ)*z.toAdd.val/r)
  let A (z : Multiplicative (ZMod r)) := ∑ x ∈ (range Q).filter (fun x => a^x=z), f x
  have hcast (x : ℕ) : (a^x).toAdd = (x : ZMod r) := by simp [a,generator]
  have hg (x : ℕ) : g (a^x) = phase (-(j:ℝ)*x/r) := by
    dsimp only [g]
    rw [hcast, ZMod.val_natCast]
    have hx : ((x%r:ℕ):ℝ) + (r:ℝ)*(x/r:ℕ) = x := by exact_mod_cast Nat.mod_add_div x r
    let z : ℤ := -(j:ℤ)*((x/r:ℕ):ℤ)
    have hz : (z:ℝ) = -(j:ℝ)*(x/r:ℕ) := by
      dsimp only [z]
      generalize x/r = q
      push_cast
      rfl
    have harg : -(j:ℝ)*x/r = -(j:ℝ)*(x%r:ℕ)/r + z := by
      rw [hz]
      field_simp
      linear_combination (j:ℝ) * hx
    rw [harg, phase_add, phase_int, mul_one]
  have hterm (x : ℕ) : Complex.exp (2*Real.pi*Complex.I*(x:ℝ)*(((y:ℝ)/Q-(j:ℝ)/r):ℝ)) =
      g (a^x)*f x := by
    rw [hg, ← phase_add]
    unfold phase
    push_cast
    congr 1
    ring
  have he : dirichletSum Q ((y:ℝ)/Q-(j:ℝ)/r) = ∑ z ∈ V, g z * A z := by
    unfold dirichletSum
    simp only [hterm]
    dsimp only [A]
    simp_rw [mul_sum]
    rw [← sum_fiberwise_of_maps_to (g := fun x => a^x) (t := V) (fun x hx => mem_image_of_mem _ hx)]
    apply sum_congr rfl
    intro z _
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  have hcard : (V.card:ℝ) ≤ r := by
    exact_mod_cast (card_le_univ V).trans_eq (by simp : Fintype.card (Multiplicative (ZMod r)) = r)
  have hb : ‖∑ z ∈ V, g z * A z‖ ≤ ∑ z ∈ V, ‖A z‖ := by
    simpa only [norm_mul, g, phase_norm, one_mul] using norm_sum_le V (fun z => g z * A z)
  have h := (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _)))
  rw [he, div_pow, shorProb_eq_sum_fiber_normSq, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [A,f,grid_phase] using h

private noncomputable def lowerMass (x : ℝ) := (1-5*x^2/3)^2

-- Sum the quartic on the right endpoints of a mesh of width 1/(4k), up to 3/4.
-- The exact sum is within one unit below 4k times the integral 423/1024.
private theorem right_grid (k : ℕ) (hk : 0 < k) :
    4*(k:ℝ)*(423/1024)-1 ≤ ∑ i ∈ range (3*k), lowerMass (((i:ℝ)+1)/(4*k)) := by
  let u : ℝ := 5 / (3*(4*(k:ℝ))^2)
  have hs (N : ℕ) :
      ∑ i ∈ range N, (1-u*((i:ℝ)+1)^2)^2 =
        N - 2*u*N*(N+1)*(2*N+1)/6 +
          u^2*N*(N+1)*(2*N+1)*(3*(N:ℝ)^2+3*N-1)/30 := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  have he (i : ℕ) : lowerMass (((i:ℝ)+1)/(4*k)) = (1-u*(i+1)^2)^2 := by
    unfold lowerMass u
    ring
  simp_rw [he]
  rw [hs]
  dsimp [u]
  push_cast
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  field_simp
  nlinarith only [hk', pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hk' 2,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hk' 3,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hk' 4]


private theorem full_word (n y : ℕ) : word (range n) y =
    ∏ i ∈ range n, if y.testBit i then (-1:ℝ) else 1 := by
  unfold word walshSign
  exact prod_congr rfl fun i hi => by simp [readBits,hi]

private theorem full_split (n k a j : ℕ) (ha : a < 2^n) :
    word (range (n+k)) (2^n*j+a) = word (range n) a * word (range k) j := by
  simp_rw [full_word, prod_range_add]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [Nat.testBit_two_pow_mul_add j ha, ite_eq_left (mem_range.mp hi)]
  · exact prod_congr rfl fun i _ => by simp [Nat.testBit_two_pow_mul_add j ha]

private theorem tail_sign (n i : ℕ) (hn : 2 ≤ n) :
    word (range n) (4*i+2) = word (range n) (4*i+1) := by
  rw [← Nat.add_sub_of_le hn, show 4 = 2^2 by decide, full_split 2 (n-2) 2 i (by decide),
    full_split 2 (n-2) 1 i (by decide)]
  norm_num [full_word, prod_range_succ, Nat.testBit]

private theorem peak_bound {n k : ℕ} (hk : 0 < k) (hM : 2^n = 16*k)
    (j e : ℕ) (t : ℝ) (hh : |(e:ℝ)-j/(16*k-1:ℕ)| ≤ t) (ht : t ≤ 3/4) :
    lowerMass t ≤ ((16*k-1:ℕ):ℝ) * shorOrderLaw (2*n) (16*k-1) (j*(16*k+1)+e) := by
  let r := 16*k-1
  let Q := 2^(2*n)
  have hr : 0 < r := by dsimp [r]; omega
  have hq : 0 < Q := by dsimp [Q]; positivity
  have he : (Q:ℝ) = (16*(k:ℝ))^2 := by
    exact_mod_cast (show Q = (16*k)^2 by dsimp [Q]; rw [Nat.mul_comm, pow_mul,hM])
  have hcast : (r:ℝ) = 16*(k:ℝ)-1 := by dsimp [r]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have h := single_peak (Q := Q) hr j (j*(16*k+1)+e)
  have hx : ((j*(16*k+1)+e:ℕ):ℝ)/Q-j/r = ((e:ℝ)-j/r)/Q := by
    push_cast
    field_simp
    rw [he,hcast]
    ring
  rw [hx] at h
  exact (fejer_lower hq hh ht).trans h

private theorem collect_samples {Q M : ℕ} (hM : 1 < M) (p : ℕ → ℝ) (hp : ∀ y, 0 ≤ p y)
    (A B : Finset ℕ) (j : ℕ → ℕ) (hj : Set.InjOn j B)
    (ha : ∀ i ∈ A, i*M < Q) (hb : ∀ i ∈ B, j i*M+1 < Q) :
    (∑ i ∈ A, p (i*M)) + (∑ i ∈ B, p (j i*M+1)) ≤ ∑ y ∈ range Q, p y := by
  let U := A.image (·*M)
  let V := B.image fun i => j i*M+1
  have hU : Set.InjOn (·*M) A := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (by omega) h
  have hV : Set.InjOn (fun i => j i*M+1) B := by
    intro a ha b hb h
    exact hj ha hb (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h))
  have hd : Disjoint U V := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    obtain ⟨b,_,he⟩ := mem_image.mp hz
    have h := congrArg (· % M) he
    simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hM] at h
  rw [← sum_image hU, ← sum_image hV, ← sum_union hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hp i)
  intro y hy
  rcases mem_union.mp hy with h | h
  · obtain ⟨a,hm,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (ha _ hm)
  · obtain ⟨b,hm,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (hb _ hm)

private theorem spike_samples {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hM : 2^n = 16*k) :
    let r := 16*k-1
    let B := walshBias (2*n) (shorOrderLaw (2*n) r) (range (2*n))
    2*((16*(k:ℝ)+4*k)*(423/1024)-2) ≤ r*(1+B) := by
  let r := 16*k-1
  let Q := 2^(2*n)
  let P := shorOrderLaw (2*n) r
  let W := word (range (2*n))
  let f (y : ℕ) := (r:ℝ)*P y*(1+W y)
  let j (i : ℕ) := 4*(4*k-1-i)+1
  have hr : 0 < r := by dsimp [r]; omega
  have hQ : Q = (16*k)^2 := by dsimp [Q]; rw [Nat.mul_comm, pow_mul,hM]
  have hf (y : ℕ) : 0 ≤ f y := by
    have h := neg_le_of_abs_le (word_abs (range (2*n)) y).le
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (law_nonneg ..)) (by dsimp [W]; linarith)
  have hrep (a b : ℕ) (ha : a < 16*k) :
      W (16*k*b+a) = word (range n) a * word (range n) b := by
    simpa only [W,two_mul,hM] using full_split n n a b (hM ▸ ha)
  have hw (b : ℕ) : word (range n) b * word (range n) b = 1 := by
    have h := congrArg (·^2) (word_abs (range n) b)
    simpa only [sq_abs, one_pow, ← sq] using h
  have hrc : (r:ℝ) = 16*(k:ℝ)-1 := by dsimp [r]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hrr : (0:ℝ) < r := by exact_mod_cast hr
  have hA (i : ℕ) (hi : i ∈ range (12*k)) :
      2*lowerMass (((i:ℝ)+1)/(4*(4*k:ℕ))) ≤ f (i*(16*k+1)) := by
    have hi' := mem_range.mp hi
    have hiR : (i:ℝ)+1 ≤ 12*k := by exact_mod_cast Nat.succ_le_of_lt hi'
    have hsign : W (i*(16*k+1)) = 1 := by rw [show i*(16*k+1) = 16*k*i+i by ring, hrep _ _ (by omega), hw]
    have hdist : |(0:ℝ)-i/r| ≤ ((i:ℝ)+1)/(4*(4*k:ℕ)) := by
      rw [zero_sub, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ hrr (by positivity)]
      rw [hrc]
      push_cast
      nlinarith only [hiR,hkr]
    have ht : ((i:ℝ)+1)/(4*(4*k:ℕ)) ≤ 3/4 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith
    have h := peak_bound hk hM i 0 _ (by simpa only [Nat.cast_zero] using hdist) ht
    simp only [Nat.add_zero] at h
    dsimp only [f]
    rw [hsign]
    linarith only [h]
  have hB (i : ℕ) (hi : i ∈ range (3*k)) :
      2*lowerMass (((i:ℝ)+1)/(4*k)) ≤ f (j i*(16*k+1)+1) := by
    have hi' := mem_range.mp hi
    have hj : j i + (4*i+2) = r := by dsimp [j,r]; omega
    have hje : (j i:ℝ)+(4*(i:ℝ)+2) = r := by exact_mod_cast hj
    have hiR : (i:ℝ)+1 ≤ 3*k := by exact_mod_cast Nat.succ_le_of_lt hi'
    have hsign : W (j i*(16*k+1)+1) = 1 := by
      rw [show j i*(16*k+1)+1 = 16*k*j i+(j i+1) by ring, hrep _ _ (by dsimp [r] at hj; omega)]
      change word (range n) (4*(4*k-1-i)+2) * _ = _
      rw [tail_sign n _ hn, hw]
    have hd : (1:ℝ)-(j i:ℝ)/r = (4*(i:ℝ)+2)/r := by field_simp; linarith
    have hdist : |(1:ℝ)-(j i:ℝ)/r| ≤ ((i:ℝ)+1)/(4*k) := by
      rw [hd, abs_of_nonneg (by positivity), div_le_div_iff₀ hrr (by positivity), hrc]
      nlinarith only [hiR,hkr]
    have ht : ((i:ℝ)+1)/(4*k) ≤ 3/4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h := peak_bound hk hM (j i) 1 _ (by simpa only [Nat.cast_one] using hdist) ht
    dsimp only [f]
    rw [hsign]
    linarith only [h]
  have inside (b e : ℕ) (hb : b < r) (he : e ≤ 1) : b*(16*k+1)+e < Q := by
    have h₁ : b+1 ≤ 16*k-1 := hb
    have h₂ : b+2 ≤ 16*k := by omega
    rw [hQ]
    nlinarith only [Nat.mul_le_mul_right (16*k+1) h₂, he, hk]
  have collect := collect_samples (Q := Q) (M := 16*k+1) (by omega) f hf (range (12*k)) (range (3*k)) j
    (by intro a ha b hb he; have h₁ := mem_range.mp ha; have h₂ := mem_range.mp hb; dsimp [j] at he; omega)
    (fun i hi => inside i 0 (by have := mem_range.mp hi; dsimp [r]; omega) (by decide))
    (fun i hi => inside (j i) 1 (by dsimp [j,r]; omega) (by decide))
  have H := (add_le_add (sum_le_sum hA) (sum_le_sum hB)).trans collect
  rw [← mul_sum, ← mul_sum] at H
  have htot : ∑ y ∈ range Q, f y = r*(1+walshBias (2*n) P (range (2*n))) := by
    dsimp only [f]
    simp_rw [mul_assoc, mul_add, mul_one]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, law_mass, mul_one]
    rfl
  rw [htot] at H
  have h₁ := right_grid (4*k) (by omega)
  rw [show 3*(4*k)=12*k by ring] at h₁
  push_cast at h₁ H
  linarith only [H,h₁,right_grid k hk]

/-- The order one below the dyadic endpoint has a positive Thue–Morse bias at every depth. -/
theorem thueMorse_persistent_spike {n : ℕ} (hn : 8 ≤ n) :
    (1/64:ℝ) < walshBias (2*n) (shorOrderLaw (2*n) (2^n-1)) (range (2*n)) := by
  let k := 2^(n-4)
  have hM : 2^n = 16*k := by
    dsimp [k]
    conv_lhs => rw [← Nat.add_sub_of_le (by omega : 4 ≤ n), pow_add]
    rfl
  have hk : 16 ≤ k := Nat.pow_le_pow_right (n := 2) (by decide) (show 4 ≤ n-4 by omega)
  have h := spike_samples (by omega : 2 ≤ n) (by omega) hM
  dsimp only at h
  rw [hM]
  by_contra! hle
  have hr : ((16*k-1:ℕ):ℝ) = 16*(k:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hu := mul_le_mul_of_nonneg_left (add_le_add_left hle 1) (Nat.cast_nonneg (α := ℝ) (16*k-1))
  rw [hr] at h hu
  linarith [show (16:ℝ) ≤ k by exact_mod_cast hk]

/-- The exceptional dyadic order alone gives the stated lower bound on the fourth moment. -/
theorem thueMorse_fourth_moment_lower {n : ℕ} (hn : 8 ≤ n) :
    (1/64:ℝ)^4 / (oddOrders n).card ≤ (1/((oddOrders n).card:ℝ)) *
      ∑ r ∈ oddOrders n, (walshBias (2*n) (shorOrderLaw (2*n) r) (range (2*n)))^4 := by
  have he : 2^n = 2^(n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hp : 2 ≤ 2^(n-1) := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ n-1 by omega)
  have hr : 2^n-1 ∈ oddOrders n := by
    rw [oddOrders, mem_filter, mem_Ioc, he]
    exact ⟨by omega, ⟨2^(n-1)-1, by omega⟩⟩
  have h := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/64) (thueMorse_persistent_spike hn).le 4).trans
    (single_le_sum (f := fun r => (walshBias (2*n) (shorOrderLaw (2*n) r) (range (2*n)))^4)
      (fun _ _ => by positivity) hr)
  simpa only [div_eq_inv_mul, mul_one] using mul_le_mul_of_nonneg_left h
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (oddOrders n).card))


/-! ## Cyclic characters on a partition into binary blocks -/

/-- Total binary width of a most-significant-first list of blocks. The flag selects a block. -/
def blockWidth (B : List (ℕ × Bool)) : ℕ := (B.map Prod.fst).sum

/-- Positions in the selected blocks, numbered from the least significant bit. -/
def blockMask : List (ℕ × Bool) → Finset ℕ
  | [] => ∅
  | (l,b)::B => blockMask B ∪ (if b then Ico (blockWidth B) (blockWidth B+l) else ∅)

private theorem mask_inside (B : List (ℕ × Bool)) : blockMask B ⊆ range (blockWidth B) := by
  induction B with
  | nil => simp [blockMask]
  | cons p B ih =>
    intro i hi
    rw [blockMask, mem_union] at hi
    apply mem_range.mpr
    change i < p.1+blockWidth B
    rcases hi with h | h
    · have := mem_range.mp (ih h); omega
    · split at h
      · have := (mem_Ico.mp h).2; omega
      · simp at h

private theorem mask_card (l : ℕ) (b : Bool) (B : List (ℕ × Bool)) :
    (blockMask ((l,b)::B)).card = (if b then l else 0) + (blockMask B).card := by
  have hd : Disjoint (blockMask B) (Ico (blockWidth B) (blockWidth B+l)) := by
    exact disjoint_left.mpr fun _ h₁ h₂ => (mem_range.mp (mask_inside B h₁)).not_ge (mem_Ico.mp h₂).1
  cases b <;> simp [blockMask,card_union_of_disjoint hd, Nat.add_comm (blockMask B).card]

private noncomputable def tone (l a j : ℕ) : ℂ := phase ((a:ℝ)*j/2^l)

private noncomputable def blockWave : List (ℕ × Bool) → ℕ → ℕ → ℂ
  | [], _, _ => 1
  | (l,b)::B, a, y =>
    blockWave B (a % 2^(blockMask B).card) (y % 2^blockWidth B) *
      tone l (if b then a / 2^(blockMask B).card else 0) ((y / 2^blockWidth B) % 2^l)

private theorem tone_zero (l j : ℕ) : tone l 0 j = 1 := by simp [tone,phase]

private theorem wave_zero (B : List (ℕ × Bool)) (y : ℕ) : blockWave B 0 y = 1 := by
  induction B generalizing y with
  | nil => rfl
  | cons p B ih => simp [blockWave,ih,tone_zero]

private theorem tone_mass (l a : ℕ) (x : ℝ) : mass (2^l) (tone l a) x = dirichletAvg l (x-a) := by
  have term (h : ℕ) : lift (2^l) (tone l a) (h+x) =
      dirichletSum (2^l) (-((h+(x-a))/2^l)) / (2^l:ℕ) := by
    unfold lift dirichletSum
    congr 1
    apply sum_congr rfl
    intro j _
    rw [tone, ← phase_add, phase]
    congr 1
    push_cast
    ring
  unfold mass dirichletAvg
  simp_rw [term, norm_div, dirichlet_neg, Complex.norm_natCast, ← sum_div]
  ring

private theorem avg_linear (l : ℕ) (θ : ℝ) : dirichletAvg l θ ≤ l+2 := by
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hpi := Real.sin_le (x := Real.pi/2) (by positivity)
  rw [Real.sin_pi_div_two] at hpi
  have h : 2*Real.log 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith)
  linarith [dirichlet_avg_abs_le_sharp l θ, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) l)]

private noncomputable def blockCost (B : List (ℕ × Bool)) : ℝ := (B.map fun p => (p.1:ℝ)+2).prod

private theorem cost_pos (B : List (ℕ × Bool)) : 0 ≤ blockCost B := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  positivity

private theorem wave_mass (B : List (ℕ × Bool)) (a : ℕ) (θ : ℝ) :
    mass (2^blockWidth B) (blockWave B a) θ ≤ blockCost B := by
  induction B generalizing a θ with
  | nil => simp [blockWidth,blockWave,blockCost,mass,lift,phase]
  | cons p B ih =>
    obtain ⟨l,b⟩ := p
    let N := 2^blockWidth B
    let K := 2^l
    let A := 2^(blockMask B).card
    have hs (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < K) :
        blockWave ((l,b)::B) a (i+j*N) = blockWave B (a%A) i * tone l (if b then a/A else 0) j := by
      change _ * _ = _
      simp only [← show N = 2^blockWidth B from rfl, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi,
        Nat.add_mul_div_right _ _ (show 0 < N by dsimp [N]; positivity), Nat.div_eq_of_lt hi, zero_add,
        Nat.mod_eq_of_lt (show j < 2^l from hj)]
      rfl
    rw [show blockWidth ((l,b)::B) = l+blockWidth B from rfl, pow_add,
      mass_split (by positivity) (by positivity) hs]
    refine (sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (ih _ _) (norm_nonneg _)).trans ?_
    rw [← sum_mul]
    change mass K _ θ * blockCost B ≤ ((l:ℝ)+2)*blockCost B
    rw [show K = 2^l from rfl,tone_mass]
    exact mul_le_mul_of_nonneg_right (avg_linear ..) (cost_pos B)

private abbrev agrees (F : Finset ℕ) (y z : ℕ) : Prop := ∀ i ∈ F, y.testBit i = z.testBit i

private theorem digit_eq_iff (b l y z : ℕ) :
    (y/2^b)%2^l = (z/2^b)%2^l ↔ agrees (Ico b (b+l)) y z := by
  constructor
  · intro h i hi
    have ht := congrArg (fun t : ℕ => t.testBit (i-b)) h
    have hh := mem_Ico.mp hi
    simpa [Nat.testBit_div_two_pow,show i-b < l by omega, Nat.sub_add_cancel hh.1] using ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < l
    · simpa [Nat.testBit_div_two_pow,hi] using h (i+b) (mem_Ico.mpr ⟨by omega,by omega⟩)
    · simp [hi]

private theorem phase_conj (x : ℝ) : starRingEnd ℂ (phase x) = phase (-x) := by
  rw [phase, ← Complex.exp_conj,phase]
  simp [map_ofNat]

open private sum_exp_int_div_eq from ShorResearch.ScatteredReadout

private theorem tone_gram (l u v : ℕ) (hu : u < 2^l) (hv : v < 2^l) :
    ∑ a ∈ range (2^l), tone l a u * starRingEnd ℂ (tone l a v) = if u=v then (2^l:ℂ) else 0 := by
  have h := sum_exp_int_div_eq (Q := 2^l) (by positivity) ((u:ℤ)-v)
  have hd : ((2^l:ℕ):ℤ) ∣ (u:ℤ)-v ↔ u=v := by
    rw [← Int.modEq_iff_dvd]
    change (v:ℤ) % (2^l:ℕ) = (u:ℤ) % (2^l:ℕ) ↔ _
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hv),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hu),Nat.cast_inj,eq_comm]
  simp only [hd] at h
  push_cast at h
  refine Eq.trans (sum_congr rfl fun a _ => ?_) h
  rw [tone,tone,phase_conj,← phase_add,phase]
  congr 1
  push_cast
  ring

private theorem wave_gram (B : List (ℕ × Bool)) (y z : ℕ) :
    ∑ a ∈ range (2^(blockMask B).card), blockWave B a y * starRingEnd ℂ (blockWave B a z) =
      if agrees (blockMask B) y z then (2:ℂ)^(blockMask B).card else 0 := by
  classical
  induction B generalizing y z with
  | nil => simp [blockMask,blockWave,agrees]
  | cons p B ih =>
    obtain ⟨l,b⟩ := p
    let w := blockWidth B
    let A := 2^(blockMask B).card
    let u := (y/2^w)%2^l
    let v := (z/2^w)%2^l
    have ht : agrees (blockMask B) (y%2^w) (z%2^w) ↔ agrees (blockMask B) y z := by
      unfold agrees
      apply forall_congr' fun i => ?_
      apply forall_congr' fun hi => ?_
      simp [show i < w from mem_range.mp (mask_inside B hi)]
    have hstep (a : ℕ) (ha : a ∈ range A) (j : ℕ) :
        blockWave ((l,b)::B) (a+j*A) y * starRingEnd ℂ (blockWave ((l,b)::B) (a+j*A) z) =
          (blockWave B a (y%2^w) * starRingEnd ℂ (blockWave B a (z%2^w))) *
            (tone l (if b then j else 0) u * starRingEnd ℂ (tone l (if b then j else 0) v)) := by
      simp only [blockWave,← show A = 2^(blockMask B).card from rfl,Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (mem_range.mp ha), Nat.add_mul_div_right _ _ (show 0<A by dsimp [A]; positivity),
        Nat.div_eq_of_lt (mem_range.mp ha),zero_add,map_mul]
      dsimp only [u,v,w]
      ring
    rw [mask_card,pow_add, sum_blocks]
    rw [sum_congr rfl (fun a (ha : a ∈ range A) => sum_congr (s₁ := range (2^(if b then l else 0))) rfl (fun j _ => hstep a ha j))]
    simp_rw [← mul_sum]
    rw [← sum_mul]
    rw [ih,ite_congr (propext ht) (fun _ => rfl) (fun _ => rfl)]
    have both : agrees (blockMask ((l,b)::B)) y z ↔
        agrees (blockMask B) y z ∧ (b = true → u=v) := by
      cases b
      · simp [blockMask]
      · change agrees (blockMask B ∪ _) y z ↔ _
        simp only [↓reduceIte, true_implies,u,v,digit_eq_iff,w]
        exact forall_mem_union
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,pow_zero, range_one,
      sum_singleton,tone_zero,map_one,mul_one, pow_add,true_implies, false_implies,and_true] at *
    · rw [ite_congr (propext both) (fun _ => rfl) (fun _ => rfl),one_mul]
    · rw [tone_gram l u v (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))]
      rw [ite_congr (propext both) (fun _ => rfl) (fun _ => rfl)]
      split_ifs <;> simp_all [mul_comm]


private theorem word_gram (F : Finset ℕ) (y z : ℕ) :
    ∑ S ∈ F.powerset, (word S y:ℂ) * starRingEnd ℂ (word S z:ℂ) =
      if agrees F y z then (2:ℂ)^F.card else 0 := by
  have hw (S : Finset ℕ) (hS : S ∈ F.powerset) (i : ℕ) :
      word S i = walshSign S (readBits F i) := by
    apply prod_congr rfl
    intro j hj
    simp [readBits,hj,mem_powerset.mp hS hj]
  have he : readBits F y = readBits F z ↔ agrees F y z := by
    constructor
    · intro h i hi
      have hh := Finset.ext_iff.mp h i
      simp only [readBits,mem_filter,hi,true_and] at hh
      exact Bool.eq_iff_iff.mpr hh
    · intro h
      apply filter_congr
      intro i hi
      rw [h i hi]
  have h := walsh_orthogonal (filter_subset (fun j => y.testBit j) F)
    (filter_subset (fun j => z.testBit j) F)
  change ∑ S ∈ F.powerset, walshSign S (readBits F y)*walshSign S (readBits F z) =
    (if readBits F y = readBits F z then (2:ℝ)^F.card else 0) at h
  rw [ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)] at h
  simpa +contextual only [hw, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_zero,apply_ite Complex.ofReal] using
    congrArg Complex.ofReal h

-- Removing frequency zero centers every basis function against the uniform law.
-- This lets us change bases by comparing their Gram sums on pairs of grid points.
private noncomputable def cut (m r : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ d ∈ (univ : Finset (ZMod (2^m))).erase 0,
    (shorFourierCoeff m r d:ℂ) * coeff (fun y : ZMod (2^m) => f y.val) d

open private phase in kernel in
private theorem cut_weights (m r : ℕ) :
    ∃ c : ZMod (2^m) → ℂ, ∀ f, cut m r f = ∑ y, c y*f y.val := by
  refine ⟨fun y => ∑ d ∈ univ.erase 0, (shorFourierCoeff m r d:ℂ)*phase (2^m) (-(d*y))/(2^m:ℕ), ?_⟩
  intro f
  unfold cut coeff
  simp only [← mul_div_assoc,mul_sum,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  exact sum_congr rfl fun d _ => by ring

private theorem gram_energy {ι κ α : Type} [Fintype α] (J : Finset ι) (K : Finset κ)
    (f : ι → α → ℂ) (g : κ → α → ℂ) (c : α → ℂ)
    (h : ∀ y z, ∑ i ∈ J, f i y * starRingEnd ℂ (f i z) = ∑ i ∈ K, g i y * starRingEnd ℂ (g i z)) :
    ∑ i ∈ J, ‖∑ y, c y*f i y‖^2 = ∑ i ∈ K, ‖∑ y, c y*g i y‖^2 := by
  have expand {β : Type} (T : Finset β) (w : β → α → ℂ) :
      ((∑ i ∈ T, ‖∑ y, c y*w i y‖^2:ℝ):ℂ) =
        ∑ y, ∑ z, (c y * starRingEnd ℂ (c z)) * ∑ i ∈ T, w i y * starRingEnd ℂ (w i z) := by
    simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum,map_mul,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    exact sum_congr rfl fun i _ => by ring
  apply Complex.ofReal_injective
  rw [expand J f,expand K g]
  simp_rw [h]

private theorem cut_empty (m r : ℕ) : cut m r (fun _ => 1) = 0 := by
  unfold cut
  apply sum_eq_zero
  intro d hd
  have h := fourier_empty m d
  simp only [walshFourier,word,walshSign,prod_empty,Complex.ofReal_one,ite_eq_right (mem_erase.mp hd).1] at h
  rw [h,mul_zero]

private theorem chi_cut (m r : ℕ) (F : Finset ℕ) (hF : F ⊆ range m) :
    marginalChiSq m (shorOrderLaw m r) F = ∑ S ∈ F.powerset, ‖cut m r (fun y => (word S y:ℂ))‖^2 := by
  rw [marginalChiSq_eq_walsh_sum m _ (law_mass m r) F,
    ← add_sum_erase F.powerset (fun S => ‖cut m r (fun y => (word S y:ℂ))‖^2) (empty_mem_powerset F)]
  simp only [word,walshSign,prod_empty,Complex.ofReal_one,cut_empty,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  apply sum_congr rfl
  intro S hS
  obtain ⟨hne,hmem⟩ := mem_erase.mp hS
  have he := bias_fourier m r S
  rw [← add_sum_erase _ _ (mem_univ 0),fourier_zero ((mem_powerset.mp hmem).trans hF)
    (nonempty_iff_ne_empty.mpr hne),zero_mul,zero_add] at he
  have hh : cut m r (fun y => (word S y:ℂ)) = (walshBias m (shorOrderLaw m r) S:ℂ) :=
    (sum_congr rfl fun _ _ => mul_comm ..).trans he.symm
  change _ = ‖cut m r (fun y => (word S y:ℂ))‖^2
  rw [hh,Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem coeff_mass (m : ℕ) (f : ℕ → ℂ) :
    ∑ d, ‖coeff (fun y : ZMod (2^m) => f y.val) d‖ = mass (2^m) f 0 := by
  rw [grid_sum]
  apply sum_congr rfl
  intro d _
  unfold coeff
  rw [grid_sum]
  unfold lift
  simp only [add_zero]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [ZMod.val_natCast_of_lt (mem_range.mp hi),← Nat.cast_mul,phase_neg_nat]
  congr 2
  push_cast
  ring

private theorem cut_interval {n b l : ℕ} (hl : l ≤ n) {S : Finset ℕ} (hs : S ⊆ Ico b (b+l))
    (f : ℕ → ℂ) :
    ∑ r ∈ oddOrders n, ‖cut (2*n) r (fun y => (word S y:ℂ)*f y)‖^2 ≤
      100*((2*n:ℕ)+2:ℝ)^2*maxDivisorCount (2^(2*n)) * (mass (2^(2*n)) f 0)^2 := by
  let m := 2*n
  let W := coeff (fun y : ZMod (2^m) => f y.val)
  let Z (r : ℕ) (t : ZMod (2^m)) := ∑ d ∈ univ.erase 0,
    (shorFourierCoeff m r d:ℂ)*walshFourier m S (d-t)
  let K : ℝ := 100*((2*n:ℕ)+2:ℝ)^2*maxDivisorCount (2^m)
  have hr (r : ℕ) : cut m r (fun y => (word S y:ℂ)*f y) = ∑ t, W t*Z r t := by
    unfold cut
    simp_rw [coeff_product (fun y : ZMod (2^m) => (word S y.val:ℂ)) (fun y => f y.val),mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    dsimp only [Z,W,walshFourier]
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by ring
  have row (r : ℕ) : ‖∑ t, W t * Z r t‖^2 ≤
      (∑ t, ‖W t‖)*∑ t, ‖W t‖*‖Z r t‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [norm_mul] using norm_sum_le univ (fun t => W t * Z r t)) 2).trans (weighted_sq _ _ _ fun _ _ => norm_nonneg _)
  have hx (t : ZMod (2^m)) : ∑ r ∈ oddOrders n, ‖Z r t‖^2 ≤ K :=
    translated_interval_walsh_sum_sq_le hl hs t
  change ∑ r ∈ oddOrders n, ‖cut m r _‖^2 ≤ K * (mass (2^m) f 0)^2
  simp_rw [hr]
  refine (sum_le_sum fun r _ => row r).trans ?_
  rw [← mul_sum,sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ (∑ t, ‖W t‖) * ∑ t, ‖W t‖*K := by
      gcongr with t
      exact hx t
    _ = _ := by rw [← sum_mul, ← coeff_mass]; dsimp [W]; ring


private theorem hybrid_parseval {m r : ℕ} {F A G : Finset ℕ} (hF : F ⊆ range m)
    (hAG : A ∪ G = F) (hd : Disjoint A G) {ι : Type} (T : Finset ι) (f : ι → ℕ → ℂ)
    (hg : ∀ y z, ∑ i ∈ T, f i y * starRingEnd ℂ (f i z) = if agrees G y z then (2:ℂ)^G.card else 0) :
    marginalChiSq m (shorOrderLaw m r) F = ∑ q ∈ A.powerset ×ˢ T,
      ‖cut m r (fun y => (word q.1 y:ℂ)*f q.2 y)‖^2 := by
  rw [chi_cut m r F hF]
  obtain ⟨c,hc⟩ := cut_weights m r
  simp_rw [hc]
  apply gram_energy
  intro y z
  rw [word_gram, sum_product]
  have factor (S : Finset ℕ) (i : ι) :
      ((word S y.val:ℂ)*f i y.val) * starRingEnd ℂ ((word S z.val:ℂ)*f i z.val) =
        ((word S y.val:ℂ)*starRingEnd ℂ (word S z.val:ℂ))*(f i y.val * starRingEnd ℂ (f i z.val)) := by
    rw [map_mul]; ring
  simp_rw [factor, ← mul_sum, hg]
  rw [← sum_mul, word_gram, ← hAG, card_union_of_disjoint hd, pow_add]
  have he : agrees (A ∪ G) y.val z.val ↔ agrees A y.val z.val ∧ agrees G y.val z.val := forall_mem_union
  rw [ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)]
  split_ifs <;> simp_all

private theorem split_mask (F I : Finset ℕ) :
    (F ∩ I) ∪ (F \ I) = F ∧ Disjoint (F ∩ I) (F \ I) := by
  exact ⟨by ext i; simp; tauto, disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (mem_inter.mp ha).2⟩

private theorem exterior_sum {n b l : ℕ} (hl : l ≤ n) {F : Finset ℕ} (hF : F ⊆ range (2*n))
    (B : List (ℕ × Bool)) (hw : blockWidth B = 2*n) (hg : blockMask B = F \ Ico b (b+l)) :
    ∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
      100*((2*n:ℕ)+2:ℝ)^2*maxDivisorCount (2^(2*n))*((2:ℝ)^F.card-1)*blockCost B^2 := by
  classical
  let A := F ∩ Ico b (b+l)
  let G := blockMask B
  let T := A.powerset ×ˢ range (2^G.card)
  let q₀ : Finset ℕ × ℕ := (∅,0)
  let U (q : Finset ℕ × ℕ) (r : ℕ) := ‖cut (2*n) r (fun y => (word q.1 y:ℂ)*blockWave B q.2 y)‖^2
  let C : ℝ := 100*((2*n:ℕ)+2:ℝ)^2*maxDivisorCount (2^(2*n))
  have hAG : A ∪ G = F ∧ Disjoint A G := by
    dsimp only [A,G]
    rw [hg]
    exact split_mask ..
  have hzero (r : ℕ) : U q₀ r = 0 := by simp [U,q₀,word,walshSign,wave_zero,cut_empty]
  have hm : q₀ ∈ T := by simp [q₀,T]
  have he (r : ℕ) : marginalChiSq (2*n) (shorOrderLaw (2*n) r) F = ∑ q ∈ T.erase q₀, U q r := by
    have h := hybrid_parseval (r := r) hF hAG.1 hAG.2 _ _ (wave_gram B)
    change _ = ∑ q ∈ T, U q r at h
    rwa [← add_sum_erase _ _ hm, hzero,zero_add] at h
  have hrow (q : Finset ℕ × ℕ) (hq : q ∈ T.erase q₀) :
      ∑ r ∈ oddOrders n, U q r ≤ C * blockCost B^2 := by
    have hS := mem_powerset.mp (mem_product.mp (mem_erase.mp hq).2).1
    refine (cut_interval hl (hS.trans (inter_subset_right (s₁ := F))) (blockWave B q.2)).trans ?_
    have h := wave_mass B q.2 0
    rw [hw] at h
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) h 2) (by positivity)
  have hcard : T.card = 2^F.card := by
    rw [← hAG.1, card_union_of_disjoint hAG.2, pow_add]
    simp [T]
  simp_rw [he]
  rw [sum_comm]
  refine (sum_le_sum hrow).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hm, hcard,Nat.cast_sub (by exact Nat.two_pow_pos _ : 1 ≤ 2^F.card)]
  dsimp only [C]
  push_cast
  ring

/-- A cyclic character for each selected exterior block and Walsh characters on the interval
give a mean chi-square bound for every partition. The blocks run from most to least significant. -/
theorem hybrid_basis_exterior_runs_mean_chiSq {n b l : ℕ} (hl : l ≤ n) {F : Finset ℕ}
    (hF : F ⊆ range (2*n)) (B : List (ℕ × Bool)) (hw : blockWidth B = 2*n)
    (hg : blockMask B = F \ Ico b (b+l)) :
    ((oddOrders n).card:ℝ)*((1/((oddOrders n).card:ℝ)) *
      ∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F) ≤
      100*((2*n:ℕ)+2:ℝ)^2*maxDivisorCount (2^(2*n))*((2:ℝ)^F.card-1)*
        (B.map fun p => ((p.1:ℝ)+2)^2).prod := by
  have hp (L : List (ℕ × Bool)) : blockCost L^2 = (L.map fun p => ((p.1:ℝ)+2)^2).prod := by
    induction L with
    | nil => simp [blockCost]
    | cons p L ih => change ((↑p.1+2)*blockCost L)^2 = _ * _; rw [mul_pow,ih]; rfl
  rw [← hp]
  refine le_trans ?_ (exterior_sum hl hF B hw hg)
  by_cases hz : (oddOrders n).card = 0
  · simp [card_eq_zero.mp hz]
  · rw [← mul_assoc,one_div,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hz),one_mul]

private def runEdges : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (u,l)::R => insert u (insert (u+l) (runEdges R))

private theorem edge_count (R : List (ℕ × ℕ)) : (runEdges R).card ≤ 2*R.length := by
  induction R with
  | nil => simp [runEdges]
  | cons p R ih =>
    change (insert p.1 (insert (p.1+p.2) (runEdges R))).card ≤ 2*(R.length+1)
    have h₁ := card_insert_le p.1 (insert (p.1+p.2) (runEdges R))
    have h₂ := card_insert_le (p.1+p.2) (runEdges R)
    omega

private theorem between_edges (R : List (ℕ × ℕ)) {a i : ℕ} (hai : a ≤ i)
    (h : ∀ e ∈ runEdges R, e ≤ a ∨ i < e) : a ∈ runsFinset R ↔ i ∈ runsFinset R := by
  induction R with
  | nil => simp [runsFinset]
  | cons p R ih =>
    have h₁ := h p.1 (mem_insert_self ..)
    have h₂ := h (p.1+p.2) (mem_insert_of_mem (mem_insert_self ..))
    have ht := ih fun e he => h e (mem_insert_of_mem (mem_insert_of_mem he))
    change a ∈ Ico p.1 (p.1+p.2) ∪ runsFinset R ↔ i ∈ Ico p.1 (p.1+p.2) ∪ runsFinset R
    rw [mem_union,mem_union]
    refine or_congr ?_ ht
    simp only [mem_Ico]
    omega

private theorem partition_prefix (R : List (ℕ × ℕ)) (m : ℕ) :
    ∃ B : List (ℕ × Bool), blockWidth B = m ∧ blockMask B = runsFinset R ∩ range m ∧
      (∀ p ∈ B, 0 < p.1) ∧ B.length ≤ (runEdges R ∩ range m).card+1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · exact ⟨[], by simpa [blockWidth] using hm.symm, by simp [hm,blockMask],by simp,by simp⟩
    let E := runEdges R ∩ range m
    let T := insert 0 E
    let a := T.max' (insert_nonempty ..)
    have ha : a ∈ T := max'_mem ..
    have ham : a < m := by
      rcases mem_insert.mp ha with hr | hr
      · omega
      · exact mem_range.mp (mem_inter.mp hr).2
    have hconst (i : ℕ) (hi : i < m) (hai : a ≤ i) : a ∈ runsFinset R ↔ i ∈ runsFinset R := by
      apply between_edges R hai
      intro e he
      by_cases h : e < m
      · exact Or.inl (le_max' T _ (mem_insert_of_mem (mem_inter.mpr ⟨he,mem_range.mpr h⟩)))
      · exact Or.inr (by omega)
    obtain ⟨P,hP,hmask,hpos,hlen⟩ := ih a ham
    refine ⟨(m-a,decide (a ∈ runsFinset R))::P, ?_, ?_, ?_, ?_⟩
    · change m-a+blockWidth P = m
      rw [hP,Nat.sub_add_cancel ham.le]
    · ext i
      simp only [blockMask,hP,hmask,decide_eq_true_eq,mem_union,mem_inter,mem_range,Nat.add_sub_of_le ham.le]
      by_cases hi : i < a
      · by_cases h : a ∈ runsFinset R <;> simp [h,hi,hi.not_ge,hi.trans ham]
      · by_cases hj : i < m
        · have he := hconst i hj (by omega)
          by_cases h : a ∈ runsFinset R <;> simp_all [mem_Ico]
        · by_cases h : a ∈ runsFinset R <;> simp [h,hi,hj]
    · simpa only [List.forall_mem_cons] using And.intro (Nat.sub_pos_of_lt ham) hpos
    · by_cases hz : a = 0
      · have hnil : P = [] := by
          cases P with
          | nil => rfl
          | cons p ps =>
            have h := hpos p (List.mem_cons_self ..)
            change p.1+blockWidth ps = a at hP
            omega
        simp [hnil]
      · have hsub : runEdges R ∩ range a ⊂ E := by
          apply (ssubset_iff_of_subset (fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,
            range_mono ham.le (mem_inter.mp h).2⟩)).mpr
          exact ⟨a,(mem_insert.mp ha).resolve_left hz,fun h => (Nat.lt_irrefl a) (mem_range.mp (mem_inter.mp h).2)⟩
        have hc := card_lt_card hsub
        change P.length+1 ≤ E.card+1
        omega

/-- Any union of `t` exterior intervals on the grid has a partition into at most
`2*t+1` positive-length blocks. Intervals may overlap or arrive in any order. -/
theorem exterior_intervals_partition (R : List (ℕ × ℕ)) (m : ℕ) :
    ∃ B : List (ℕ × Bool), blockWidth B = m ∧ blockMask B = runsFinset R ∩ range m ∧
      (∀ p ∈ B, 0 < p.1) ∧ B.length ≤ 2*R.length+1 := by
  obtain ⟨B,hw,hg,hpos,h⟩ := partition_prefix R m
  exact ⟨B,hw,hg,hpos,h.trans (Nat.add_le_add_right
    ((card_le_card inter_subset_left).trans (edge_count R)) 1)⟩

private theorem cost_width (B : List (ℕ × Bool)) {m : ℕ} (hw : blockWidth B ≤ m) :
    blockCost B ≤ ((m:ℝ)+2)^B.length := by
  induction B with
  | nil => simp [blockCost]
  | cons p B ih =>
    change p.1 + blockWidth B ≤ m at hw
    change ((p.1:ℝ)+2)*blockCost B ≤ ((m:ℝ)+2)^(B.length+1)
    rw [pow_succ']
    have hp : (p.1:ℝ) ≤ m := by exact_mod_cast (show p.1 ≤ m by omega)
    exact mul_le_mul (by linarith) (ih (by omega)) (cost_pos B) (by positivity)

/-- A union of `t` exterior intervals costs a polynomial factor of degree `4t+4`
in the full mean chi-square bound. Locations, overlaps, and ordering are arbitrary. -/
theorem fixedMask_exterior_intervals_mean_chiSq {n b l : ℕ} (hl : l ≤ n)
    {F : Finset ℕ} (hF : F ⊆ range (2*n)) (R : List (ℕ × ℕ))
    (hg : F \ Ico b (b+l) = runsFinset R ∩ range (2*n)) :
    (1/((oddOrders n).card:ℝ)) * ∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
      400*((2*n:ℕ)+2:ℝ)^(4*R.length+4)*maxDivisorCount (2^(2*n))*(2:ℝ)^((F.card:ℝ)-n) := by
  obtain ⟨B,hw,hmask,_,hlen⟩ := exterior_intervals_partition R (2*n)
  have H := exterior_sum hl hF B hw (hmask.trans hg.symm)
  have h := mul_le_mul (window_scale n) H (sum_nonneg fun r _ => by unfold marginalChiSq; positivity) (by positivity)
  let D : ℝ := (2*n:ℕ)+2
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) (2*n)]
  have hm : blockCost B ≤ D^(2*R.length+1) :=
    (cost_width B hw.le).trans (pow_le_pow_right₀ hD hlen)
  have hh := mul_le_mul (show (2:ℝ)^F.card-1 ≤ (2:ℝ)^F.card by linarith)
    (pow_le_pow_left₀ (cost_pos B) hm 2) (sq_nonneg _) (by positivity)
  refine h.trans ?_
  rw [Real.rpow_sub (by norm_num),Real.rpow_natCast, Real.rpow_natCast,Real.rpow_neg (by norm_num),Real.rpow_natCast]
  change _ ≤ 400*D^(4*R.length+4)*_*_
  rw [show 4*R.length+4 = 2+(2*R.length+1)*2 by omega,pow_add D,pow_mul D]
  convert mul_le_mul_of_nonneg_left hh (show 0 ≤ 400*D^2*maxDivisorCount (2^(2*n))*
    ((2:ℝ)^n)⁻¹ by positivity) using 1 <;> dsimp only [D] <;> ring

/-- Two intervals at arbitrary separation have full mean chi-square decay at the half-density scale. -/
theorem fixedMask_two_intervals_half_density_mean_chiSq {n a b c d : ℕ}
    (hab : a ≤ b) (hcd : c ≤ d) (hb : b ≤ 2*n) (hd : d ≤ 2*n) :
    let F := Ico a b ∪ Ico c d
    (1/((oddOrders n).card:ℝ)) * ∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
      400*((2*n:ℕ)+2:ℝ)^12*maxDivisorCount (2^(2*n))*(2:ℝ)^((F.card:ℝ)-n) := by
  let F := Ico a b ∪ Ico c d
  have hF : F ⊆ range (2*n) := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact mem_range.mpr ((mem_Ico.mp h).2.trans_le hb)
    · exact mem_range.mpr ((mem_Ico.mp h).2.trans_le hd)
  apply fixedMask_exterior_intervals_mean_chiSq (b := 0) (l := 0) (Nat.zero_le n) hF [(a,b-a),(c,d-c)]
  simp [runsFinset,Nat.add_sub_of_le hab,Nat.add_sub_of_le hcd,show Ico a b ∪ Ico c d = F from rfl,
    inter_eq_left.mpr hF]


/-! ## Paired runs and binomial summation for a scattered exterior -/

private theorem slope_bound : pairedSlope ≤ 8/25 := by
  have hlog : Real.log 2 ≤ 7/10 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    exact le_trans (by norm_num [sum_range_succ,Nat.factorial]) (Real.sum_le_exp_of_nonneg
      (by norm_num : (0:ℝ) ≤ 7/10) 4)
  have hpi : 31/10 ≤ Real.pi := by
    have h := Real.sin_le (x := Real.pi/12) (by positivity)
    rw [show Real.pi/12 = Real.pi/4-Real.pi/6 by ring,Real.sin_sub, Real.sin_pi_div_four,
      Real.cos_pi_div_six,Real.cos_pi_div_four,Real.sin_pi_div_six] at h
    have h₂ : (1414/1000:ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h₃ : (1732/1000:ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    nlinarith only [h,mul_le_mul h₂ (sub_le_sub_right h₃ 1) (by norm_num) (Real.sqrt_nonneg _)]
  have hs : Real.sqrt 2 ≤ 99/70 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold pairedSlope
  rw [div_le_iff₀ Real.pi_pos]
  linarith [mul_le_mul hs hlog (Real.log_nonneg (by norm_num)) (by norm_num)]

private def segment (S : Finset ℕ) (b : ℕ) : ℕ → List Bool
  | 0 => []
  | l+1 => decide (b+l ∈ S) :: segment S b l

private theorem segment_length (S : Finset ℕ) (b l : ℕ) : (segment S b l).length = l := by
  induction l <;> simp [segment, *]

private theorem segment_append (S : Finset ℕ) (b l : ℕ) :
    maskWord S (b+l) = segment S b l ++ maskWord S b := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Nat.add_succ,maskWord, segment, ih,List.cons_append]

private theorem segment_gap (S : Finset ℕ) (b l : ℕ) (h : Disjoint S (Ico b (b+l))) :
    segment S b l = List.replicate l false := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hn : b+l ∉ S := fun hs => disjoint_left.mp h hs (mem_Ico.mpr ⟨by omega,by omega⟩)
    have hd : Disjoint S (Ico b (b+l)) := h.mono_right (fun i hi =>
      mem_Ico.mpr ⟨(mem_Ico.mp hi).1,by have := (mem_Ico.mp hi).2; omega⟩)
    simp [segment,hn,ih hd,List.replicate_succ]

private theorem mass_append (u v : List Bool) {C : ℝ} (hv : ∀ θ, wordMass v θ ≤ C) (θ : ℝ) :
    wordMass (u++v) θ ≤ wordMass u θ * C := by
  induction u generalizing θ with
  | nil => simpa [wordMass,wordWeight] using hv θ
  | cons b u ih =>
    rw [List.cons_append,word_step,word_step,add_mul,mul_assoc,mul_assoc]
    have hp (x : ℝ) : 0 ≤ digitWeight b x := by cases b <;> simp [digitWeight]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (hp _)) (mul_le_mul_of_nonneg_left (ih _) (hp _))

private theorem mass_free (n : ℕ) (θ : ℝ) : wordMass (List.replicate n false) θ = dirichletAvg n θ := by
  induction n generalizing θ with
  | zero => simp [wordMass,wordWeight,avg_zero]
  | succ n ih =>
    rw [List.replicate_succ,word_step,avg_step,ih,ih]
    simp [digitWeight,show Real.pi*(θ+1)/2=Real.pi*θ/2+Real.pi/2 by ring,Real.cos_add_pi_div_two]

private noncomputable def runCost (L : List ℕ) := (L.map (fun t : ℕ => 1+pairedSlope*t)).prod

private theorem run_pos (L : List ℕ) : 0 ≤ runCost L := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  have := slope_nonneg
  positivity

private theorem cylinder_gap {n b : ℕ} (hb : b ≤ n) {S : Finset ℕ}
    (hs : S ⊆ range (2*n)) (hd : Disjoint S (Ico b (b+n))) :
    ∃ L : List ℕ, L.length = S.card ∧ L.sum + L.length ≤ n ∧
      wordMass (maskWord S (2*n)) 0 ≤ ((2*n:ℕ)+2:ℝ)^2 * runCost L := by
  let U := segment S (b+n) (n-b)
  let V := maskWord S b
  have hword : maskWord S (2*n) = U ++ List.replicate n false ++ V := by
    conv_lhs => rw [show 2*n = (b+n)+(n-b) by omega,segment_append,segment_append,segment_gap S b n hd]
    rw [List.append_assoc]
  obtain ⟨u,P,hP,hu,hU⟩ := run_bounds U
  obtain ⟨v,R,hR,hv,hV⟩ := run_bounds V
  have hcount := mask_count S (2*n)
  rw [hword,filter_mem_eq_inter,inter_eq_right.mpr hs] at hcount
  simp [List.count_replicate] at hcount
  have hlen : U.length + V.length = n := by simp [U,V,segment_length,mask_length,Nat.sub_add_cancel hb]
  have hvn : (v:ℝ) ≤ (2*n:ℕ) := by exact_mod_cast (show v ≤ 2*n by omega)
  refine ⟨P++R,by simp only [List.length_append,hP,hR]; omega, by
    simp only [List.sum_append,List.length_append]; omega, ?_⟩
  let D : ℝ := (2*n:ℕ)+2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlow (θ : ℝ) : wordMass V θ ≤ D * runCost R :=
    (hV θ).trans (mul_le_mul_of_nonneg_right ((avg_linear ..).trans (by change (v:ℝ)+2 ≤ (2*n:ℕ)+2; linarith)) (run_pos R))
  have hmid (θ : ℝ) : wordMass (List.replicate n false ++ V) θ ≤ D * (D * runCost R) := by
    refine (mass_append _ _ hlow _).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hD (run_pos R)))
    rw [mass_free]
    refine (avg_linear ..).trans ?_
    dsimp [D]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have htop := hU 0
  rw [avg_at_integer,one_mul] at htop
  rw [hword,List.append_assoc]
  refine (mass_append U _ hmid _).trans ((mul_le_mul_of_nonneg_right htop
    (mul_nonneg hD (mul_nonneg hD (run_pos R)))).trans_eq ?_)
  simp only [runCost,List.map_append,List.prod_append,D]
  ring

private theorem run_mean {n : ℕ} (L : List ℕ) (hl : L.sum+L.length ≤ n) (hp : 0 < L.length) :
    runCost L ≤ (1+8/25*((n:ℝ)/L.length-1))^L.length := by
  let v (t : ℕ) := 1+pairedSlope*t
  have pos {t : ℕ} : 0 ≤ v t := by dsimp [v]; have := slope_nonneg; positivity
  have h := list_amgm (L.map v) (by simpa using hp) (fun t ht => by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht; exact pos)
  have he (P : List ℕ) : (P.map v).sum = (P.length:ℝ)+pairedSlope*P.sum := by
    induction P with
    | nil => simp
    | cons a P ih => simp [ih,v]; ring
  rw [he,List.length_map] at h
  have hlen : (0:ℝ) < L.length := by exact_mod_cast hp
  refine h.trans (pow_le_pow_left₀ (by positivity [slope_nonneg]) ?_ _)
  rw [div_le_iff₀ hlen]
  have hsum : (L.sum:ℝ)+L.length ≤ n := by exact_mod_cast hl
  have hc := mul_le_mul_of_nonneg_right slope_bound (Nat.cast_nonneg (α := ℝ) L.sum)
  field_simp
  linarith only [hc,hsum]

private theorem exterior_mass {n b : ℕ} (hb : b ≤ n) {S : Finset ℕ} (hs : S ⊆ range (2*n))
    (hd : Disjoint S (Ico b (b+n))) :
    mass (2^(2*n)) (fun y => (word S y:ℂ)) 0 ≤ ((2*n:ℕ)+2:ℝ)^2 *
      (2*(1+8/25*((n:ℝ)/S.card-1)))^S.card := by
  rw [← walsh_mass]
  obtain ⟨L,hlen,hfree,h⟩ := cylinder_gap hb hs hd
  simp only [wordMass,mask_length,add_zero] at h
  have H (V : Finset ℕ) :
      ∑ d ∈ range (2^(2*n)), ‖cylinderFourierCoeff (2*n) S (fun j => decide (j ∈ V)) d‖ ≤
        ((2*n:ℕ)+2:ℝ)^2*runCost L := by
    simpa only [word_as_norm (2*n) S hs (fun j => decide (j ∈ V))] using h
  calc
    _ ≤ ∑ d : ZMod (2^(2*n)), ∑ V ∈ S.powerset,
        ‖cylinderFourierCoeff (2*n) S (fun j => decide (j ∈ V)) d.val‖ := by
      apply sum_le_sum
      intro d _
      rw [fourier_cylinders]
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, sign_abs,one_mul] using
        norm_sum_le S.powerset (fun V => (walshSign S V:ℂ)*cylinderFourierCoeff (2*n) S (fun j => decide (j ∈ V)) d.val)
    _ ≤ ∑ V ∈ S.powerset, ((2*n:ℕ)+2:ℝ)^2*runCost L := by
      rw [sum_comm]
      apply sum_le_sum
      intro V _
      rw [grid_sum]
      refine le_trans (le_of_eq (sum_congr rfl fun d hd => ?_)) (H V)
      rw [ZMod.val_natCast_of_lt (mem_range.mp hd)]
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
      rw [mul_left_comm]
      gcongr
      rcases L with _ | ⟨a,L⟩
      · simp only [← hlen,List.length_nil,pow_zero,runCost,List.map_nil,List.prod_nil,le_refl]
      · simpa only [← hlen] using run_mean (a::L) hfree (by simp)


private noncomputable def base (c : ℕ) : ℝ := 2*(1+8/25*((c:ℝ)/2-1))

private noncomputable def binomialBase (c : ℕ) : ℝ := (9+base c^2)/2

private theorem weight_cost {n c q j : ℕ} (hc : 2 ≤ c) (hq : c*q ≤ 2*n) (hj : j ≤ q) :
    ((2*(1+8/25*((n:ℝ)/j-1)))^j)^2 ≤
      (9:ℝ)^((2*(n:ℝ))/c-q) * ((base c^2)^j * 9^(q-j)) := by
  let z : ℝ := 2*n/c
  have hcp : (0:ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hqz : (q:ℝ) ≤ z := by
    rw [le_div_iff₀ hcp]
    exact_mod_cast (Nat.mul_comm q c ▸ hq : q*c ≤ 2*n)
  have hzj : (j:ℝ) ≤ z := (Nat.cast_le.mpr hj).trans hqz
  have hbase : 0 ≤ base c := by unfold base; linarith [Nat.cast_nonneg (α := ℝ) c]
  have comp : ((2*(1+8/25*((n:ℝ)/j-1)))^j) ≤ base c^j * 3^(z-j) := by
    rcases j with _ | i
    · simp only [Nat.cast_zero,sub_zero,pow_zero,one_mul]
      exact Real.one_le_rpow (by norm_num) (by simpa using hzj)
    let w : ℝ := i+1
    have hw : 0 < w := by dsimp [w]; positivity
    let x := z/w
    have hx : 1 ≤ x := (one_le_div hw).mpr (by simpa [w] using hzj)
    have hlog : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact (Real.exp_bound' (by norm_num) (le_refl 1) (n := 4) (by decide)).trans (by norm_num [sum_range_succ,Nat.factorial])
    have h3 : x ≤ (3:ℝ)^(x-1) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      exact (by linarith [Real.add_one_le_exp (x-1)] : x ≤ Real.exp (x-1)).trans
        (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hlog (sub_nonneg.mpr hx)]))
    have he : ((c:ℝ)/2)*x = (n:ℝ)/w := by dsimp [x,z]; field_simp
    have ha : 2*(1+8/25*((n:ℝ)/w-1)) ≤ base c*x := by unfold base; nlinarith only [he,hx]
    have hp := pow_le_pow_left₀ (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) n) hw.le])
      (ha.trans (mul_le_mul_of_nonneg_left h3 hbase)) (i+1)
    rw [mul_pow (base c),← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)] at hp
    have hw' : ((i+1:ℕ):ℝ) = w := by simp [w]
    rw [hw',show (x-1)*w = z-w by dsimp [x]; field_simp] at hp
    simpa only [hw'] using hp
  have hpos : 0 ≤ 2*(1+8/25*((n:ℝ)/j-1)) := by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) j)]
  refine (pow_le_pow_left₀ (pow_nonneg hpos _) comp 2).trans_eq ?_
  rw [mul_pow,← pow_mul, Nat.mul_comm j 2,pow_mul]
  have h₃ : ((3:ℝ)^(z-j))^2 = (9:ℝ)^(z-j) := by
    rw [sq,← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [h₃,show z-j = (z-q)+((q-j:ℕ):ℝ) by rw [Nat.cast_sub hj]; ring,
    Real.rpow_add (by norm_num),Real.rpow_natCast]
  ring

private theorem binomial_cost {n c : ℕ} (hc : 2 ≤ c) (hH : 9 ≤ binomialBase c) (G : Finset ℕ)
    (hq : c*G.card ≤ 2*n) :
    ∑ W ∈ G.powerset, ((2*(1+8/25*((n:ℝ)/W.card-1)))^W.card)^2 ≤
      (2:ℝ)^G.card * (binomialBase c)^((2*(n:ℝ))/c) := by
  refine (sum_le_sum fun W hW => weight_cost hc hq (card_le_card (mem_powerset.mp hW))).trans ?_
  rw [← mul_sum, sum_pow_mul_eq_add_pow]
  have he : base c^2+9 = 2*binomialBase c := by unfold binomialBase; ring
  rw [he,mul_pow,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcp : (0:ℝ) < c := by exact_mod_cast (by omega : 0<c)
  have hq' : (G.card:ℝ) ≤ 2*n/c := (le_div_iff₀ hcp).mpr (by exact_mod_cast ((Nat.mul_comm c G.card) ▸ hq))
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) hH (sub_nonneg.mpr hq')) (by positivity [hH])).trans_eq ?_
  rw [← Real.rpow_add_natCast (by linarith : binomialBase c ≠ 0),sub_add_cancel]

private theorem scattered_sum {n b l c : ℕ} (hl : l ≤ n) (hc : 2 ≤ c) (hH : 9 ≤ binomialBase c)
    {F : Finset ℕ} (hF : F ⊆ range (2*n)) (hout : c*(F \ Ico b (b+l)).card ≤ 2*n) :
    ∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
      100*((2*n:ℕ)+2:ℝ)^6*maxDivisorCount (2^(2*n))*(2:ℝ)^F.card*(binomialBase c)^((2*(n:ℝ))/c) := by
  let b' := min b n
  let I := Ico b' (b'+n)
  let A := F ∩ I
  let G := F \ I
  let T := A.powerset ×ˢ G.powerset
  let C : ℝ := 100*((2*n:ℕ)+2:ℝ)^6*maxDivisorCount (2^(2*n))
  let cost (W : Finset ℕ) := ((2*(1+8/25*((n:ℝ)/W.card-1)))^W.card)^2
  let U (q : Finset ℕ × Finset ℕ) (r : ℕ) :=
    ‖cut (2*n) r (fun y => (word q.1 y:ℂ)*(word q.2 y:ℂ))‖^2
  have hout' : c*G.card ≤ 2*n := by
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans hout
    intro i hi
    obtain ⟨hfi,hi⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨hfi,fun h => hi (mem_Ico.mpr ?_)⟩
    have hf := mem_range.mp (hF hfi)
    have hh := mem_Ico.mp h
    dsimp [b']; omega
  have hAG := split_mask F I
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he (r : ℕ) : marginalChiSq (2*n) (shorOrderLaw (2*n) r) F = ∑ q ∈ T, U q r :=
    hybrid_parseval (r := r) (A := A) (G := G) hF hAG.1 hAG.2 G.powerset (fun S y => (word S y:ℂ)) (word_gram G)
  have row (q : Finset ℕ × Finset ℕ) (hq : q ∈ T) :
      ∑ r ∈ oddOrders n, U q r ≤ C*cost q.2 := by
    change q ∈ A.powerset ×ˢ G.powerset at hq
    obtain ⟨ha,hg⟩ := mem_product.mp hq
    have hs := mem_powerset.mp hg
    have h := cut_interval (b := b') (le_refl n) ((mem_powerset.mp ha).trans (inter_subset_right (s₁ := F)))
      (fun y => (word q.2 y:ℂ))
    have hdis : Disjoint q.2 I := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hs hi)).2
    have hm := exterior_mass (S := q.2) (n := n) (b := b') (min_le_right b n)
      (hs.trans (sdiff_subset.trans hF)) hdis
    have hh := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hm 2
    refine h.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
    dsimp only [C,cost]; ring
  simp_rw [he]
  rw [sum_comm]
  refine (sum_le_sum row).trans ?_
  rw [← mul_sum,sum_product]
  simp only [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (binomial_cost hc hH G hout') (by positivity)) hC).trans_eq ?_
  have hcard : F.card = A.card+G.card := (congrArg Finset.card hAG.1.symm).trans (card_union_of_disjoint hAG.2)
  rw [hcard,pow_add]
  dsimp only [C]
  ring


private theorem scattered_rate {n b l c e d : ℕ} (hl : l ≤ n) (hc : 2 ≤ c)
    (hH : 9 ≤ binomialBase c) (he : e ≠ 0) (hd : binomialBase c^e ≤ (2:ℝ)^d)
    {F : Finset ℕ} (hF : F ⊆ range (2*n)) (hout : c*(F \ Ico b (b+l)).card ≤ 2*n)
    {a : ℝ} (hk : (F.card:ℝ) ≤ a*(2*n)) :
    (1/((oddOrders n).card:ℝ))*∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
      400*((2*n:ℕ)+2:ℝ)^6*maxDivisorCount (2^(2*n))*
        (2:ℝ)^(-(n:ℝ)+a*(2*n)+((d:ℝ)/e)*(2*n/c)) := by
  have hB : binomialBase c ≤ (2:ℝ)^((d:ℝ)/e) := by
    apply le_of_pow_le_pow_left₀ he (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num),div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr he),Real.rpow_natCast]
    exact hd
  have h := mul_le_mul (window_scale n) (scattered_sum hl hc hH hF hout)
    (sum_nonneg fun r _ => by unfold marginalChiSq; positivity) (by positivity)
  have hk' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hk
  rw [Real.rpow_natCast] at hk'
  have hB' := Real.rpow_le_rpow (by linarith : 0 ≤ binomialBase c) hB (by positivity : 0 ≤ (2*(n:ℝ))/c)
  refine h.trans ?_
  rw [Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) ((d:ℝ)/e)]
  convert mul_le_mul_of_nonneg_left (mul_le_mul hk' hB' (by positivity [show 0 ≤ binomialBase c by linarith])
    (by positivity)) (show 0 ≤ 400*((2*n:ℕ)+2:ℝ)^6*maxDivisorCount (2^(2*n))*(2:ℝ)^(-(n:ℝ)) by positivity) using 1 <;> ring

/-- At density three sevenths, up to one arbitrarily placed exterior bit per 144
positions is compatible with exponential mean chi-square decay. -/
theorem fixedMask_localized_three_sevenths_mean_chiSq {n b l : ℕ} (hl : l ≤ n)
    {F : Finset ℕ} (hF : F ⊆ range (2*n)) (hk : 7*F.card ≤ 3*(2*n))
    (hout : 144*(F \ Ico b (b+l)).card ≤ 2*n) :
    (1/((oddOrders n).card:ℝ))*∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
      400*((2*n:ℕ)+2:ℝ)^6*maxDivisorCount (2^(2*n))*(2:ℝ)^(-(2*(n:ℝ))/4032) := by
  have hH : binomialBase 144 = 1412221/1250 := by norm_num [binomialBase,base]
  have hsmall : binomialBase 144 ≤ 1131 := by rw [hH]; norm_num
  have h := scattered_rate (a := 3/7) (e := 4) (d := 41) hl (by decide : 2 ≤ 144)
    (by rw [hH]; norm_num) (by decide) ((pow_le_pow_left₀ (by rw [hH]; norm_num) hsmall 4).trans (by exact_mod_cast (show (1131:ℕ)^4 < 2^41 by decide).le))
    hF hout (by
      have h : (7:ℝ)*F.card ≤ 3*(2*n) := by exact_mod_cast hk
      linarith)
  convert h using 2
  congr 1
  push_cast
  ring

/-- At density three eighths the exterior allowance increases to one bit per 64 positions. -/
theorem fixedMask_localized_three_eighths_wider_exterior {n b l : ℕ} (hl : l ≤ n)
    {F : Finset ℕ} (hF : F ⊆ range (2*n)) (hk : 8*F.card ≤ 3*(2*n))
    (hout : 64*(F \ Ico b (b+l)).card ≤ 2*n) :
    (1/((oddOrders n).card:ℝ))*∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
      400*((2*n:ℕ)+2:ℝ)^6*maxDivisorCount (2^(2*n))*(2:ℝ)^(-(2*(n:ℝ))/1024) := by
  have hH : binomialBase 64 = 303741/1250 := by norm_num [binomialBase,base]
  have hsmall : binomialBase 64 ≤ 244 := by rw [hH]; norm_num
  have h := scattered_rate (a := 3/8) (e := 16) (d := 127) hl (by decide : 2 ≤ 64)
    (by rw [hH]; norm_num) (by decide) ((pow_le_pow_left₀ (by rw [hH]; norm_num) hsmall 16).trans (by exact_mod_cast (show (244:ℕ)^16 < 2^127 by decide).le))
    hF hout (by
      have h : (8:ℝ)*F.card ≤ 3*(2*n) := by exact_mod_cast hk
      linarith)
  convert h using 2
  congr 1
  push_cast
  ring

#print axioms walsh_fourier_l1_le_53_over_40_pow
#print axioms singleWalsh_uniform_power_saving
#print axioms singleWalsh_uniform_l1_power_saving
#print axioms singleWalsh_typical_order_decay
#print axioms thueMorse_fourier_l1_ge_21_over_16_pow
#print axioms thueMorse_base_comparison
#print axioms thueMorse_persistent_spike
#print axioms thueMorse_fourth_moment_lower
#print axioms hybrid_basis_exterior_runs_mean_chiSq
#print axioms exterior_intervals_partition
#print axioms fixedMask_exterior_intervals_mean_chiSq
#print axioms fixedMask_two_intervals_half_density_mean_chiSq
#print axioms fixedMask_localized_three_sevenths_mean_chiSq
#print axioms fixedMask_localized_three_eighths_wider_exterior

end ShorResearch.UniformWalshAndHybridBasis

