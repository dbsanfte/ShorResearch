import ShorResearch.PreconditionedCeiling
import ShorResearch.OffDiagonalStructure
import ShorResearch.UniformWalshAndHybridBasis

/-!
# Simultaneous and preconditioned scattered readout

The characteristic function uses positive phase and counting measure.
A mask lists the queried bits, as in `marginalChiSq` and `freqCosProd`.
-/

namespace ShorResearch.SimultaneousAndSharpCeiling

open Finset ReadoutPhaseTransition SingleWalshReadout PreconditionedCeiling ScatteredReadout
open private residueChar residueChar_nat residueChar_val normSq_sum from
  ShorResearch.WhiteBoxAlgebraBarriers
open private sum_grid digit wordValue word_grid wordMoment transfer transfer_free transfer_blank
  blocks word_runs word_value_prod block_counts spectral_energy weighted_test mass_sum weight_nonneg
  weight_sum assignment log_power_check queried_bound blank_one mask_moment gibbs_test norm_test
  diag_mean norm_at_zero weight_eq_square real_symbol_zero char_bounds from
  ShorResearch.PreconditionedCeiling
open private grid_sum phase phase_neg_nat phase_nat char_sum char_eq generator generator_order
  reflected_sum law_collision law_nonneg law_mass window_image window_card pair_coset coeff_column
  coeff_nonneg cut_le_one cutCoeff sum_blocks cut_nonneg from ShorResearch.SingleWalshReadout
open private marginal_cylinder chi_eq sum_marginal_mul marginal_sum maskWord mask_length mask_count
  sum_parity pattern_mem abs_cos_shift from ShorResearch.ReadoutPhaseTransition
open private fejer_lower single_peak from ShorResearch.UniformWalshAndHybridBasis
open private parseval readout_pi_lt_four from ShorResearch.ReadoutLowerBounds
open private AdaptiveTree.leafPattern_card AdaptiveTree.leafPattern_subset_range
  eq_sum_two_pow_filter_testBit sum_two_pow_lt_of_subset_range testBit_sum_two_pow from
  ShorResearch.ScatteredReadout

/-- Quadrature combines two real Fourier symbols of either sign on the original label budget. -/
theorem complex_twoRecovery_shared_budget_bound {ι : Type*} [Fintype ι] {Q : ℕ} [NeZero Q]
    (shift : ι → ZMod Q) {Λ : ι → ℝ} {Y D : ι → ℂ}
    (hY : RecoveryBudget Λ Y) (hD : RecoveryBudget Λ D) :
    let H := fun i => (Y i + Complex.I * D i) / 2
    RecoveryBudget Λ H ∧ ∀ (d : ZMod Q) (y s : ℝ),
      labelledSymbol shift Y d = y → labelledSymbol shift D d = s →
      max |y| |s| / 2 ≤ ‖labelledSymbol shift H d‖ := by
  have hI : RecoveryBudget Λ (fun i => Complex.I * D i) :=
    ⟨hD.nonneg, fun i hi => by simp [hD.supported i hi], by
      simpa [recoveryCost, norm_mul] using hD.cost⟩
  refine ⟨(twoRecovery_shared_budget_bound shift hY hI).1, ?_⟩
  intro d y s hy hs
  have he : labelledSymbol shift (fun i => (Y i + Complex.I * D i)/2) d =
      ((y : ℂ) + Complex.I * s)/2 := by
    rw [← hy, ← hs]
    unfold labelledSymbol
    rw [mul_sum, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [he, norm_div, Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact max_le (by simpa using Complex.abs_re_le_norm ((y : ℂ) + Complex.I * s))
    (by simpa using Complex.abs_im_le_norm ((y : ℂ) + Complex.I * s))

/-! ## Physical marginals and the spatial diagonal -/

private theorem sum_centered_sq (r : ℕ) (u : ℝ) :
    6 * ∑ i ∈ range r, ((i:ℝ)-u)^2 =
      r * (2*(r:ℝ)^2-3*r+1-6*u*(r-1)+6*u^2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

-- Index the nearest bins by their centered remainders. The inverse of the odd order
-- on the dyadic grid gives distinct bins, including the exact peak at zero.
private theorem peak_set {m r : ℕ} (ho : Odd r) (hr : r ≤ 2^m) :
    ∃ S ⊆ range (2^m), S.card = r ∧ 13/18 ≤ ∑ y ∈ S, shorOrderLaw m r y := by
  let Q := 2^m
  obtain ⟨u, hu⟩ : ∃ u, r = 2*u+1 := ho
  have hpos : 0 < r := by omega
  have hq : 0 < Q := by dsimp [Q]; positivity
  have rp : (0:ℝ) < r := by exact_mod_cast hpos
  have qp : (0:ℝ) < Q := by exact_mod_cast hq
  let R := ZMod.unitOfCoprime r ((show Odd r from ⟨u,hu⟩).coprime_two_right.pow_right m)
  let Y (i : ℕ) : ZMod Q := (↑(R⁻¹) : ZMod Q) * (i-u)
  have key (i : ℕ) : (r : ZMod Q) * Y i + u = i := by
    change (R : ZMod Q) * ((↑(R⁻¹) : ZMod Q) * _) + _ = _
    rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  have hinj : Set.InjOn (fun i => (Y i).val) (range r) := by
    intro i hi j hj he
    have h : Y i = Y j := ZMod.val_injective Q he
    have eq := (key i).symm.trans ((congrArg (fun z : ZMod Q => r*z+u) h).trans (key j))
    simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hr),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hr)] using congrArg ZMod.val eq
  refine ⟨(range r).image (fun i => (Y i).val), ?_, (card_image_of_injOn hinj).trans (card_range r), ?_⟩
  · exact fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact mem_range.mpr (Y i).val_lt
  rw [sum_image hinj]
  have point (i : ℕ) (hi : i ∈ range r) :
      1-(10/3)*(((i:ℝ)-u)/r)^2 ≤ r * shorOrderLaw m r (Y i).val := by
    let y := (Y i).val
    let j := (r*y+u)/Q
    have modEq : (r*y+u)%Q = i := by
      have e : ((r*y+u : ℕ) : ZMod Q) = i := by push_cast; simpa [y] using key i
      have hiq : i < Q := (mem_range.mp hi).trans_le hr
      simpa only [ZMod.val_natCast] using (congrArg ZMod.val e).trans (ZMod.val_natCast_of_lt hiq)
    have natEq := Nat.mod_add_div (r*y+u) Q
    rw [modEq] at natEq
    have eq : (i:ℝ) + Q*j = r*y+u := by exact_mod_cast natEq
    let x := ((i:ℝ)-u)/r
    have hx : |x| ≤ 3/4 := by
      have h₁ : (i:ℝ) < r := by exact_mod_cast mem_range.mp hi
      have h₂ : (r:ℝ) = 2*u+1 := by exact_mod_cast hu
      rw [abs_le]
      have hiu : (i:ℝ) ≤ 2*u := by exact_mod_cast (show i ≤ 2*u by have := mem_range.mp hi; omega)
      exact ⟨(le_div_iff₀ rp).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i]),
        (div_le_iff₀ rp).mpr (by linarith)⟩
    have arg : x/Q = (y:ℝ)/Q-(j:ℝ)/r := by
      dsimp [x]
      field_simp
      linarith
    have h := fejer_lower hq (le_refl |x|) hx
    rw [arg, sq_abs] at h
    exact (show 1-10/3*x^2 ≤ (1-5*x^2/3)^2 by nlinarith [sq_nonneg (x^2)]).trans
      (h.trans (single_peak hpos j y))
  have h := sum_le_sum point
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← mul_sum,
    div_pow, ← sum_div] at h
  have hc := sum_centered_sq r u
  have hru : (r:ℝ) = 2*u+1 := by exact_mod_cast hu
  have s : (∑ i ∈ range r, ((i:ℝ)-u)^2) ≤ (r:ℝ)^3/12 := by
    rw [hru] at hc ⊢
    nlinarith only [hc, Nat.cast_nonneg (α := ℝ) u]
  have hs : (∑ i ∈ range r, ((i:ℝ)-u)^2)/(r:ℝ)^2 ≤ r/12 := by
    apply (div_le_iff₀ (sq_pos_of_pos rp)).mpr
    linarith only [s]
  apply le_of_mul_le_mul_left (a := (r:ℝ)) _ rp
  linarith only [h,hs]

private theorem tv_set_lower {m : ℕ} (p : ℕ → ℝ) (hp : ∀ y, 0 ≤ p y)
    (hm : ∑ y ∈ range (2^m), p y = 1) (F S : Finset ℕ) (hS : S ⊆ range (2^m)) :
    (∑ y ∈ S, p y) - S.card / (2:ℝ)^F.card ≤ marginalTV m p F := by
  let T := S.image (readBits F)
  let w (v : Finset ℕ) := marginalProb m p F v - (2 : ℝ)⁻¹^F.card
  have hT : T ⊆ F.powerset := by
    intro v hv
    obtain ⟨y, _, rfl⟩ := mem_image.mp hv
    exact mem_powerset.mpr (filter_subset ..)
  have hz : ∑ v ∈ F.powerset, w v = 0 := by
    simp [w, sum_sub_distrib, marginal_sum, hm, inv_pow]
  have hTV : ∑ v ∈ T, w v ≤ marginalTV m p F := by
    have a := sum_le_sum (s := T) fun v _ => le_abs_self (w v)
    have b := sum_le_sum (s := F.powerset \ T) fun v _ => neg_le_abs (w v)
    rw [sum_neg_distrib] at b
    have split := sum_sdiff hT (f := w)
    rw [hz] at split
    unfold marginalTV
    change _ ≤ 1/2 * ∑ v ∈ F.powerset, |w v|
    rw [← sum_sdiff hT]
    linarith
  have mass : ∑ y ∈ S, p y ≤ ∑ v ∈ T, marginalProb m p F v := by
    have hh := sum_marginal_mul m p F (fun v => if v ∈ T then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, inter_eq_right.mpr hT] at hh
    rw [hh, ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun y hy => mem_filter.mpr ⟨hS hy, mem_image_of_mem _ hy⟩)
      fun y _ _ => hp y
  have hc : (T.card:ℝ) ≤ S.card := by exact_mod_cast card_image_le
  simp only [w, sum_sub_distrib, sum_const, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv] at hTV
  linarith only [mass, hTV, div_le_div_of_nonneg_right hc (show (0:ℝ) ≤ 2^F.card by positivity)]

/-- Every half-density marginal has odd-window mean total variation at least seven over 288. -/
theorem oddWindow_halfDensity_mean_tv_ge_seven_over_288 {n : ℕ} (hn : 4 ≤ n) {F : Finset ℕ}
    (hk : F.card = n) :
    7/288 ≤ (1 / ((oddOrders n).card : ℝ)) *
      ∑ r ∈ oddOrders n, marginalTV (2*n) (shorOrderLaw (2*n) r) F := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  let n := 4+s
  let K := 2^s
  let f (i : ℕ) := 8*K+2*i+1
  let X (r : ℕ) := marginalTV (2*n) (shorOrderLaw (2*n) r) F
  have hM : 2^n = 16*K := by simp [n,K,pow_add]
  have hwin : oddOrders n = (range (4*K)).image f := by
    rw [show n = (2+s)+2 by dsimp [n]; omega, window_image, pow_add]
    norm_num [K,f, ← Nat.mul_assoc]
  have hinj : Function.Injective f := by intro i j he; dsimp [f] at he; omega
  have low (i : ℕ) (hi : i ∈ range K) : 7/72 ≤ X (f i) := by
    have hr : f i ≤ 10*K := by have := mem_range.mp hi; dsimp [f]; omega
    have hq : f i ≤ 2^(2*n) := (show f i ≤ 2^n by rw [hM]; omega).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨S, hS, hc, hs⟩ := peak_set (show Odd (f i) from ⟨4*K+i, by dsimp [f]; omega⟩) hq
    have h := tv_set_lower _ (law_nonneg (2*n) (f i)) (law_mass (2*n) (f i)) F S hS
    rw [hc,hk] at h
    have hscale : (2:ℝ)^n = 16*K := by exact_mod_cast hM
    have frac : (f i:ℝ) / 2^n ≤ 5/8 := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [hscale]
      have hh : (f i:ℝ) ≤ 10*K := by exact_mod_cast hr
      linarith
    change _ ≤ marginalTV _ _ _
    linarith
  change _ ≤ _ * ∑ r ∈ oddOrders n, X r
  rw [hwin, card_image_of_injective _ hinj, card_range, sum_image hinj.injOn, one_div,
    ← div_eq_inv_mul, le_div_iff₀ (by dsimp [K]; positivity)]
  have h := (sum_le_sum low).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show K ≤ 4*K by omega)) (fun i _ _ => by unfold X marginalTV; positivity))
  simp only [sum_const, card_range, nsmul_eq_mul] at h
  push_cast
  linarith

private theorem window_order {n r : ℕ} (hr : r ∈ oddOrders n) : 1 < r ∧ Odd r := by
  obtain ⟨hw,ho⟩ := mem_filter.mp hr
  exact ⟨(Nat.one_le_pow _ _ (by decide)).trans_lt (mem_Ioc.mp hw).1,ho⟩

/-- Parseval on the dyadic grid gives two disjoint triangular lifts per positive return.
The largest return is the integer quotient because an odd order in the window cannot divide the grid. -/
theorem shorOrderLaw_diag_sum_formula {n r : ℕ} (hr : r ∈ oddOrders n) :
    let m := 2*n
    let Q := 2^m
    (∑ y : ZMod Q, shorOrderLaw m r y.val ^ 2) =
      (1/(Q:ℝ)) * (1+2*∑ h ∈ Ico 1 (Q/r+1), (1-(h:ℝ)*r/Q)^2) := by
  let m := 2*n
  let Q := 2^m
  have ⟨hr₁,ho⟩ := window_order hr
  have hp : 0 < r := by omega
  have hq : (0:ℝ) < Q := by dsimp [Q]; positivity
  have hnd : ¬r ∣ Q := fun h => (by omega : r ≠ 1)
    (Nat.eq_one_of_dvd_coprimes (ho.coprime_two_right.pow_right m) dvd_rfl h)
  let f (d : ℕ) : ℝ := if r ∣ d then (1-(d:ℝ)/Q)^2 else 0
  have point (d : ℕ) (hd : d ∈ range Q) :
      ‖shorCharFunc (generator r) Q d‖^2 = f d + f (Q-d) := by
    have hle := (mem_range.mp hd).le
    have dis (h₁ : r ∣ d) (h₂ : r ∣ Q-d) := hnd ((Nat.add_sub_of_le hle) ▸ dvd_add h₁ h₂)
    have e := char_eq m r (d : ZMod Q)
    rw [ZMod.val_natCast_of_lt (mem_range.mp hd)] at e
    rw [← e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold shorFourierCoeff
    change ((if r ∣ (d:ZMod Q).val then _ else _) + _)^2 = _
    rw [ZMod.val_natCast_of_lt (mem_range.mp hd)]
    rw [← show (Q:ℝ) = 2^m by simp [Q]]
    change ((if r ∣ d then ((Q-d:ℕ):ℝ)/(Q:ℝ) else 0) +
      (if r ∣ Q-d then (d:ℝ)/(Q:ℝ) else 0))^2 = _
    unfold f
    rw [Nat.cast_sub hle]
    split_ifs with a b c <;> first | exact (dis a b).elim | (field_simp; ring)
  have hsplit := reflected_sum f Q
  have fz : f 0 = 1 := by simp [f]
  have fend : f Q = 0 := by simp [f,hnd]
  rw [fz,fend,add_zero] at hsplit
  have imageEq : (range Q).filter (r ∣ ·) = (range (Q/r+1)).image (· * r) := by
    ext d
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨d/r, Nat.lt_succ_of_le (Nat.div_le_div_right hd.le), Nat.div_mul_cancel h⟩
    · rintro ⟨j,hj,rfl⟩
      have le := (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ hj)
      exact ⟨lt_of_le_of_ne le (fun he => hnd (he ▸ dvd_mul_left r j)), dvd_mul_left r j⟩
  have fs : ∑ d ∈ range Q, f d = 1+∑ h ∈ Ico 1 (Q/r+1), (1-(h:ℝ)*r/Q)^2 := by
    simp only [f, ← sum_filter, imageEq]
    rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hp he)]
    push_cast
    rw [sum_range_eq_add_Ico _ (Nat.succ_pos _)]
    simp
  change (∑ y : ZMod Q, shorOrderLaw m r y.val ^ 2) = _
  rw [sum_grid Q (fun y => shorOrderLaw m r y ^ 2)]
  rw [show (∑ y ∈ range Q, shorOrderLaw m r y ^ 2) = _ from
    ReadoutLowerBounds.full_grid_parseval (generator r) m]
  change (Q:ℝ)⁻¹ * _ = 1/(Q:ℝ) * _
  simp only [one_div]
  congr 1
  rw [sum_congr rfl point, sum_add_distrib]
  linarith only [hsplit,fs]

private theorem ramp_upper (Q r N : ℕ) (hN : N*r ≤ Q) :
    3*(r:ℝ)*(∑ i ∈ range N, ((Q:ℝ)-(i+1)*r)^2) ≤
      (Q:ℝ)^3-((Q:ℝ)-N*r)^3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have lo := ih (by rw [Nat.succ_mul] at hN; omega)
    have h : 0 ≤ (Q:ℝ)-(N+1)*r := sub_nonneg.mpr (by exact_mod_cast hN)
    rw [sum_range_succ, Nat.cast_succ]
    nlinarith only [lo, mul_nonneg h (sq_nonneg (r:ℝ)), pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]

/-- The full collision probability differs from the continuum triangular integral by at most one grid atom. -/
theorem shorOrderLaw_diag_sum_error {n r : ℕ} (hr : r ∈ oddOrders n) :
    let m := 2*n
    let Q := 2^m
    |(∑ y : ZMod Q, shorOrderLaw m r y.val^2) - 2/(3*(r:ℝ))| ≤ 1/(Q:ℝ) := by
  let m := 2*n
  let Q := 2^m
  have hrp : 0 < r := Nat.zero_lt_of_lt (window_order hr).1
  have rp : (0:ℝ) < r := by exact_mod_cast hrp
  have qp : (0:ℝ) < Q := by dsimp [Q]; positivity
  have lo := law_collision m r hrp
  rw [← sum_grid Q (fun y => shorOrderLaw m r y^2)] at lo
  dsimp only
  rw [abs_of_nonneg (sub_nonneg.mpr lo), shorOrderLaw_diag_sum_formula hr]
  change 1/(Q:ℝ)*(1+2*∑ h ∈ Ico 1 (Q/r+1), (1-(h:ℝ)*r/Q)^2) - _ ≤ _
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have term (i : ℕ) : (1-((1+i:ℕ):ℝ)*r/Q)^2 = ((Q:ℝ)-(i+1)*r)^2/Q^2 := by
    push_cast
    field_simp
    ring
  simp_rw [term, ← sum_div]
  have hmul := Nat.div_mul_le_self Q r
  have hp : 0 ≤ (Q:ℝ)-(Q/r:ℕ)*r := sub_nonneg.mpr (by exact_mod_cast hmul)
  have h := ramp_upper Q r (Q/r) hmul
  field_simp
  nlinarith only [h,pow_nonneg hp 3]

/-- Unnormalized characteristic function of a real law on a cyclic grid. -/
noncomputable def lawSymbol {Q : ℕ} [NeZero Q] (p : ZMod Q → ℝ) (d : ZMod Q) : ℂ :=
  labelledSymbol id (fun y => (p y : ℂ)) d

private theorem cyclic_parseval {Q : ℕ} [NeZero Q] (p : ZMod Q → ℝ) :
    ∑ y, p y^2 = (Q:ℝ)⁻¹ * ∑ d, ‖lawSymbol p d‖^2 := by
  have h := parseval Q (Nat.pos_of_ne_zero (NeZero.ne Q)) (fun y => p y)
  rw [grid_sum (fun y => p y^2), h, grid_sum (fun d => ‖lawSymbol p d‖^2)]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  congr 2
  unfold lawSymbol labelledSymbol
  rw [grid_sum]
  apply sum_congr rfl
  intro y _
  congr 1
  simp only [id_eq]
  rw [← Nat.cast_mul, ← Nat.cast_mul, residueChar_nat, WhiteBoxAlgebraBarriers.addChar,
    ReadoutLowerBounds.phase]
  push_cast
  congr 1
  ring

private theorem cylinder_symbol {m : ℕ} (F : Finset ℕ) (v : ℕ → Bool) (d : ZMod (2^m)) :
    (∑ y : ZMod (2^m), (cylinderIndicator m F v y.val : ℂ) * phase (2^m) (-(d*y))) =
      (2:ℂ)^m * cylinderFourierCoeff m F v d.val := by
  unfold cylinderFourierCoeff
  push_cast
  rw [mul_div_cancel₀ _ (pow_ne_zero m (by norm_num : (2:ℂ) ≠ 0)), grid_sum]
  apply sum_congr rfl
  intro y hy
  rw [ZMod.val_natCast_of_lt (mem_range.mp hy)]
  congr 1
  conv_lhs => rw [← ZMod.natCast_zmod_val d, ← Nat.cast_mul, phase_neg_nat]
  push_cast
  rfl

private theorem marginal_symbol {m : ℕ} (F : Finset ℕ) {V : Finset ℕ} (hv : V ⊆ F)
    (p : ZMod (2^m) → ℝ) (d : ZMod (2^m)) :
    lawSymbol (fun b : ZMod (2^m) => marginalProb m (fun x => p (x+b)) F V) d =
      lawSymbol p d * ((2:ℂ)^m * cylinderFourierCoeff m F (fun j => decide (j ∈ V)) d.val) := by
  let C (y : ZMod (2^m)) := cylinderIndicator m F (fun j => decide (j ∈ V)) y.val
  have marg (b : ZMod (2^m)) :
      marginalProb m (fun x => p (x+b)) F V = ∑ y, p (y+b)*C y := by
    rw [marginal_cylinder _ _ hv, grid_sum]
    exact sum_congr rfl fun y hy => by simp [C,ZMod.val_natCast_of_lt (mem_range.mp hy)]
  have tone (y b : ZMod (2^m)) : phase (2^m) (d*b) =
      phase (2^m) (d*(y+b)) * phase (2^m) (-(d*y)) := by
    rw [← AddChar.map_add_eq_mul, mul_add, add_neg_cancel_comm]
  change (∑ b, (_ : ℂ) * phase (2^m) (d*b)) = _
  simp_rw [marg, Complex.ofReal_sum, sum_mul]
  rw [sum_comm, ← cylinder_symbol]
  change _ = (∑ z, (p z:ℂ)*phase (2^m) (d*z)) * ∑ y, (C y:ℂ)*phase (2^m) (-(d*y))
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← Equiv.sum_comp (Equiv.addLeft y) (fun z => (p z : ℂ)*phase (2^m) (d*z)), sum_mul]
  exact sum_congr rfl fun b _ => by rw [tone y b]; simp only [Complex.ofReal_mul, Equiv.coe_addLeft]; ring

private theorem translated_mass {m : ℕ} (p : ZMod (2^m) → ℝ) (hp : ∑ y, p y = 1)
    (b : ZMod (2^m)) : ∑ y ∈ range (2^m), p (y+b) = 1 := by
  rw [← grid_sum (fun y => p (y+b)), ← hp]
  exact Equiv.sum_comp (Equiv.addRight b) p

/-- Averaging the physical marginal chi-square over all translates leaves precisely the nonzero
Fourier diagonal. Unit mass suffices for the identity. -/
theorem dithered_chiSq_eq_diagonal {m : ℕ} (p : ZMod (2^m) → ℝ) (hp : ∑ y, p y = 1)
    (F : Finset ℕ) (hF : F ⊆ range m) :
    (∑ b : ZMod (2^m), marginalChiSq m (fun y => p (y+b)) F) / (2:ℝ)^m =
      ∑ d ∈ univ.erase 0, ‖lawSymbol p d‖^2 * (freqCosProd m F d.val)^2 := by
  let T (d : ZMod (2^m)) := ‖lawSymbol p d‖^2 * (freqCosProd m F d.val)^2
  have cylinder (V : Finset ℕ) (hv : V ∈ F.powerset) :
      (2:ℝ)^F.card * ((2:ℝ)^F.card * ∑ b : ZMod (2^m), (marginalProb m (fun y => p (y+b)) F V)^2) =
        (2:ℝ)^m * ∑ d, T d := by
    rw [cyclic_parseval (fun b : ZMod (2^m) => marginalProb m (fun y => p (y+b)) F V), Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [marginal_symbol F (mem_powerset.mp hv), norm_mul, norm_pow, Complex.norm_ofNat]
    simp only [mul_sum]
    apply sum_congr rfl
    intro d _
    dsimp only [T]
    rw [← scaled_norm_cylinderFourierCoeff F hF (fun j => decide (j ∈ V)) d.val]
    field_simp
  have hs := sum_congr rfl cylinder
  simp only [← mul_sum, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
  rw [mul_left_comm ((2:ℝ)^m)] at hs
  have h := mul_left_cancel₀ (by positivity : (2:ℝ)^F.card ≠ 0) hs
  have zero : T 0 = 1 := by
    have e : lawSymbol p 0 = 1 := by
      simpa [lawSymbol,labelledSymbol,← Complex.ofReal_sum] using congrArg (fun x : ℝ => (x:ℂ)) hp
    simp [T,e,freqCosProd]
  change _ = ∑ d ∈ univ.erase 0, T d
  simp_rw [chi_eq m _ (translated_mass p hp _) F]
  rw [sum_sub_distrib, ← mul_sum, sum_comm, h, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, div_eq_iff (by positivity)]
  rw [← add_sum_erase univ T (mem_univ 0), zero]
  ring

private theorem subgroup_chi {m b r : ℕ} (hb : b ≤ m) (ho : Odd r) (hr : 2*2^b ≤ r)
    (F : Finset ℕ) :
    let P (x : ZMod (2^m)) := shorOrderLaw m r x.val
    let X (z : ZMod (2^m)) := marginalChiSq m (fun y => P (y+z)) F
    (2:ℝ)^b * ∑ j ∈ range (2^(m-b)), X ((j:ℕ)*(2^b:ℕ)) = ∑ z, X z := by
  let P (x : ZMod (2^m)) := shorOrderLaw m r x.val
  let J := range (2^(m-b))
  let z (j : ℕ) := (j : ZMod (2^m))*(2^b : ℕ)
  have pair (x y : ZMod (2^m)) :
      (2:ℝ)^b * ∑ j ∈ J, P (x+z j)*P (y+z j) = ∑ a, P (x+a)*P (y+a) := by
    have h := pair_coset hb ho hr x (y-x)
    change (2:ℝ)^b * ∑ j ∈ J, P (x+z j)*P (x+z j+(y-x)) = ∑ a, P a * P (a+(y-x)) at h
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun a => P a * P (a+(y-x)))] at h
    simpa only [Equiv.coe_addLeft, show ∀ a, x+a+(y-x) = y+a by intro a; abel] using h
  have point (V : Finset ℕ) :
      (2:ℝ)^b * ∑ j ∈ J, (marginalProb m (fun y => P (y+z j)) F V)^2 =
        ∑ a : ZMod (2^m), (marginalProb m (fun y => P (y+a)) F V)^2 := by
    let S := (range (2^m)).filter fun y => readBits F y = V
    have expand (a : ZMod (2^m)) : (marginalProb m (fun y => P (y+a)) F V)^2 =
        ∑ x ∈ S, ∑ y ∈ S, P (x+a)*P (y+a) := by
      simp only [marginalProb, ← sum_filter, sq, sum_mul, mul_sum, S]
      rw [sum_comm]
    simp_rw [expand]
    rw [sum_comm (s := J), sum_comm (s := univ), mul_sum]
    apply sum_congr rfl
    intro x _
    rw [sum_comm (s := J), sum_comm (s := univ), mul_sum]
    exact sum_congr rfl fun y _ => pair x y
  have pm : ∑ y, P y = 1 := (sum_grid _ _).trans (law_mass m r)
  have sumV := sum_congr (s₁ := F.powerset) rfl fun V _ => point V
  simp only [← mul_sum] at sumV
  change (2:ℝ)^b * ∑ j ∈ J, marginalChiSq m (fun y => P (y+z j)) F =
    ∑ a : ZMod (2^m), marginalChiSq m (fun y => P (y+a)) F
  simp_rw [chi_eq _ _ (translated_mass P pm _) F]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_comm (s := J), sum_comm (s := univ)]
  simp only [J, sum_const, card_range, card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]
  have card : (2:ℝ)^b*2^(m-b) = 2^m := by rw [← pow_add, Nat.add_sub_of_le hb]
  rw [mul_sub, mul_left_comm, sumV, card]

/-- A subgroup of size four times the order scale already realizes the full translation average. -/
theorem dithered_subgroup_eq_diagonal {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (F : Finset ℕ) (hF : F ⊆ range (2*n)) :
    let m := 2*n
    (∑ j ∈ range (4*2^n), marginalChiSq m (fun y => shorOrderLaw m r
      ((y : ZMod (2^m)) + j*(2^(m-(n+2)) : ℕ)).val) F) / (4*(2:ℝ)^n) =
      ∑ d ∈ univ.erase 0, (shorFourierCoeff m r d)^2*(freqCosProd m F d.val)^2 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  let n := 2+s
  let m := 2*n
  let P (x : ZMod (2^m)) := shorOrderLaw m r x.val
  have hb : m-(n+2) = s := by dsimp [m,n]; omega
  have hs : s ≤ m := by dsimp [m,n]; omega
  have ho := (window_order hr).2
  have hr' := (mem_Ioc.mp (mem_filter.mp hr).1).1
  rw [show 2+s-1=s+1 by omega, pow_succ, Nat.mul_comm] at hr'
  have h := subgroup_chi hs ho hr'.le F
  have hK : 2^(m-s) = 4*2^n := by rw [show m-s=2+n by dsimp [m,n]; omega,pow_add]; rfl
  let X (a : ZMod (2^m)) := marginalChiSq m (fun y => P (y+a)) F
  change (2:ℝ)^s * ∑ j ∈ range (2^(m-s)), X ((j:ℕ)*(2^s:ℕ)) = ∑ a, X a at h
  rw [hK] at h
  have pm : ∑ y, P y = 1 := (sum_grid _ _).trans (law_mass m r)
  have all := dithered_chiSq_eq_diagonal P pm F hF
  have coeff (d : ZMod (2^m)) : lawSymbol P d = (shorFourierCoeff m r d : ℂ) := char_sum m r d
  simp_rw [coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs] at all
  change (∑ a, X a)/(2:ℝ)^m = _ at all
  change (∑ j ∈ range (4*2^n), X ((j:ℕ)*(2^(m-(n+2)):ℕ))) / (4*(2:ℝ)^n) = _
  rw [hb, ← all, ← h, show (2:ℝ)^m = 2^s*(4*2^n) by
    rw [show m = s+(2+n) by dsimp [m,n]; omega, pow_add, pow_add]; norm_num]
  field_simp

/-- The fixed-mask odd-window mean under subgroup dither is at most eight times the divisor
maximum times the queried assignment count divided by the order scale. -/
theorem dithered_half_density_mean_chiSq {n : ℕ} (hn : 2 ≤ n)
    (F : Finset ℕ) (hF : F ⊆ range (2*n)) :
    let m := 2*n
    (1 / ((oddOrders n).card : ℝ)) * (∑ r ∈ oddOrders n,
      (∑ j ∈ range (4*2^n), marginalChiSq m (fun y => shorOrderLaw m r
        ((y : ZMod (2^m))+j*(2^(m-(n+2)):ℕ)).val) F)/(4*(2:ℝ)^n)) ≤
      8 * maxDivisorCount (2^m) * (2:ℝ)^F.card / (2:ℝ)^n := by
  let m := 2*n
  let A (d : ZMod (2^m)) := (freqCosProd m F d.val)^2
  let D : ℝ := maxDivisorCount (2^m)
  have col (d : ZMod (2^m)) (hd : d ∈ univ.erase 0) :
      ∑ r ∈ oddOrders n, (shorFourierCoeff m r d)^2 ≤ 2*D := by
    have hd' := (mem_erase.mp hd).1
    refine le_trans (sum_le_sum fun r _ => ?_) (coeff_column (oddOrders n) hd')
    have h := cut_le_one m r d
    rw [cutCoeff, ite_eq_right hd'] at h
    nlinarith only [mul_nonneg (coeff_nonneg m r d) (sub_nonneg.mpr h)]
  dsimp only
  rw [sum_congr rfl fun r hr => dithered_subgroup_eq_diagonal hn hr F hF, sum_comm]
  change _ * (∑ d ∈ univ.erase 0, ∑ r ∈ oddOrders n, _ * A d) ≤ _
  simp_rw [← sum_mul]
  have total : (∑ d ∈ univ.erase 0, A d) ≤ (2:ℝ)^F.card := by
    rw [← freqCosProd_sq_sum m F hF, ← sum_grid (2^m) (fun d => (freqCosProd m F d)^2)]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) fun _ _ _ => sq_nonneg _
  have bound := sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (col d hd) (sq_nonneg _ : 0 ≤ A d)
  rw [← mul_sum] at bound
  have all := bound.trans (mul_le_mul_of_nonneg_left total (by dsimp [D]; positivity))
  have hc : ((oddOrders n).card:ℝ)*4 = (2:ℝ)^n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm, window_card, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    norm_num
  have hc' : 0 < ((oddOrders n).card:ℝ) := by nlinarith [show (0:ℝ)<2^n by positivity]
  change _ ≤ 8*D*(2:ℝ)^F.card/2^n
  rw [← hc, one_div, ← div_eq_inv_mul, div_le_div_iff₀ hc' (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right all hc'.le]

/-! ## Entropy of the paired branches -/

private noncomputable def information (x : ℝ) := -x*Real.log x

private theorem information_mul (x y : ℝ) :
    information (x*y) = x*information y + information x*y := by
  by_cases hx : x = 0
  · simp [hx, information]
  by_cases hy : y = 0
  · simp [hy, information]
  rw [information, Real.log_mul hx hy]
  unfold information
  ring

-- Integrating the convexity inequality for the reciprocal at 1-xt and 1-(1-x)t
-- gives the quadratic lower bound for binary entropy, with equality at a fair bit.
private theorem entropy_quadratic {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    4*x*(1-x)*Real.log 2 ≤ information x + information (1-x) := by
  rcases hx.1.eq_or_lt with h | h
  · simp [← h,information]
  rcases hx.2.eq_or_lt with h' | h'
  · simp [h',information]
  let y := 1-x
  have hy : 0 < y := sub_pos.mpr h'
  let f (t : ℝ) := -Real.log (1-y*t)/y - Real.log (1-x*t)/x + 4*Real.log (1-t/2)
  let g (t : ℝ) := 1/(1-y*t) + 1/(1-x*t) - 2/(1-t/2)
  have pos (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      0 < 1-y*t ∧ 0 < 1-x*t ∧ 0 < 1-t/2 := by
    have h₁ := mul_le_of_le_one_right hy.le ht.2
    have h₂ := mul_le_of_le_one_right h.le ht.2
    dsimp only [y] at *
    exact ⟨by linarith,by linarith,by linarith [ht.2]⟩
  have deriv (t : ℝ) (ht : t ∈ Set.Icc 0 1) : HasDerivAt f (g t) t := by
    obtain ⟨a,b,c⟩ := pos t ht
    have logder (v : ℝ) (hv : 1-v*t ≠ 0) := (((hasDerivAt_id t).const_mul v).const_sub 1).log hv
    have hd := (((logder y a.ne').neg.div_const y).sub ((logder x b.ne').div_const x)).add
      ((logder (1/2) (by linarith) ).const_mul 4)
    convert hd using 1
    · funext z
      dsimp [f]
      ring_nf
    · dsimp [g]
      rw [show 1/2*t = t/2 by ring]
      field_simp
      ring
  have mono : MonotoneOn f (Set.Icc 0 1) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc _ _) (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (deriv t (interior_subset ht)).hasDerivWithinAt) (by
      intro t ht
      obtain ⟨a,b,c⟩ := pos t (interior_subset ht)
      let A := 1-y*t
      let B := 1-x*t
      have e : 1-t/2 = (A+B)/2 := by dsimp [A,B,y]; ring
      change 0 ≤ 1/A+1/B-2/(1-t/2)
      rw [e]
      have pa : 0 < A := a
      have pb : 0 < B := b
      field_simp
      nlinarith only [sq_nonneg (A-B)])
  have hh := mono (show 0 ∈ Set.Icc (0:ℝ) 1 by norm_num) (show 1 ∈ Set.Icc (0:ℝ) 1 by norm_num)
    zero_le_one
  simp only [f,mul_zero,sub_zero,Real.log_one,neg_zero,zero_div,sub_self,mul_one,mul_zero,add_zero] at hh
  rw [show 1-y=x by dsimp [y]; ring, show (1:ℝ)-1/2=2⁻¹ by norm_num,Real.log_inv] at hh
  field_simp at hh
  unfold information
  dsimp only [y] at hh
  linarith

private theorem binary_row (θ : ℝ) :
    Real.log 2 * (Real.sin (2*θ))^2 ≤
      information (Real.cos θ ^ 2) + information (Real.sin θ ^ 2) := by
  have h := entropy_quadratic (x := Real.cos θ^2)
    ⟨sq_nonneg _,by nlinarith only [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.sin θ)]⟩
  rw [← Real.sin_sq] at h
  rw [Real.sin_two_mul]
  linarith only [h]

private noncomputable def branchWeight (b : Bool) (x : ℝ) :=
  (digit (b == false) x)^2

private noncomputable def wordInformation (l : List Bool) (x : ℝ) :=
  (∑ i ∈ range (2^l.length), information (wordValue false l ((i:ℝ)+x)^2)) / (2:ℝ)^l.count true

private theorem branch_weight_sum (b : Bool) (x : ℝ) :
    branchWeight b x + branchWeight b (x+1) = if b then 2 else 1 := by
  cases b <;> simp [branchWeight, digit, sq_abs, show Real.pi*(x+1)/2 = Real.pi*x/2+Real.pi/2 by ring,
    Real.cos_add_pi_div_two, Real.cos_sq_add_sin_sq, one_add_one_eq_two]

private theorem word_weight_mass (l : List Bool) (x : ℝ) :
    ∑ i ∈ range (2^l.length), wordValue false l ((i:ℝ)+x)^2 = (2:ℝ)^l.count true := by
  rw [word_grid]
  induction l generalizing x with
  | nil => simp [wordMoment]
  | cons b l ih =>
    change branchWeight b x * _ + branchWeight b (x+1) * _ = _
    simp only [ih, ← add_mul, branch_weight_sum]
    cases b <;> simp [pow_succ,mul_comm]

private theorem information_step (b : Bool) (l : List Bool) (x : ℝ) :
    wordInformation (b::l) x = (branchWeight b x * wordInformation l (x/2) +
      branchWeight b (x+1)*wordInformation l ((x+1)/2) +
      information (branchWeight b x) + information (branchWeight b (x+1))) /
      (if b then 2 else 1) := by
  have term (i e : ℕ) :
      information (wordValue false (b::l) (((2*i+e:ℕ):ℝ)+x)^2) =
        branchWeight b (x+e)*information (wordValue false l (i+(x+e)/2)^2) +
        information (branchWeight b (x+e))*wordValue false l (i+(x+e)/2)^2 := by
    push_cast
    rw [wordValue, mul_pow, information_mul,
      show (2*(i:ℝ)+e+x)/2 = i+(x+e)/2 by ring]
    have per : digit (b == false) (2*i+e+x) = digit (b == false) (x+e) := by
      unfold digit
      rw [show Real.pi*(2*i+e+x)/2 = Real.pi*(x+e)/2+i*Real.pi by ring,
        Real.cos_add_nat_mul_pi,abs_mul,abs_pow]
      norm_num
    rw [per]
    rfl
  have even (i : ℕ) := term i 0
  simp only [Nat.cast_zero,add_zero] at even
  have odd (i : ℕ) := term i 1
  simp only [Nat.cast_one] at odd
  unfold wordInformation
  rw [List.length_cons, pow_succ', sum_parity]
  simp_rw [even, odd, sum_add_distrib, ← mul_sum, word_weight_mass]
  cases b <;> simp [pow_succ] <;> field_simp <;> ring_nf <;> ac_rfl

private theorem free_entropy (x : ℝ) :
    Real.log 2 * Real.sin (Real.pi*x)^2 ≤
      information (branchWeight false x) + information (branchWeight false (x+1)) := by
  have h := binary_row (Real.pi*x/2)
  rw [show 2*(Real.pi*x/2) = Real.pi*x by ring] at h
  simpa [branchWeight, digit, show Real.pi*(x+1)/2=Real.pi*x/2+Real.pi/2 by ring,
    Real.cos_add_pi_div_two, sq_abs] using h

private theorem information_blocks (l : List Bool) (x : ℝ) :
    l.length * Real.log 2/2 ≤ wordInformation (blocks l) x := by
  induction l generalizing x with
  | nil => simp [blocks,wordInformation,wordValue,information]
  | cons b l ih =>
    let L := l.length * Real.log 2/2
    have liftFree (f : ℝ → ℝ) (hf : ∀ t, L ≤ f t) (t : ℝ) :
        L + Real.log 2 * Real.sin (Real.pi*t)^2 ≤
          branchWeight false t * f (t/2) + branchWeight false (t+1) * f ((t+1)/2) +
          information (branchWeight false t) + information (branchWeight false (t+1)) := by
      have a := mul_le_mul_of_nonneg_left (hf (t/2)) (sq_nonneg _ : 0 ≤ branchWeight false t)
      have b' := mul_le_mul_of_nonneg_left (hf ((t+1)/2)) (sq_nonneg _ : 0 ≤ branchWeight false (t+1))
      have w := branch_weight_sum false t
      simp only [Bool.false_eq_true,ite_false] at w
      change branchWeight false t * L ≤ branchWeight false t * f (t/2) at a
      change branchWeight false (t+1) * L ≤ branchWeight false (t+1) * f ((t+1)/2) at b'
      linarith only [a,b',free_entropy t,congrArg (· * L) w]
    have base (t : ℝ) : L ≤ wordInformation (false::blocks l) t := by
      rw [information_step]
      simp only [Bool.false_eq_true,ite_false,div_one]
      exact le_trans (le_add_of_nonneg_right (by positivity)) (liftFree _ ih t)
    let tail := if b then false::blocks l else blocks l
    have ht (t : ℝ) : L ≤ wordInformation tail t := by cases b <;> first | exact base t | exact ih t
    have step (t : ℝ) : L+Real.log 2 * Real.sin (Real.pi*t)^2 ≤ wordInformation (false::tail) t := by
      simpa only [information_step,Bool.false_eq_true,ite_false,div_one] using liftFree _ ht t
    have he : blocks (b::l) = true::false::tail := by cases b <;> rfl
    rw [he,information_step]
    simp [branchWeight,digit,information]
    have h₂ := step ((x+1)/2)
    rw [show Real.pi*((x+1)/2)=Real.pi*(x/2)+Real.pi/2 by ring,Real.sin_add_pi_div_two] at h₂
    have h₁ := step (x/2)
    dsimp [L] at h₁ h₂
    linarith only [h₁,h₂,congrArg (Real.log 2 * ·) (Real.sin_sq_add_cos_sq (Real.pi*(x/2)))]

/-- For a mechanical word with one or two free bits after each queried bit in the inverse
doubling traversal, the mean free-branch information is at least half a bit per query. -/
theorem paired_free_branch_entropy_lower {a b : ℕ} (hb : 0 < b) (ha : 0 < a)
    (h₂ : 2*a ≤ b) (h₃ : b ≤ 3*a) (t : ℕ) :
    let m := b*t
    let F := mechanicalMask a b t
    let A := freqCosProd m F
    (F.card:ℝ)/2 ≤ -2 * ∑ d ∈ range (2^m),
      (A d^2/(2:ℝ)^F.card) * (Real.log (A d)/Real.log 2) := by
  let m := b*t
  let F := mechanicalMask a b t
  have hF : F ⊆ range m := filter_subset _ _
  obtain ⟨l,hl⟩ := word_runs hb ha h₂ h₃ t
  have h := information_blocks l 0
  have hk := (block_counts l).1
  rw [← hl,mask_count,filter_mem_eq_inter,inter_eq_right.mpr hF] at hk
  rw [← hk,← hl,wordInformation,mask_length,mask_count,filter_mem_eq_inter,inter_eq_right.mpr hF] at h
  have val (i : ℕ) : wordValue false (maskWord F m) (i:ℝ) = freqCosProd m F i := by
    rw [word_value_prod,freqCosProd]
    simp only [decide_eq_false_iff_not, ← prod_filter]
    congr 1
    ext j
    simp
  simp only [add_zero] at h
  change _ ≤ (∑ i ∈ range (2^m), information (wordValue false (maskWord F m) i ^ 2)) / _ at h
  simp_rw [val,information,Real.log_pow] at h
  dsimp only
  change (F.card:ℝ)/2 ≤ -2 * ∑ d ∈ range (2^m),
    (freqCosProd m F d ^2/(2:ℝ)^F.card)*(Real.log (freqCosProd m F d)/Real.log 2)
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  simp_rw [← mul_div_assoc, div_mul_eq_mul_div, ← sum_div, ← mul_div_assoc]
  apply (le_div_iff₀ lp).mpr
  convert h using 1
  · ring
  · rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    push_cast
    ring

/-! ## The mixed-radix eighth moment -/

private noncomputable def eighthNorm {ι : Type*} [Fintype ι] (f : ι → ℝ) :=
  (∑ i, f i ^ 8) ^ (1/8 : ℝ)

private theorem eighth_norm_pow {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    eighthNorm f ^ 8 = ∑ i, f i ^ 8 := by
  simpa only [eighthNorm,one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n := 8)
    (sum_nonneg (s := univ) fun i _ => Even.pow_nonneg (by decide : Even 8) (f i)) (by decide)

private theorem eighth_norm_sum {ι κ : Type*} [Fintype κ] (s : Finset ι) (f : ι → κ → ℝ)
    (hf : ∀ i y, 0 ≤ f i y) :
    eighthNorm (fun y => ∑ i ∈ s, f i y) ≤ ∑ i ∈ s, eighthNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [eighthNorm, Real.zero_rpow]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    refine le_trans ?_ (add_le_add_right ih (eighthNorm (f a)))
    have h := Real.Lp_add_le_of_nonneg univ (f := f a) (g := fun y => ∑ i ∈ s, f i y)
      (by norm_num : (1:ℝ) ≤ 8) (fun y _ => hf a y) (fun y _ => sum_nonneg fun i _ => hf i y)
    simpa only [eighthNorm,Real.rpow_ofNat] using h

/-- The eighth-power convolution bounds for two radix blocks multiply. The low-digit carry
may select a different permutation of the high-digit output in every low input and output
fibre. Ordinary mixed-radix addition selects translations. -/
theorem mixedRadix_l2_to_l8_tensor_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → ι → ℝ) (T : κ → κ → ℝ) (hK : ∀ x i, 0 ≤ K x i) (hT : ∀ y j, 0 ≤ T y j)
    (carry : ι → ι → Equiv.Perm κ) {B C : ℝ} (hC : 0 ≤ C)
    (low : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) →
      ∑ x, (∑ i, K x i * u i)^8 ≤ B * (∑ i, u i^2)^4)
    (high : ∀ w : κ → ℝ, (∀ j, 0 ≤ w j) →
      ∑ y, (∑ j, T y j * w j)^8 ≤ C * (∑ j, w j^2)^4)
    (v : ι → κ → ℂ) :
    ∑ x, ∑ y, ‖∑ i, (K x i : ℂ) * ∑ j, (T (carry x i y) j : ℂ) * v i j‖^8 ≤
      (B*C) * (∑ i, ∑ j, ‖v i j‖^2)^4 := by
  let V (i : ι) := Real.sqrt (∑ j, ‖v i j‖^2)
  let W (x i : ι) (y : κ) := ∑ j, T (carry x i y) j * ‖v i j‖
  have sqV (i : ι) : V i ^ 2 = ∑ j, ‖v i j‖^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have wn (x i : ι) (y : κ) : 0 ≤ W x i y := sum_nonneg fun _ _ => mul_nonneg (hT ..) (norm_nonneg _)
  let c := C^(1/8 : ℝ)
  have c8 : c^8 = C := by
    simpa only [c,one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n := 8) hC (by decide)
  have row (x i : ι) :
      eighthNorm (fun y => K x i * W x i y) ≤ c*(K x i*V i) := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by dsimp [c,V]; positivity [hK x i])
    rw [eighth_norm_pow, mul_pow,c8,mul_pow,show V i ^ 8 = (V i^2)^4 by ring,sqV]
    simp only [mul_pow, ← mul_sum, W]
    rw [Equiv.sum_comp (carry x i) (fun y => (∑ j, T y j * ‖v i j‖)^8),mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (high (fun j => ‖v i j‖) (fun _ => norm_nonneg _))
      (pow_nonneg (hK x i) _)
  have total (x : ι) :
      ∑ y, ‖∑ i, (K x i:ℂ) * ∑ j, (T (carry x i y) j:ℂ)*v i j‖^8 ≤ C*(∑ i, K x i*V i)^8 := by
    let U (y : κ) := ∑ i, K x i * W x i y
    have posU (y : κ) : 0 ≤ U y := sum_nonneg fun i _ => mul_nonneg (hK x i) (wn ..)
    have dom (y : κ) : ‖∑ i, (K x i:ℂ)*∑ j, (T (carry x i y) j:ℂ)*v i j‖ ≤ U y := by
      refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hK x i)]
      apply mul_le_mul_of_nonneg_left _ (hK x i)
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hT ..),W] using
        norm_sum_le univ (fun j => (T (carry x i y) j:ℂ)*v i j)
    refine (sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (dom y) 8).trans ?_
    have bound := (eighth_norm_sum univ (fun i y => K x i*W x i y)
      (fun i y => mul_nonneg (hK x i) (wn x i y))).trans (sum_le_sum fun i _ => row x i)
    rw [← mul_sum] at bound
    change eighthNorm U ≤ _ at bound
    have hU : 0 ≤ eighthNorm U := Real.rpow_nonneg (sum_nonneg fun y _ => pow_nonneg (posU y) 8) _
    have h := pow_le_pow_left₀ hU bound 8
    simpa only [eighth_norm_pow,mul_pow,c8] using h
  have h := sum_le_sum (s := univ) fun x _ => total x
  rw [← mul_sum] at h
  have hl := low V (fun i => Real.sqrt_nonneg _)
  simp_rw [sqV] at hl
  exact h.trans ((mul_le_mul_of_nonneg_left hl hC).trans_eq (by ring))


-- Twelve times the common grid denominator makes all eighty Bernstein coefficients integral.
private def bernsteinNumerator (j : ℤ) (k : Fin 5) : ℤ :=
  let a := 16^4+24*16^3*j-8*16^2*j^2-32*16*j^3+17*j^4
  let b := 24*16^3-16*16^2*j-96*16*j^2+68*j^3
  let c := -8*16^2-96*16*j+102*j^2
  let d := -32*16+68*j
  ![12*a,12*a+3*b,12*a+6*b+2*c,12*a+9*b+6*c+3*d,12*(a+b+c+d+17)] k

private theorem bernstein_rows : ∀ j : Fin 16, ∀ k : Fin 5,
    1000*bernsteinNumerator j.val k ≤ 1009*(12*8*16^4) := by decide +kernel

private theorem quartic_bound (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    (1+24*x-8*x^2-32*x^3+17*x^4)/8 ≤ 1009/1000 := by
  let j := min 15 ⌊16*x⌋₊
  let u := 16*x-j
  let v := 1-u
  have je : (j:ℝ) ≤ 16*x := (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (by positivity [hx.1]))
  have up : u ≤ 1 := by
    by_cases h : 15 ≤ ⌊16*x⌋₊
    · dsimp [u,j]; rw [min_eq_left h]; push_cast; linarith only [hx.2]
    · dsimp [u,j]; rw [min_eq_right (by omega)]; linarith only [Nat.lt_floor_add_one (16*x)]
  have un : 0 ≤ u := sub_nonneg.mpr je
  have vn : 0 ≤ v := sub_nonneg.mpr up
  let w : Fin 5 → ℝ := ![v^4,4*u*v^3,6*u^2*v^2,4*u^3*v,u^4]
  have wn (k : Fin 5) : 0 ≤ w k := by fin_cases k <;> dsimp [w] <;> positivity
  have total : ∑ k, w k=1 := by simp [Fin.sum_univ_succ,w,v]; ring
  have row (k : Fin 5) : (1000:ℝ)*bernsteinNumerator j k ≤ 1009*(12*8*16^4) := by
    have h := bernstein_rows ⟨j,Nat.lt_of_le_of_lt (min_le_left ..) (by decide : 15<16)⟩ k
    exact_mod_cast h
  have hh := sum_le_sum (s := univ) fun k _ => mul_le_mul_of_nonneg_right (row k) (wn k)
  simp only [mul_assoc,← mul_sum,total,mul_one] at hh
  have he : (∑ k, (bernsteinNumerator j k:ℝ)*w k) =
       (12*8*16^4)*((1+24*x-8*x^2-32*x^3+17*x^4)/8) := by
    simp [Fin.sum_univ_succ,w,v,u,bernsteinNumerator]
    ring
  rw [he] at hh
  linarith only [hh]

private theorem even_pair (w p : ℝ) :
    (w+p)^8+(w-p)^8 =
      2*(w^2)^4+56*(w^2)^3*p^2+140*(w^2)^2*(p^2)^2+56*w^2*(p^2)^3+2*(p^2)^4 := by ring

private theorem pair_curve {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hs : x+z ≤ 1) :
    (2*x^4+28*x^3*z+70*x^2*z^2+28*x*z^3+z^4)/8 ≤ 1009/1000 := by
  have h : z ≤ 1-x := by linarith only [hs]
  calc
    _ ≤ (2*x^4+28*x^3*(1-x)+70*x^2*(1-x)^2+28*x*(1-x)^3+(1-x)^4)/8 := by gcongr
    _ = (1+24*x-8*x^2-32*x^3+17*x^4)/8 := by ring
    _ ≤ _ := quartic_bound x ⟨hx,by linarith only [hz,hs]⟩

private theorem circle_four_bound (w p q : ℝ) (hs : w^2+(p^2+q^2) ≤ 1) :
    ((w+p)^8+(w-q)^8+(w-p)^8+(w+q)^8)/16 ≤ 1009/1000 := by
  have e := even_pair w p
  have e' := even_pair w q
  let x := w^2
  let z := p^2+q^2
  have hh := pair_curve (sq_nonneg w) (add_nonneg (sq_nonneg p) (sq_nonneg q)) hs
  change (2*x^4+28*x^3*z+70*x^2*z^2+28*x*z^3+z^4)/8 ≤ _ at hh
  have h (j : ℕ) (hj : j ≠ 0) : (p^2)^j+(q^2)^j ≤ z^j :=
    pow_add_pow_le (sq_nonneg p) (sq_nonneg q) hj
  have hz : z = p^2+q^2 := rfl
  have h₂ := mul_le_mul_of_nonneg_left (h 2 (by decide)) (sq_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_left (h 3 (by decide)) (sq_nonneg w)
  change x * _ ≤ x * _ at h₃
  change (w+p)^8+(w-p)^8 = 2*x^4+56*x^3*p^2+140*x^2*(p^2)^2+56*x*(p^2)^3+2*(p^2)^4 at e
  change (w+q)^8+(w-q)^8 = 2*x^4+56*x^3*q^2+140*x^2*(q^2)^2+56*x*(q^2)^3+2*(q^2)^4 at e'
  -- Keep the four linear-form powers atomic in the final comparison.
  generalize (w+p)^8 = a at e ⊢
  generalize (w-p)^8 = b at e ⊢
  generalize (w+q)^8 = c at e' ⊢
  generalize (w-q)^8 = d at e' ⊢
  linarith only [hh,e,e',h₂,h₃,h 4 (by decide),congrArg (x^3 * ·) hz]

/-- The normalized two-entry moving sum on the four-cycle has eighth-power norm
at most 1009/1000 on the real unit sphere. -/
theorem two_digit_eighth_moment_bound (a b c d : ℝ) (hn : a^2+b^2+c^2+d^2=1) :
    ((a+b)^8+(b+c)^8+(c+d)^8+(d+a)^8)/16 ≤ 1009/1000 := by
  let w := (a+b+c+d)/2
  let p := (a+b-c-d)/2
  let q := (a-b-c+d)/2
  have hs : w^2+(p^2+q^2) ≤ 1 := by dsimp [w,p,q]; nlinarith only [hn,sq_nonneg (a-b+c-d)]
  have h := circle_four_bound w p q hs
  rw [show w+p=a+b by dsimp [w,p]; ring, show w-q=b+c by dsimp [w,q]; ring,
    show w-p=c+d by dsimp [w,p]; ring, show w+q=d+a by dsimp [w,q]; ring] at h
  exact h

private noncomputable def scalarProduct {ι : Type*} [Fintype ι] (f g : ι → ℝ) := ∑ i, f i*g i

private def squareTensor {ι : Type*} (f : ι → ℝ) (i : ι × ι) := f i.1*f i.2

private theorem tensor_scalar {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    scalarProduct (squareTensor f) (squareTensor g) = scalarProduct f g ^ 2 := by
  simp only [scalarProduct,squareTensor,Fintype.sum_prod_type,sq,sum_mul,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem frame_form {ι κ : Type*} [Fintype ι] [Fintype κ] (X : ι → κ → ℝ) (w : ι → ℝ) :
    ∑ j, (∑ i, w i*X i j)^2 = ∑ i, ∑ k, w i*w k*scalarProduct (X i) (X k) := by
  simp only [sq,sum_mul,mul_sum,scalarProduct]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

private theorem frame_bound {ι κ : Type*} [Fintype ι] [Fintype κ] (X : ι → κ → ℝ)
    (v : κ → ℝ) (hn : scalarProduct v v = 1) (w : ι → ℝ) :
    (∑ i, w i*scalarProduct (X i) v)^2 ≤ ∑ i, ∑ k, w i*w k*scalarProduct (X i) (X k) := by
  have h := sum_mul_sq_le_sq_mul_sq univ v (fun j => ∑ i, w i*X i j)
  have lhs : ∑ j, v j*(∑ i, w i*X i j) = ∑ i, w i*scalarProduct (X i) v := by
    simp only [scalarProduct,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have mass : ∑ j, v j^2 = 1 := by simpa only [scalarProduct,sq] using hn
  simpa only [lhs,mass,one_mul,frame_form] using h

/-- Entry of the normalized four-point moving sum on the eight-cycle. -/
def blockDigit (x j : Fin 8) : ℚ := if (j-x).val < 4 then 1/2 else 0

private def stencil (s : Fin 4) : Fin 8 → ℤ :=
  ![![1,-1,1,-1,1,-1,1,-1], ![1,0,-1,0,1,0,-1,0], ![1,0,0,0,-1,0,0,0],
    ![7,-5,0,5,-7,5,0,-5]] s

private def stencilCost : Fin 4 → ℤ := ![2163,5152,288,160]

private def blockGram (x y : Fin 8) : ℚ := ∑ j, blockDigit x j * blockDigit y j

private theorem block_gram_row : ∀ x : Fin 8, ∑ y, blockGram x y^2 = 11/4 := by
  simp only [blockGram,Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide +kernel

-- The four squared stencils resolve the alternating, period-four, and two
-- anti-periodic modes. The constant mode has Gram eigenvalue 113/64.
private theorem stencil_identity : ∀ x y : Fin 8,
    143360 * ((if x=y then (29/20:ℚ) else 0) + 101/2560 - blockGram x y^4) =
      ∑ s, ∑ j, ((stencilCost s * stencil s (x-j) * stencil s (y-j) : ℤ) : ℚ) := by
  simp only [blockGram,Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide +kernel

private noncomputable def blockRow (x j : Fin 8) : ℝ := blockDigit x j

private theorem block_row_gram (x y : Fin 8) :
    scalarProduct (blockRow x) (blockRow y) = (blockGram x y : ℝ) := by
  simp [scalarProduct,blockRow,blockGram]

private theorem block_four_form (w : Fin 8 → ℝ) :
    ∑ i, ∑ j, w i*w j*(blockGram i j : ℝ)^4 ≤
      29/20*(∑ i, w i^2) + 101/2560*(∑ i, w i)^2 := by
  let X (s : Fin 4) (i j : Fin 8) : ℝ := stencil s (i-j)
  have form (s : Fin 4) : 0 ≤ ∑ i, ∑ j, w i*w j*((stencilCost s:ℝ)*scalarProduct (X s i) (X s j)) := by
    simp_rw [show ∀ i j, w i*w j*((stencilCost s:ℝ)*scalarProduct (X s i) (X s j)) =
      stencilCost s*(w i*w j*scalarProduct (X s i) (X s j)) by intros; ring, ← mul_sum, ← frame_form]
    have hc : ∀ s, (0:ℤ) ≤ stencilCost s := by decide
    exact mul_nonneg (by exact_mod_cast hc s) (sum_nonneg fun _ _ => sq_nonneg _)
  have point (i j : Fin 8) :
      (∑ s, (stencilCost s:ℝ)*scalarProduct (X s i) (X s j)) =
        143360*((if i=j then 29/20 else 0)+101/2560-(blockGram i j:ℝ)^4) := by
    have h := congrArg (fun a : ℚ => (a:ℝ)) (stencil_identity i j)
    push_cast at h
    norm_cast at h ⊢
    simpa [X,scalarProduct,mul_sum,mul_assoc,apply_ite Rat.cast] using h.symm
  have h := sum_nonneg (s := univ) fun s _ => form s
  rw [sum_comm] at h
  simp_rw [sum_comm (s := (univ : Finset (Fin 4))), ← mul_sum,point] at h
  have diag (i : Fin 8) : (∑ j, w i*w j*(if i=j then 29/20 else 0)) = 29/20*(w i)^2 := by
    simp [mul_ite,sq]
    ring
  have entry (i j : Fin 8) :
      w i*w j*(143360*((if i=j then 29/20 else 0)+101/2560-(blockGram i j:ℝ)^4)) =
        143360*(w i*w j*(if i=j then 29/20 else 0) + 101/2560*(w i*w j) -
        w i*w j*(blockGram i j:ℝ)^4) := by ring
  simp only [entry,← mul_sum,sum_sub_distrib,sum_add_distrib,diag,← sum_mul] at h
  nlinarith only [h]

private theorem block_two_form (w : Fin 8 → ℝ) :
    ∑ i, ∑ j, w i*w j*(blockGram i j:ℝ)^2 ≤ 11/4*(∑ i, w i^2) := by
  have row (i : Fin 8) : (∑ j, (blockGram i j:ℝ)^2) = 11/4 := by
    simpa using congrArg (fun q : ℚ => (q:ℝ)) (block_gram_row i)
  have sym (i j : Fin 8) : blockGram i j = blockGram j i := by simp [blockGram,mul_comm]
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_right (show 2*(w i*w j) ≤ w i^2+w j^2 by nlinarith [sq_nonneg (w i-w j)])
      (sq_nonneg (blockGram i j : ℝ))
  simp only [mul_assoc (2:ℝ),← mul_sum,add_mul,sum_add_distrib] at h
  rw [sum_comm (f := fun i j => w j^2 * (blockGram i j:ℝ)^2)] at h
  simp_rw [show ∀ i j, w i^2 * (blockGram j i:ℝ)^2 = w i^2*(blockGram i j:ℝ)^2 by
    intro i j; rw [sym], ← mul_sum,row,← sum_mul] at h
  linarith

/-- The normalized four-entry moving sum on the eight-cycle has eighth-power norm
at most 81/50 on the real unit sphere. -/
theorem four_digit_eighth_moment_bound (v : Fin 8 → ℝ) (hn : ∑ j, v j^2 = 1) :
    ∑ x, ((∑ j, (blockDigit x j:ℝ)*v j)^8) ≤ 81/50 := by
  let f (i : Fin 8) := scalarProduct (blockRow i) v
  let P := ∑ i, f i^4
  let S := ∑ i, f i^8
  have h₁ : scalarProduct v v = 1 := by simpa only [scalarProduct, ← sq] using hn
  have h₂ : scalarProduct (squareTensor v) (squareTensor v) = 1 := by rw [tensor_scalar,h₁,one_pow]
  have h₄ : scalarProduct (squareTensor (squareTensor v)) (squareTensor (squareTensor v)) = 1 := by
    rw [tensor_scalar,h₂,one_pow]
  have cs := frame_bound (fun i => squareTensor (blockRow i)) _ h₂ (fun i => f i^2)
  simp only [tensor_scalar,block_row_gram] at cs
  change (∑ i, f i^2*f i^2)^2 ≤ _ at cs
  have small := cs.trans (block_two_form (fun i => f i^2))
  simp_rw [show ∀ i, f i^2*f i^2 = f i^4 by intro i; ring, ← pow_mul] at small
  change P^2 ≤ 11/4*P at small
  have hp : P ≤ 11/4 := by nlinarith only [small,sq_nonneg (P-11/4)]
  let q : ℝ := 101/4520
  let w (i : Fin 8) := f i^4-q*P
  have cs' := frame_bound (fun i => squareTensor (squareTensor (blockRow i))) _ h₄ w
  simp only [tensor_scalar,block_row_gram,← pow_mul] at cs'
  change (∑ i, w i*f i^4)^2 ≤ _ at cs'
  have h := cs'.trans (block_four_form w)
  have s₀ : ∑ i, w i = P-8*q*P := by simp [w,P,sum_sub_distrib]; ring
  have s₁ : ∑ i, w i*f i^4 = S-q*P^2 := by
    simp only [w,sub_mul,sum_sub_distrib,show ∀ i, f i^4*f i^4 = f i^8 by intro i; ring, ← mul_sum]
    change S - q*P*P = _
    ring
  have s₂ : ∑ i, w i ^ 2 = S-2*q*P^2+8*q^2*P^2 := by
    simp only [w,sub_sq,← pow_mul,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,← sum_mul,← mul_sum]
    dsimp only [S,P]
    ring
  rw [s₀,s₁,s₂] at h
  have cap : (S-q*P^2)^2 ≤ 29/20*(S-q*P^2) := by
    refine h.trans_eq ?_
    dsimp [q]
    ring
  have top : S-q*P^2 ≤ 29/20 := by nlinarith only [cap,sq_nonneg (S-q*P^2-29/20)]
  have ppos : 0 ≤ P := sum_nonneg fun _ _ => Even.pow_nonneg (by decide : Even 4) _
  have hh := pow_le_pow_left₀ ppos hp 2
  change S ≤ _
  dsimp [q] at top
  linarith only [top,hh]

/-- Maximum over masks of a folded return moment. The maximizing mask may depend on the order. -/
noncomputable def worstMaskMoment (m k r : ℕ) (b : ℝ) : ℝ :=
  if h : ((range m).powersetCard k).Nonempty then ((range m).powersetCard k).sup' h
    (fun F => ∑ d ∈ (range (2^m)).erase 0,
      ‖shorCharFunc (generator r) (2^m) d‖ * (freqCosProd m F d)^b)
  else 0

private theorem mask_moment_le {m k : ℕ} (r : ℕ) (b : ℝ) {F : Finset ℕ}
    (hF : F ∈ (range m).powersetCard k) :
    (∑ d ∈ (range (2^m)).erase 0, ‖shorCharFunc (generator r) (2^m) d‖ *
      (freqCosProd m F d)^b) ≤ worstMaskMoment m k r b := by
  rw [worstMaskMoment,dite_eq_left ⟨F,hF⟩]
  exact le_sup' (fun V => ∑ d ∈ (range (2^m)).erase 0,
    ‖shorCharFunc (generator r) (2^m) d‖ * (freqCosProd m V d)^b) hF

/-- The same first return moment bounds every mask and every distinct-query adaptive
transcript at that order. Each transcript is charged only its own leaf probability. -/
theorem worst_mask_and_tree_le_return_moment (m k r : ℕ) :
    (∀ F ∈ (range m).powersetCard k, marginalChiSq m (shorOrderLaw m r) F ≤
      worstMaskMoment m k r 1) ∧
    (∀ T : AdaptiveTree m k, T.IsDistinct → T.leafChiSq (shorOrderLaw m r) ≤
      worstMaskMoment m k r 1) := by
  constructor
  · intro F hF
    refine (marginalChiSq_le_l1 (generator r) F (mem_powersetCard.mp hF).1).trans ?_
    simpa only [Real.rpow_one,mul_comm] using mask_moment_le r 1 hF
  intro T hT
  let P := shorOrderLaw m r
  let p (l : Fin k → Bool) := T.leafProb P l
  let Z := worstMaskMoment m k r 1
  have mass : ∑ l, p l = 1 := T.leafProb_sum_eq_one P (law_mass ..)
  have nonneg (l) : 0 ≤ p l := sum_nonneg fun _ _ => ite_nonneg (law_nonneg ..) le_rfl
  have hit (l) : (2:ℝ)^k * p l ≤ Z+1 := by
    let F := (T.leafPattern l).1
    let V := (T.leafPattern l).2
    have hF := pattern_mem T hT l
    have card : F.card = k := (mem_powersetCard.mp hF).2
    have h := pattern_discrepancy_le (generator r) F (mem_powersetCard.mp hF).1
      rfl (fun j => decide (j ∈ V))
    have e := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity : (0:ℝ) ≤ 2^F.card)
    rw [mul_sum] at e
    simp_rw [← mul_assoc,scaled_norm_cylinderFourierCoeff F (mem_powersetCard.mp hF).1] at e
    rw [mul_sub,inv_pow,mul_inv_cancel₀ (by positivity)] at e
    have mm := mask_moment_le r 1 hF
    simp only [Real.rpow_one,mul_comm (‖_‖ : ℝ)] at mm
    have h' := e.trans mm
    have leaf : p l = ∑ y ∈ range (2^m), shorProb (generator r) (2^m) y *
        cylinderIndicator m F (fun j => decide (j ∈ V)) y := T.leafProb_eq_cylinder_sum P hT l
    rw [← leaf,card] at h'
    change _ ≤ Z at h'
    linarith only [h']
  have h := sum_le_sum (s := univ) fun l _ => mul_le_mul_of_nonneg_right (hit l) (nonneg l)
  simp only [mul_assoc, ← sq, ← mul_sum,mass,mul_one] at h
  change (2:ℝ)^k * ∑ l, (p l-2⁻¹^k)^2 ≤ Z
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,mass,mul_one,
    sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,inv_pow]
  have pos : (2:ℝ)^k ≠ 0 := by positivity
  field_simp
  linarith only [h]

private theorem weighted_interpolation {ι : Type*} (I : Finset ι) (w A : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hA : ∀ i, 0 ≤ A i) {s t θ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hθ : 0 < θ) (hθ' : θ < 1) :
    (∑ i ∈ I, w i * A i^(s*θ+t*(1-θ))) ≤
      (∑ i ∈ I, w i*A i^s)^θ * (∑ i ∈ I, w i*A i^t)^(1-θ) := by
  let f (i : ι) := (w i*A i^s)^θ
  let g (i : ι) := (w i*A i^t)^(1-θ)
  have pos := sub_pos.mpr hθ'
  have conj : Real.HolderConjugate (1/θ) (1/(1-θ)) := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact (lt_div_iff₀ hθ).mpr (by linarith)
    · field_simp
      ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg I (f := f) (g := g) conj
    (fun i _ => Real.rpow_nonneg (mul_nonneg (hw i) (Real.rpow_nonneg (hA i) _)) _)
    (fun i _ => Real.rpow_nonneg (mul_nonneg (hw i) (Real.rpow_nonneg (hA i) _)) _)
  have fg (i : ι) : f i * g i = w i * A i^(s*θ+t*(1-θ)) := by
    dsimp [f,g]
    rw [Real.mul_rpow (hw i) (Real.rpow_nonneg (hA i) _),
      Real.mul_rpow (hw i) (Real.rpow_nonneg (hA i) _),mul_mul_mul_comm,
      ← Real.rpow_add_of_nonneg (hw i) hθ.le pos.le,show θ+(1-θ)=1 by ring,Real.rpow_one,
      ← Real.rpow_mul (hA i),← Real.rpow_mul (hA i),
      ← Real.rpow_add_of_nonneg (hA i) (mul_nonneg hs hθ.le) (mul_nonneg ht pos.le)]
  simp only [fg,f,g,← Real.rpow_mul (mul_nonneg (hw _) (Real.rpow_nonneg (hA _) _)),
    mul_one_div_cancel hθ.ne',mul_one_div_cancel pos.ne',Real.rpow_one,one_div_div,div_one] at h
  exact h

/-- Shared-mask interpolation on a finite order window. The smaller moment retains the
order-dependent maximum. The larger moment uses the frequency-wise maximum and a divisor column. -/
theorem worstMaskMoment_interpolation {m k : ℕ} (hk : k ≤ m) (R : Finset ℕ)
    {s t θ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hθ : 0 < θ) (hθ' : θ < 1) :
    (∑ r ∈ R, worstMaskMoment m k r (s*θ+t*(1-θ))) ≤
      (∑ r ∈ R, worstMaskMoment m k r s)^θ *
        (2*maxDivisorCount (2^m) * ∑ d ∈ (range (2^m)).erase 0, (maxFreqCosProd m k d)^t)^(1-θ) := by
  let masks := (range m).powersetCard k
  have hm : masks.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  let D := (range (2^m)).erase 0
  let c (r d : ℕ) := ‖shorCharFunc (generator r) (2^m) d‖
  let U (r : ℕ) (F : Finset ℕ) (v : ℝ) := ∑ d ∈ D, c r d*(freqCosProd m F d)^v
  let b := s*θ+t*(1-θ)
  have chooseMask (r : ℕ) : ∃ F ∈ masks, worstMaskMoment m k r b = U r F b := by
    rw [worstMaskMoment,dite_eq_left hm]
    exact exists_mem_eq_sup' hm _
  choose F hF he using chooseMask
  let w (i : ℕ × ℕ) := c i.1 i.2
  let A (i : ℕ × ℕ) := freqCosProd m (F i.1) i.2
  have hn (i : ℕ × ℕ) : 0 ≤ A i := prod_nonneg fun _ _ => abs_nonneg _
  have h := weighted_interpolation (R ×ˢ D) w A (fun _ => norm_nonneg _) hn hs ht hθ hθ'
  simp only [sum_product,w,A] at h
  have small := sum_le_sum (s := R) fun r _ => mask_moment_le r s (hF r)
  have col (d : ℕ) (hd : d ∈ D) : ∑ r ∈ R, c r d ≤ 2*maxDivisorCount (2^m) := by
    have lt := mem_range.mp (mem_erase.mp hd).2
    have nz : (d : ZMod (2^m)) ≠ 0 := by
      intro eq
      have := congrArg ZMod.val eq
      exact (mem_erase.mp hd).1 (by simpa [ZMod.val_natCast_of_lt lt] using this)
    have hc (r : ℕ) : c r d = shorFourierCoeff m r (d : ZMod (2^m)) := by
      have eq := char_eq m r (d : ZMod (2^m))
      rw [ZMod.val_natCast_of_lt lt] at eq
      simp only [c,← eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg ..)]
    simpa only [hc] using coeff_column (m := m) R nz
  have mx (r d : ℕ) : freqCosProd m (F r) d ≤ maxFreqCosProd m k d := by
    rw [maxFreqCosProd,dite_eq_left hm]
    exact le_sup' (fun V => freqCosProd m V d) (hF r)
  have big : (∑ r ∈ R, U r (F r) t) ≤ 2*maxDivisorCount (2^m) * ∑ d ∈ D, (maxFreqCosProd m k d)^t := by
    dsimp only [U]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun d hd => ?_
    have nn : 0 ≤ maxFreqCosProd m k d := (hn (0,d)).trans (mx 0 d)
    calc
      _ ≤ ∑ r ∈ R, c r d * (maxFreqCosProd m k d)^t := sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn (r,d)) (mx r d) ht) (norm_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (col d hd) (Real.rpow_nonneg nn t)
  change (∑ r ∈ R, worstMaskMoment m k r b) ≤ _
  simp_rw [he]
  have nonU (v : ℝ) : 0 ≤ ∑ r ∈ R, U r (F r) v := sum_nonneg fun r _ =>
    sum_nonneg fun d _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hn (r,d)) v)
  exact h.trans (mul_le_mul (Real.rpow_le_rpow (nonU s) small hθ.le)
    (Real.rpow_le_rpow (nonU t) big (sub_nonneg.mpr hθ'.le))
    (Real.rpow_nonneg (nonU t) _) (Real.rpow_nonneg ((nonU s).trans small) _))

/-- Unit-length spatial translate of the indicator of a free digit set. -/
noncomputable def translatedAtom {Q : ℕ} (X : Finset (ZMod Q)) (z y : ZMod Q) : ℝ :=
  if y-z ∈ X then (Real.sqrt X.card)⁻¹ else 0

private theorem atom_gram {Q : ℕ} [NeZero Q] (X : Finset (ZMod Q)) (s t : ZMod Q) :
    scalarProduct (translatedAtom X s) (translatedAtom X t) = overlap X (s-t) := by
  rw [scalarProduct,← Equiv.sum_comp (Equiv.addRight t) (fun y => translatedAtom X s y*translatedAtom X t y)]
  have term (y : ZMod Q) : translatedAtom X s (y+t)*translatedAtom X t (y+t) =
      if y ∈ X.filter (fun a => a-(s-t) ∈ X) then (X.card:ℝ)⁻¹ else 0 := by
    simp only [translatedAtom,add_sub_cancel_right,show y+t-s=y-(s-t) by abel,mem_filter]
    split_ifs <;> simp_all [← sq,Real.sq_sqrt]
  simp only [Equiv.coe_addRight,term,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,overlap,div_eq_mul_inv]

/-- The spatial eighth-moment operator bound controls the largest pushforward atom at the
fourth power of the actual recovery energy, including repeated shift labels. -/
theorem recovery_energy_four_le_atom {Q : ℕ} [NeZero Q] {ι : Type*} [Fintype ι]
    (shift : ι → ZMod Q) {Λ : ι → ℝ} {H : ι → ℂ} (hb : RecoveryBudget Λ H)
    (hΛ : ∑ i, Λ i = 1) (X : Finset (ZMod Q)) {B : ℝ} (hB : 0 ≤ B)
    (op : ∀ v : ZMod Q → ℂ, ∑ z, ‖∑ y, (translatedAtom X z y : ℂ)*v y‖^8 ≤
      B*(∑ y, ‖v y‖^2)^4) :
    ∃ z, (∑ d, spectralWeight X d * ‖labelledSymbol shift H d‖^2)^4 ≤ shiftMass shift Λ z * B := by
  let T (y : ZMod Q) := ∑ i, H i*(translatedAtom X (shift i) y : ℂ)
  let M := ∑ y, ‖T y‖^2
  let c (z : ZMod Q) := ∑ y, (translatedAtom X z y:ℂ)*starRingEnd ℂ (T y)
  have gram (i j : ι) :
      ∑ y, (H i*(translatedAtom X (shift i) y:ℂ))*starRingEnd ℂ (H j*(translatedAtom X (shift j) y:ℂ)) =
        H i * starRingEnd ℂ (H j) * overlap X (shift i-shift j) := by
    rw [← atom_gram,scalarProduct,Complex.ofReal_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [Complex.ofReal_mul,map_mul,Complex.conj_ofReal]; ring
  have energy : (∑ d, spectralWeight X d * ‖labelledSymbol shift H d‖^2) = M := by
    apply Complex.ofReal_injective
    rw [spectral_energy]
    simp only [M,T,Complex.ofReal_sum,normSq_sum]
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ => gram i j
  have test : ∑ i, H i*c (shift i) = (M:ℂ) := by
    simp only [c,mul_sum,M,Complex.ofReal_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [Complex.sq_norm,← Complex.mul_conj]
    simp only [T,sum_mul,mul_assoc]
  have up := weighted_test hb (fun i => c (shift i))
  rw [test,Complex.norm_real,Real.norm_eq_abs,sq_abs] at up
  let v (i : ι) := ‖c (shift i)‖^2
  have js (u : ι → ℝ) : (∑ i, Λ i*u i)^2 ≤ ∑ i, Λ i*u i^2 := by
    have h := sum_nonneg (s := univ) fun i _ => mul_nonneg (hb.nonneg i) (sq_nonneg (u i - ∑ j, Λ j*u j))
    simp_rw [show ∀ i a, Λ i*(u i-a)^2 = Λ i*u i^2-2*(Λ i*u i)*a+Λ i*a^2 by intros; ring,
      sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hΛ,one_mul] at h
    linarith only [h]
  have j₂ := (pow_le_pow_left₀ (sq_nonneg M) up 2).trans (js v)
  have j₄ := (pow_le_pow_left₀ (sq_nonneg (M^2)) j₂ 2).trans (js (fun i => v i^2))
  simp only [v,← pow_mul] at j₄
  change M^8 ≤ ∑ i, Λ i*‖c (shift i)‖^8 at j₄
  rw [← mass_sum shift Λ (fun z => ‖c z‖^8)] at j₄
  obtain ⟨z,_,hz⟩ := exists_max_image univ (shiftMass shift Λ) univ_nonempty
  have nonneg : 0 ≤ shiftMass shift Λ z := sum_nonneg fun i _ => ite_nonneg (hb.nonneg i) le_rfl
  have bound := j₄.trans (sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (hz a (mem_univ a)) (by positivity : 0 ≤ ‖c a‖^8))
  rw [← mul_sum] at bound
  have o := op (fun y => starRingEnd ℂ (T y))
  simp only [Complex.norm_conj] at o
  have h := bound.trans (mul_le_mul_of_nonneg_left o nonneg)
  refine ⟨z, ?_⟩
  rw [energy]
  by_cases zero : M=0
  · simpa [zero] using mul_nonneg nonneg hB
  · apply le_of_mul_le_mul_right (a := M^4) _ (by positivity)
    change M^8 ≤ shiftMass shift Λ z*(B*M^4) at h
    linarith only [h]

private def joinDigits {P H Q : ℕ} (x : ZMod P) (y : ZMod H) : ZMod Q :=
  ((x.val+P*y.val : ℕ) : ZMod Q)

private theorem join_val {P H Q : ℕ} [NeZero P] [NeZero H] (hq : Q=P*H) (x : ZMod P) (y : ZMod H) :
    (joinDigits x y : ZMod Q).val = x.val+P*y.val := by
  apply ZMod.val_natCast_of_lt
  rw [hq]
  calc
    _ < P+P*y.val := Nat.add_lt_add_right x.val_lt _
    _ = P*(y.val+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ y.val_lt

private def radixEquiv {P H Q : ℕ} [NeZero P] [NeZero H] [NeZero Q] (hq : Q=P*H) :
    ZMod P × ZMod H ≃ ZMod Q where
  toFun z := joinDigits z.1 z.2
  invFun z := (z.val, z.val/P)
  left_inv := by
    intro ⟨x,y⟩
    dsimp only
    rw [join_val hq,Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne P)),
      Nat.div_eq_of_lt x.val_lt,zero_add,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
      zero_mul,add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  right_inv := by
    intro z
    have hz : z.val/P < H := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne P))).mpr
      (by simpa only [hq,Nat.mul_comm H] using z.val_lt)
    change (((((z.val:ℕ):ZMod P).val + P * (((z.val/P:ℕ):ZMod H).val)) : ℕ) : ZMod Q) = z
    rw [ZMod.val_natCast,ZMod.val_natCast_of_lt hz,Nat.mod_add_div,ZMod.natCast_zmod_val]

private def lowCarry {P H : ℕ} (x i : ZMod P) : ZMod H := ((x.val+(i-x).val)/P : ℕ)

private theorem join_sub {P H Q : ℕ} [NeZero P] [NeZero H] (hq : Q=P*H)
    (x i : ZMod P) (y j : ZMod H) :
    (joinDigits i j : ZMod Q) - joinDigits x y =
      joinDigits (i-x) (j-(y+lowCarry x i)) := by
  let o := (i-x).val
  let b := (x.val+o)/P
  have low : i.val+P*b=x.val+o := by
    have he := Nat.mod_add_div (x.val+o) P
    have h : (x.val+o)%P = i.val := by simp [o,← ZMod.val_add]
    rwa [h] at he
  let a := (j-(y+lowCarry x i)).val
  have high : (((y.val+b+a : ℕ) : ZMod H)) = j.val := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    change y + lowCarry x i + (((j-(y+lowCarry x i)).val:ℕ):ZMod H) = j
    rw [ZMod.natCast_zmod_val,add_sub_cancel]
  have modEq := (ZMod.natCast_eq_natCast_iff _ _ _).mp high
  have scaled := (ZMod.natCast_eq_natCast_iff (P*(y.val+b+a)) (P*j.val) Q).mpr
    (hq ▸ modEq.mul_left' P)
  apply sub_eq_iff_eq_add.mpr
  unfold joinDigits
  change ((i.val+P*j.val:ℕ) : ZMod Q) = ((o+P*a:ℕ):ZMod Q) + ((x.val+P*y.val:ℕ):ZMod Q)
  have castL := congrArg (fun n : ℕ => (n:ZMod Q)) low
  push_cast at castL scaled ⊢
  linear_combination castL - scaled

private def freeWord : List Bool → ℕ → Bool
  | [], _ => true
  | b::l, y => (!(b && y.testBit l.length)) && freeWord l y

private theorem free_word_mod (l : List Bool) (y : ℕ) {m : ℕ} (hm : l.length ≤ m) :
    freeWord l (y%2^m) = freeWord l y := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [freeWord,freeWord,ih (by simp at hm; omega),Nat.testBit_mod_two_pow]
    simp [show l.length < m by simp at hm; omega]

private theorem free_mask {m : ℕ} (F : Finset ℕ) (y : ℕ) :
    freeWord (maskWord F m) y = true ↔ ∀ i ∈ range m, i ∈ F → y.testBit i = false := by
  induction m with
  | zero => simp [maskWord,freeWord]
  | succ m ih =>
    simp [maskWord,freeWord,mask_length,ih, range_add_one]
    tauto

private theorem free_digit_mem {m : ℕ} (F : Finset ℕ) (z : ZMod (2^m)) :
    z ∈ digitSet m (range m \ F) ↔ freeWord (maskWord F m) z.val = true := by
  rw [free_mask]
  constructor
  · intro h j hj hf
    obtain ⟨S, hs, rfl⟩ := mem_image.mp h
    have sub := mem_powerset.mp hs
    simp only [assignment,ZMod.val_natCast_of_lt (sum_two_pow_lt_of_subset_range (sub.trans sdiff_subset)),
      testBit_sum_two_pow]
    exact decide_eq_false fun hh => (mem_sdiff.mp (sub hh)).2 hf
  · intro h
    let S := (range m).filter fun j => z.val.testBit j = true
    refine mem_image.mpr ⟨S,mem_powerset.mpr (fun j hj => ?_),?_⟩
    · have hh := mem_filter.mp hj
      exact mem_sdiff.mpr ⟨hh.1,fun hf => Bool.noConfusion (hh.2.symm.trans (h j hh.1 hf))⟩
    · simp only [assignment,← eq_sum_two_pow_filter_testBit m z.val z.val_lt,ZMod.natCast_zmod_val,S]

private theorem block_bits (l : List Bool) (b : Bool) (x : ZMod (2^(blocks l).length))
    (y : ZMod (if b then 8 else 4)) :
    let m := (blocks (b::l)).length
    freeWord (blocks (b::l)) (joinDigits x y : ZMod (2^m)).val =
       (decide (y.val < (if b then 4 else 2)) && freeWord (blocks l) x.val) := by
  let n := (blocks l).length
  have key (a : ℕ) (h : 0 < a) (j : ZMod a) {Q : ℕ} (hq : Q=2^n*a) :
      (joinDigits x j : ZMod Q).val = x.val+2^n*j.val := by
    let : NeZero a := ⟨h.ne'⟩
    exact join_val hq x j
  have low (j : ℕ) : freeWord (blocks l) (x.val+2^n*j) = freeWord (blocks l) x.val := by
    rw [← free_word_mod (blocks l) (x.val+2^n*j) (m := n) le_rfl, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt x.val_lt]
  have bit (j h : ℕ) : (x.val+2^n*j).testBit (n+h) = j.testBit h := by
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,pow_add,← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt x.val_lt,zero_add]
  cases b
  · change freeWord (true::false::blocks l) (joinDigits x y : ZMod (2^(n+2))).val = _
    rw [key 4 (by decide) y (by rw [pow_add]; rfl)]
    simp only [freeWord,List.length_cons,low,Bool.false_and,Bool.not_false,Bool.true_and]
    rw [bit (h := 1)]
    have table : ∀ i : Fin 4, (!i.val.testBit 1) = decide (i.val < 2) := by decide
    exact congrArg (· && freeWord (blocks l) x.val) (table y)
  · change freeWord (true::false::false::blocks l) (joinDigits x y : ZMod (2^(n+3))).val = _
    rw [key 8 (by decide) y (by rw [pow_add]; rfl)]
    simp only [freeWord,List.length_cons,low,Bool.false_and,Bool.not_false,Bool.true_and]
    rw [bit (h := 2)]
    have table : ∀ i : Fin 8, (!i.val.testBit 2) = decide (i.val < 4) := by decide
    exact congrArg (· && freeWord (blocks l) x.val) (table y)

private def rawBlock (b : Bool) (y j : ZMod (if b then 8 else 4)) : ℝ :=
  if (j-y).val < (if b then 4 else 2) then 1 else 0

private noncomputable def blockCost (b : Bool) : ℝ := if b then 256*(81/50) else 16*(1009/1000)

private theorem raw_unit (b : Bool) (w : ZMod (if b then 8 else 4) → ℝ)
    (hw : ∑ j, w j^2 = 1) : ∑ y, (∑ j, rawBlock b y j*w j)^8 ≤ blockCost b := by
  revert w
  cases b
  · change ∀ w : Fin 4 → ℝ, (∑ j, w j^2) = 1 → (∑ y : Fin 4, (∑ j : Fin 4, rawBlock false y j * w j)^8) ≤ 16*(1009/1000)
    intro w hw
    have hn : w 0^2+w 1^2+w 2^2+w 3^2=1 := by simpa [Fin.sum_univ_succ,add_assoc] using hw
    have h := two_digit_eighth_moment_bound _ _ _ _ hn
    have coeff : ∀ x j : Fin 4, rawBlock false x j = (if j=x ∨ j=x+1 then 1 else 0) := by
      intro x j
      change (if (j-x).val < 2 then (1:ℝ) else 0) = _
      have test : ∀ x j : Fin 4, (j-x).val < 2 ↔ j=x ∨ j=x+1 := by decide
      simp only [test]
    simp only [Fin.sum_univ_succ,coeff]
    norm_num
    rw [add_comm (w 3) (w 0)] at h
    linarith only [h]
  · intro w hw
    have h := four_digit_eighth_moment_bound w hw
    have coeff (x j : Fin 8) : rawBlock true x j = 2*(blockDigit x j:ℝ) := by
      unfold rawBlock blockDigit
      change (if (j-x).val < 4 then (1:ℝ) else 0) = _
      split_ifs <;> norm_num
    change ∑ y : Fin 8, (∑ j : Fin 8, rawBlock true y j*w j)^8 ≤ 256*(81/50)
    simp only [coeff,mul_assoc,← mul_sum,mul_pow]
    norm_num
    linarith only [h]

private theorem raw_bound (b : Bool) (w : ZMod (if b then 8 else 4) → ℝ) :
    ∑ y, (∑ j, rawBlock b y j*w j)^8 ≤ blockCost b*(∑ j, w j^2)^4 := by
  let a := Real.sqrt (∑ j, w j^2)
  have ha : a^2=∑ j, w j^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hz : a=0
  · have hw (i) : w i=0 := by
      have hs := single_le_sum (f := fun j => w j^2) (fun j _ => sq_nonneg _) (mem_univ i)
      rw [← ha,hz] at hs
      nlinarith only [hs]
    simp [hw]
  · have h := raw_unit b (fun j => w j / a) (by simp only [div_pow,← sum_div,← ha]; exact div_self (pow_ne_zero _ hz))
    simp only [← mul_div_assoc,← sum_div,div_pow,← sum_div] at h
    rw [← ha,show (a^2)^4 = a^8 by ring]
    exact (div_le_iff₀ (by positivity [sq_pos_of_ne_zero hz] : 0 < a^8)).mp h

private def wordEntry (l : List Bool) (z y : ZMod (2^(blocks l).length)) : ℝ :=
  if freeWord (blocks l) (y-z).val then 1 else 0

private theorem word_entry_join (b : Bool) (l : List Bool) (x i : ZMod (2^(blocks l).length))
    (y j : ZMod (if b then 8 else 4)) :
    wordEntry (b::l) (joinDigits x y) (joinDigits i j) =
      wordEntry l x i * rawBlock b (y+lowCarry x i) j := by
  let : NeZero (if b then 8 else 4 : ℕ) := ⟨by cases b <;> decide⟩
  have hq : 2^(blocks (b::l)).length = 2^(blocks l).length * (if b then 8 else 4) := by
    cases b <;> simp [blocks,pow_succ] <;> ring
  simp only [wordEntry,join_sub hq,block_bits,rawBlock,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hf : freeWord (blocks l) (i-x).val = true <;> simp [hf]

private theorem radix_sum {P H Q : ℕ} [NeZero P] [NeZero H] [NeZero Q] (hq : Q=P*H)
    {M : Type*} [AddCommMonoid M] (f : ZMod Q → M) :
    ∑ z, f z = ∑ x : ZMod P, ∑ y : ZMod H, f (joinDigits x y) := by
  rw [← Equiv.sum_comp (radixEquiv hq) f,Fintype.sum_prod_type]
  rfl

private theorem word_operator (l : List Bool) (v : ZMod (2^(blocks l).length) → ℂ) :
    ∑ x, ‖∑ i, (wordEntry l x i : ℂ)*v i‖^8 ≤
      ((l.map blockCost).prod)*(∑ i, ‖v i‖^2)^4 := by
  induction l with
  | nil =>
    change (∑ x : ZMod 1, ‖∑ i : ZMod 1, (wordEntry [] x i : ℂ)*v i‖^8) ≤ 1*(∑ i : ZMod 1, ‖v i‖^2)^4
    have hv : ∀ i : ZMod 1, v i = v 0 := fun i => congrArg v (Subsingleton.elim i 0)
    simp [wordEntry,blocks,freeWord,hv,← pow_mul]
  | cons b l ih =>
    let P := 2^(blocks l).length
    let H := if b then 8 else 4
    let Q := 2^(blocks (b::l)).length
    let : NeZero H := ⟨by cases b <;> decide⟩
    have hq : Q=P*H := by cases b <;> simp [Q,P,H,blocks,pow_succ] <;> ring
    have low (u : ZMod P → ℝ) (_ : ∀ i, 0 ≤ u i) :
        ∑ x, (∑ i, wordEntry l x i*u i)^8 ≤ (l.map blockCost).prod*(∑ i, u i^2)^4 := by
      have h := ih (fun i => (u i:ℂ))
      simpa only [← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
        Even.pow_abs (by decide : Even 8),sq_abs] using h
    let carry (x i : ZMod P) := Equiv.addRight (lowCarry x i : ZMod H)
    have h := mixedRadix_l2_to_l8_tensor_bound (wordEntry l) (rawBlock b)
      (fun x i => by unfold wordEntry; split <;> norm_num)
      (fun y j => by unfold rawBlock; exact ite_nonneg zero_le_one le_rfl) carry
      (by cases b <;> norm_num [blockCost] : 0 ≤ blockCost b) low (fun w _ => raw_bound b w)
      (fun i j => v (joinDigits i j))
    have row (x : ZMod P) (y : ZMod H) :
        ∑ z, (wordEntry (b::l) (joinDigits x y) z:ℂ)*v z =
         ∑ i, (wordEntry l x i:ℂ) * ∑ j, (rawBlock b (carry x i y) j:ℂ)*v (joinDigits i j) := by
      rw [radix_sum hq]
      simp only [word_entry_join,Complex.ofReal_mul,mul_sum,mul_assoc,carry,Equiv.coe_addRight]
      rfl
    rw [radix_sum hq (fun x => ‖∑ i, (wordEntry (b::l) x i:ℂ)*v i‖^8),
      radix_sum hq (fun i => ‖v i‖^2)]
    simp only [row,List.map_cons,List.prod_cons]
    rwa [mul_comm (l.map blockCost).prod] at h

private theorem cost_prod (l : List Bool) :
    (l.map blockCost).prod = (16*(1009/1000):ℝ)^l.count false*(256*(81/50):ℝ)^l.count true := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [blockCost,ih,pow_succ] <;> ring

private theorem normalized_operator {m : ℕ} (l : List Bool) (F : Finset ℕ)
    (hl : maskWord F m = blocks l) (v : ZMod (2^m) → ℂ) :
    let X := digitSet m (range m \ F)
    ∑ z, ‖∑ y, (translatedAtom X z y : ℂ)*v y‖^8 ≤
      (l.map blockCost).prod/(X.card:ℝ)^4*(∑ y, ‖v y‖^2)^4 := by
  have len := congrArg List.length hl
  rw [mask_length] at len
  subst m
  dsimp only
  let X := digitSet (blocks l).length (range (blocks l).length \ F)
  have coeff (z y) : translatedAtom X z y = (Real.sqrt X.card)⁻¹ * wordEntry l z y := by
    rw [translatedAtom,wordEntry]
    have hh := free_digit_mem F (y-z)
    rw [hl] at hh
    change (if y-z ∈ digitSet _ (range (blocks l).length \ F) then _ else _) = _
    simp only [hh]
    split <;> simp
  change (∑ z, ‖∑ y, (translatedAtom X z y:ℂ)*v y‖^8) ≤ _
  simp only [coeff,Complex.ofReal_mul,mul_assoc,← mul_sum,norm_mul,mul_pow]
  rw [Complex.norm_real,Real.norm_eq_abs,Even.pow_abs (by decide : Even 8),inv_pow,
    show (Real.sqrt X.card)^8=((Real.sqrt X.card)^2)^4 by ring,Real.sq_sqrt (by positivity)]
  simpa only [div_eq_inv_mul,mul_assoc] using mul_le_mul_of_nonneg_left (word_operator l v)
    (by positivity : 0 ≤ ((X.card:ℝ)^4)⁻¹)

/-- Eighth moments of the unit translates on the repeated 487-of-1000 mechanical mask
grow by at most 0.0241 bits per physical bit. -/
theorem mechanical_487_translate_eighth_bound (t : ℕ) (v : ZMod (2^(1000*t)) → ℂ) :
    let F := mechanicalMask 487 1000 t
    let X := digitSet (1000*t) (range (1000*t) \ F)
    ∑ z, ‖∑ y, (translatedAtom X z y : ℂ)*v y‖^8 ≤
      (2:ℝ)^((241/10000:ℝ)*(1000*t))*(∑ y, ‖v y‖^2)^4 := by
  let F := mechanicalMask 487 1000 t
  have hF : F ⊆ range (1000*t) := filter_subset _ _
  have card : F.card = 487*t := mechanicalMask_card (by decide) (by decide) _
  obtain ⟨l,hl⟩ := word_runs (a := 487) (b := 1000) (by decide) (by decide) (by decide) (by decide) t
  obtain ⟨hc,hs,hn⟩ := block_counts l
  rw [← hl,mask_count,filter_mem_eq_inter,inter_eq_right.mpr hF,card] at hc
  rw [← hl,mask_length] at hn
  have lo : l.count false = 461*t := by omega
  have hi : l.count true = 26*t := by omega
  have h := normalized_operator l F hl (v := v)
  have cr : (range (1000*t) \ F).card = 513*t := by rw [card_sdiff_of_subset hF,card_range,card]; omega
  dsimp only
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [cost_prod,lo,hi,digitSet_card sdiff_subset,cr,Nat.cast_pow,Nat.cast_ofNat]
  have divs : ((2:ℝ)^(513*t))^4 = 16^(461*t)*256^(26*t) := by
    rw [show (16:ℝ)=2^4 by norm_num,show (256:ℝ)=2^8 by norm_num,← pow_mul,← pow_mul,← pow_mul,← pow_add]
    congr 1; omega
  rw [divs,mul_pow,mul_pow]
  have cancel (a b c d : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) : a*b*(c*d)/(a*c)=b*d := by field_simp
  rw [cancel _ _ _ _ (by positivity) (by positivity)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_rpow (by norm_num)]
  have h₂ := log_power_check (by norm_num : 0 < (1009/1000:ℝ)) 77 1 (by norm_num)
  have h₄ := log_power_check (by norm_num : 0 < (81/50:ℝ)) 125 87 (by norm_num)
  push_cast at *
  have lt₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  nlinarith only [mul_nonneg (Nat.cast_nonneg t : 0 ≤ (t:ℝ)) (sub_nonneg.mpr h₂),
    mul_nonneg (Nat.cast_nonneg t : 0 ≤ (t:ℝ)) (sub_nonneg.mpr h₄),
    mul_nonneg (Nat.cast_nonneg t : 0 ≤ (t:ℝ)) lt₂.le]

/-- The largest shift atom obeys the strengthened exponent bound on the 487-of-1000 mask.
The logarithms are normalized by the grid width in bits. -/
theorem mechanical_487_recovery_atom {t : ℕ} (ht : 0 < t) {κ : Type*} [Fintype κ]
    (shift : κ → ZMod (2^(1000*t))) {Λ : κ → ℝ} {H : κ → ℂ} (budget : RecoveryBudget Λ H)
    (mass : ∑ i, Λ i=1) :
    let F := mechanicalMask 487 1000 t
    let X := digitSet (1000*t) (range (1000*t) \ F)
    let e := ∑ d, spectralWeight X d * ‖labelledSymbol shift H d‖^2
    let S := (1000*(t:ℝ))*Real.log 2
    0 < e → ∃ z, 0 < shiftMass shift Λ z ∧
      -Real.log (shiftMass shift Λ z)/S ≤ 4*(-Real.log e/S)+241/10000 := by
  let X := digitSet (1000*t) (range (1000*t) \ mechanicalMask 487 1000 t)
  let e := ∑ d, spectralWeight X d * ‖labelledSymbol shift H d‖^2
  let B := (2:ℝ)^((241/10000)*(1000*(t:ℝ)))
  let S := (1000*(t:ℝ))*Real.log 2
  change 0 < e → ∃ z, 0 < shiftMass shift Λ z ∧ -Real.log (shiftMass shift Λ z)/S ≤ 4*(-Real.log e/S)+241/10000
  intro ep
  have bp : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨z,hz⟩ := recovery_energy_four_le_atom shift budget mass X bp.le (mechanical_487_translate_eighth_bound t)
  change e^4 ≤ shiftMass shift Λ z * B at hz
  have zp := (mul_pos_iff_of_pos_right bp).mp ((pow_pos ep 4).trans_le hz)
  refine ⟨z,zp,?_⟩
  have pos : 0 < S := by dsimp [S]; positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have h := Real.log_le_log (pow_pos ep 4) hz
  rw [Real.log_pow,Real.log_mul zp.ne' bp.ne',Real.log_rpow (by norm_num : (0:ℝ)<2)] at h
  rw [div_le_iff₀ pos]
  field_simp [pos.ne']
  dsimp [S]; push_cast at h; linarith only [h]

private theorem six_one (x : ℝ) : transfer true 6 (fun _ => 1) x =
    (1 + 3*Real.cos (Real.pi*x)^2)/4 := by
  rw [transfer_free, show Real.pi*x = 2*(Real.pi*x/2) by ring, Real.cos_two_mul]
  rw [show 2*(Real.pi*x/2)/2 = Real.pi*x/2 by ring]
  simp only [Even.pow_abs (by decide : Even 6),mul_one]
  rw [show Real.sin (Real.pi*x/2)^6 = (Real.sin (Real.pi*x/2)^2)^3 by ring,Real.sin_sq]
  ring

private theorem queried_moments (t : ℕ) (ht : 0 < t) :
    let m := 1000*t
    let k := 487*t
    let F := mechanicalMask 487 1000 t
    let B := freqCosProd m (range m \ F)
    (∑ d ∈ range (2^m), B d^6) ≤ 2*(5/8:ℝ)^k*2^(m-k) ∧
    (∑ d ∈ range (2^m), B d) ≤ 2*(21/16:ℝ)^k*2^(m-k) := by
  let F := mechanicalMask 487 1000 t
  have hF : F ⊆ range (1000*t) := filter_subset _ _
  have card : F.card = 487*t := mechanicalMask_card (by decide) (by decide) _
  obtain ⟨l,hl⟩ := word_runs (a := 487) (b := 1000) (by decide) (by decide) (by decide) (by decide) t
  obtain ⟨hc,hs,hn⟩ := block_counts l
  rw [← hl,mask_count,filter_mem_eq_inter,inter_eq_right.mpr hF,card] at hc
  rw [← hl,mask_length] at hn
  have row (x : ℝ) : transfer false 6 (transfer true 6 (fun _ => 1)) x ≤ 5/4 := by
    simp only [transfer_blank,six_one,show Real.pi*((x+1)/2)=Real.pi*(x/2)+Real.pi/2 by ring,
      Real.cos_add_pi_div_two,neg_sq,Real.sin_sq]
    linarith
  have six := queried_bound (by decide : 0 < 6) (by norm_num : (0:ℝ) ≤ 5/4) row l
  have one := queried_bound (by decide : 0 < 1) (by norm_num : (0:ℝ) ≤ 21/8) blank_one l
  rw [← hl,mask_moment true F _ _ hF,← hc] at six one
  simp only [ite_true,pow_one] at six one
  let r := 487*t-1
  have hk : 487*t=r+1 := by dsimp [r]; omega
  have hn' : 1000*t-487*t=l.count true+1+r := by dsimp [r]; omega
  dsimp only
  constructor
  · refine six.trans ?_
    rw [hn',pow_add (2:ℝ) (l.count true+1),hk,pow_succ (5/8:ℝ)]
    change _ * (5/4:ℝ)^r ≤ _
    rw [show (5/4:ℝ)^r = (5/8)^r*2^r by rw [← mul_pow]; norm_num]
    nlinarith only [show 0 ≤ (2:ℝ)^(l.count true+1)*(5/8)^r*2^r by positivity]
  · refine one.trans ?_
    rw [hn',pow_add (2:ℝ) (l.count true+1),hk,pow_succ (21/16:ℝ)]
    change _ * (21/8:ℝ)^r ≤ _
    rw [show (21/8:ℝ)^r = (21/16)^r*2^r by rw [← mul_pow]; norm_num]
    nlinarith only [show 0 ≤ (2:ℝ)^(l.count true+1)*(21/16)^r*2^r by positivity]

private theorem amplitude_energy {ι : Type*} [Fintype ι] (A h : ι → ℝ) {N : ℝ} (hN : 0 < N)
    (hA : ∀ i, 0 ≤ A i) (hh : ∀ i, 0 ≤ h i) (hs : ∀ i, 0 < A i → 0 < h i)
    (h₂ : ∑ i, A i^2 = N) {u : ℝ} (hu : 1 ≤ u) :
    let p := fun i => A i^2/N
    let e := ∑ i, p i * h i^2
    let D := fun i => A i/h i
    0 < ∑ i, D i^(2/u) ∧ u * Real.log N -2*(u-1)*(∑ i, p i*Real.log (A i)) - Real.log e
      ≤ u*Real.log (∑ i, D i^(2/u)) := by
  let p (i) := A i^2/N
  have hp (i) : 0 ≤ p i := by dsimp [p]; positivity
  have hn : ∑ i, p i = 1 := by simp [p,← sum_div,h₂,hN.ne']
  have pos (i) (hi : 0 < p i) : 0 < A i := (hA i).lt_of_ne fun hz => by simp [p,← hz] at hi
  have lp (i) (hi : 0 < p i) : Real.log (p i) = 2*Real.log (A i)-Real.log N := by
    dsimp [p]
    rw [Real.log_div (pow_ne_zero _ (pos i hi).ne') hN.ne',Real.log_pow]; norm_num
  have en := (gibbs_test p (fun i => p i*h i^2) (fun i => 2*Real.log (h i)) hp hn
    (fun i => mul_nonneg (hp i) (sq_nonneg _)) (fun i hi => by
      have j := hs i (pos i hi)
      refine ⟨mul_pos hi (sq_pos_of_pos j),?_⟩
      rw [Real.log_mul hi.ne' (pow_ne_zero _ j.ne'),Real.log_pow]; push_cast; ring)).2
  have au := gibbs_test p (fun i => (A i/h i)^(2/u))
    (fun i => (2/u-2)*Real.log (A i)-(2/u)*Real.log (h i)+Real.log N) hp hn
    (fun i => Real.rpow_nonneg (div_nonneg (hA i) (hh i)) _) (fun i hi => by
      have a := pos i hi
      have j := hs i a
      refine ⟨Real.rpow_pos_of_pos (div_pos a j) _,?_⟩
      rw [lp i hi,Real.log_rpow (div_pos a j),Real.log_div a.ne' j.ne']; ring)
  dsimp only
  refine ⟨au.1,?_⟩
  have av := au.2
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_left_comm (p _),← mul_sum,
    ← sum_mul,hn,one_mul] at en av
  have up : 0 < u := by linarith
  have hh' := mul_le_mul_of_nonneg_left av up.le
  field_simp [up.ne'] at hh'
  change _ - Real.log (∑ i, p i*h i^2) ≤ _
  nlinarith only [hh',en]

private theorem measure_six {Q : ℕ} [NeZero Q] (B g : ZMod Q → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) {M v : ℝ} (hv : 0 ≤ v)
    (hM : 0 < M) (he : ∑ i, B i^2 * g i = M) :
    let E := fun i => B i * g i
    ∃ b c : ℝ, 0 < gridNorm v E ∧
      v * Real.log M + (1-2*v)*b + (1-v)*c ≤ Real.log (gridNorm v E) ∧
      Real.log M - c ≤ Real.log (∑ i, B i^2) ∧
      Real.log M + 4*b ≤ Real.log (∑ i, B i^6) ∧
      Real.log M - b - c ≤ Real.log (∑ i, B i) := by
  -- Tilting the queried spectrum by the Fourier magnitude gives one test law for every exponent.
  let p (i) := B i^2 * g i / M
  have hp (i) : 0 ≤ p i := div_nonneg (mul_nonneg (sq_nonneg _) (hg i).1) hM.le
  have hn : ∑ i, p i = 1 := by simp only [p, ← sum_div, he, div_self hM.ne']
  have pos (i) (hi : 0 < p i) : 0 < B i ∧ 0 < g i := by
    have h := (div_pos_iff_of_pos_right hM).mp hi
    exact ⟨(hB i).lt_of_ne (by rintro h₀; simp [← h₀] at h),
      (hg i).1.lt_of_ne (by rintro h₀; simp [← h₀] at h)⟩
  have lp (i) (hi : 0 < p i) : Real.log (p i) =
      2 * Real.log (B i) + Real.log (g i) - Real.log M := by
    obtain ⟨hb,hg'⟩ := pos i hi
    simp [p, Real.log_div (mul_pos (sq_pos_of_pos hb) hg').ne' hM.ne',
      Real.log_mul (pow_ne_zero _ hb.ne') hg'.ne', Real.log_pow]
  let b := ∑ i, p i * Real.log (B i)
  let c := ∑ i, p i * Real.log (g i)
  have avg (r s t : ℝ) :
      ∑ i, p i * (r + s * Real.log (B i) + t * Real.log (g i)) = r + s*b + t*c := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hn, one_mul, mul_left_comm (p _), ← mul_sum, b, c]
  obtain ⟨h₀,h₁⟩ := norm_test p (fun i => B i * g i)
    (fun i => v*Real.log M + (1-2*v)*Real.log (B i) + (1-v)*Real.log (g i)) hv hp hn
    (fun i => mul_nonneg (hB i) (hg i).1) (fun i hi => by
      obtain ⟨hb,hg'⟩ := pos i hi
      exact ⟨mul_pos hb hg', by rw [lp i hi, Real.log_mul hb.ne' hg'.ne']; ring⟩)
  refine ⟨b,c,h₀, avg _ _ _ ▸ h₁, ?_, ?_, ?_⟩
  · have h := (gibbs_test p (fun i => B i^2)
        (fun i => Real.log M + 0 * Real.log (B i) + (-1)*Real.log (g i)) hp hn
        (fun _ => sq_nonneg _) (fun i hi => ⟨sq_pos_of_pos (pos i hi).1, by
          rw [lp i hi, Real.log_pow]; push_cast; ring⟩)).2
    rw [avg] at h
    linarith
  · obtain ⟨h₄,h⟩ := gibbs_test p (fun i => B i^6 * g i)
      (fun i => Real.log M + 4*Real.log (B i) + 0 * Real.log (g i)) hp hn
      (fun i => mul_nonneg (by positivity) (hg i).1) (fun i hi => by
        obtain ⟨hb,hg'⟩ := pos i hi
        exact ⟨mul_pos (pow_pos hb _) hg', by rw [lp i hi, Real.log_mul
          (pow_ne_zero _ hb.ne') hg'.ne', Real.log_pow]; push_cast; ring⟩)
    rw [avg, zero_mul, add_zero] at h
    exact h.trans (Real.log_le_log h₄ (sum_le_sum fun i _ =>
      mul_le_of_le_one_right (by positivity) (hg i).2))
  · have h := (gibbs_test p B
        (fun i => Real.log M + (-1)*Real.log (B i) + (-1)*Real.log (g i)) hp hn hB
        (fun i hi => ⟨(pos i hi).1, by rw [lp i hi]; ring⟩)).2
    rw [avg] at h
    linarith

private theorem numerical_ceiling {u v L a e M b c Y : ℝ}
    (hu : u ∈ Set.Icc 1 2) (hv : v ∈ Set.Icc (2-u) 1) (hL : L ∈ Set.Icc 0 (13/1000))
    (amp : u*(487/1000)+(u-1)*(487/2000)+L ≤ a)
    (atom : 513/1000-(4*L+241/10000) ≤ M)
    (env : v*M+(1-2*v)*b+(1-v)*c ≤ e) (h₀ : 0 ≤ e)
    (sq : M-c ≤ 513/1000) (six : M+4*b ≤ 513/1000-330/1000+1/100000)
    (one : M-b-c ≤ 513/1000+193/1000+1/100000) (hY : a+e ≤ Y) :
    1+1/10000 ≤ Y := by
  rcases hu with ⟨ul,uh⟩
  rcases hv with ⟨vl,vh⟩
  rcases hL with ⟨ll,lh⟩
  by_cases big : 171/100 ≤ u
  · linarith only [big,amp,ll,h₀,hY]
  have vp : 0 ≤ v := by linarith
  have lower := mul_le_mul_of_nonneg_left atom vp
  have cb : -(4*L+241/10000) ≤ c := by linarith
  by_cases mid : 1/2 ≤ v
  · have bb : b ≤ -(253/4000) := by linarith only [six,atom,lh]
    have t := mul_le_mul_of_nonpos_left bb (by linarith : 1-2*v ≤ 0)
    have w := mul_le_mul_of_nonneg_left cb (by linarith : 0 ≤ 1-v)
    nlinarith only [amp,env,hY,lower,t,w,ul,vl,lh]
  · have bc : -(4*L+241/10000) - (193/1000+1/100000) ≤ b+c := by linarith
    have t := mul_le_mul_of_nonneg_left bc (by linarith : 0 ≤ 1-2*v)
    have w := mul_le_mul_of_nonneg_left cb vp
    nlinarith only [amp,env,hY,lower,t,w,big,vl,lh]

/-- On the repeated 487-of-1000 mechanical mask every finite complex labelled recovery
with unit mass and budget either exceeds the diagonal ceiling or incurs a Young product
of at least the grid size to the power 1.0001. Here `u = 2/p` and `v = 1/q`.
The interval for `v` includes both `2-u` and `(3-u)/2`. -/
theorem preconditioned_young_ceiling_487_reciprocal_grid :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      let m := 1000*t
      let F := mechanicalMask 487 1000 t
      let A := fun d : ZMod (2^m) => freqCosProd m F d.val
      let B := fun d : ZMod (2^m) => freqCosProd m (range m \ F) d.val
      ∀ {κ : Type*} [Fintype κ] (shift : κ → ZMod (2^m)) (Λ : κ → ℝ) (H : κ → ℂ),
        RecoveryBudget Λ H → ∑ i, Λ i = 1 →
        (∀ d, 0 < A d → 0 < ‖labelledSymbol shift H d‖) → ∀ u ∈ Set.Icc (1:ℝ) 2, ∀ v ∈ Set.Icc (2-u) 1,
        let D := fun d => A d / ‖labelledSymbol shift H d‖
        let E := fun d => B d * ‖labelledSymbol shift (fun i => Λ i) d‖
        (2:ℝ)^((m:ℝ)/2) < ∑ d, D d^2 ∨
          (2:ℝ)^((1+1/10000:ℝ)*m) ≤ (∑ d, D d^(2/u))^u * gridNorm v E := by
  refine ⟨100, ?_⟩
  intro t ht
  let m := 1000*t
  let k := 487*t
  let F := mechanicalMask 487 1000 t
  let A (d : ZMod (2^m)) := freqCosProd m F d.val
  let B (d : ZMod (2^m)) := freqCosProd m (range m \ F) d.val
  dsimp only
  intro κ _ shift Λ H budget mass hs u hexp v hv
  let h (d) := ‖labelledSymbol shift H d‖
  let g (d) := ‖labelledSymbol shift (fun i => Λ i) d‖
  let D (d) := A d / h d
  let E (d) := B d * g d
  change (2:ℝ)^((m:ℝ)/2) < ∑ d, D d^2 ∨
    (2:ℝ)^((1+1/10000:ℝ)*m) ≤ (∑ d, D d^(2/u))^u * gridNorm v E
  apply or_iff_not_imp_left.mpr
  intro diag
  have hkm : k ≤ m := by dsimp [k,m]; omega
  let C := digitSet m (range m \ F)
  let V := digitSet m F
  let N : ℝ := 2^k
  let N' : ℝ := 2^(m-k)
  let S := (m:ℝ)*Real.log 2
  have log₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have Sp : 0 < S := mul_pos (Nat.cast_pos.mpr (by dsimp [m]; omega)) log₂
  have loss : Real.log 2 ≤ 1/100000*S := by
    have hh := mul_le_mul_of_nonneg_right (show (100000:ℝ) ≤ m by exact_mod_cast (show 100000 ≤ m by dsimp [m]; omega)) log₂.le
    dsimp [S]; linarith
  have npos : 0 < N := by dsimp [N]; positivity
  have npos' : 0 < N' := by dsimp [N']; positivity
  have logN : Real.log N = 487/1000*S := by simp [N,S,m,k,Real.log_pow]; ring
  have logN' : Real.log N' = 513/1000*S := by simp [N',Real.log_pow,Nat.cast_sub hkm,S,m,k]; ring
  have dec : (2:ℝ)^m = N*N' := by rw [← pow_add, Nat.add_sub_of_le hkm]
  have hF : F ⊆ range m := filter_subset _ _
  have cardF : F.card = k := mechanicalMask_card (by decide) (by decide) t
  have comp : (range m \ F).card = m-k := by rw [card_sdiff_of_subset hF, card_range, cardF]
  have cardC : (C.card:ℝ) = N' := by simp [C, digitSet_card sdiff_subset, comp, N']
  have cardV : (V.card:ℝ) = N := by simp [V, digitSet_card hF, cardF, N]
  have cne : C.Nonempty := card_pos.mp (by exact_mod_cast (cardC.trans_gt npos'))
  have vne : V.Nonempty := card_pos.mp (by exact_mod_cast (cardV.trans_gt npos))
  have massC : ((2^m:ℕ):ℝ)/C.card = N := by push_cast; rw [cardC, dec, mul_div_cancel_right₀ _ npos'.ne']
  have massV : ((2^m:ℕ):ℝ)/V.card = N' := by push_cast; rw [cardV, dec, mul_div_cancel_left₀ _ npos.ne']
  have ampC (d) : setAmplitude C d = A d := by
    rw [setAmplitude_eq_freqCosProd (show range m \ F ⊆ range m from sdiff_subset), Finset.sdiff_sdiff_eq_self hF]
  have ampV (d) : setAmplitude V d = B d := setAmplitude_eq_freqCosProd hF d
  have B₀ : B 0 = 1 := by simp [B, freqCosProd]
  have hA (d) : 0 ≤ A d := prod_nonneg fun _ _ => abs_nonneg _
  have hB (d) : 0 ≤ B d := prod_nonneg fun _ _ => abs_nonneg _
  have hg (d) : g d ∈ Set.Icc 0 1 := ⟨norm_nonneg _, (char_bounds shift budget mass d).2⟩
  have S₂A : ∑ d, A d^2 = N := by
    rw [sum_grid _ (fun d => freqCosProd m F d^2), freqCosProd_sq_sum _ _ hF, cardF]
  have S₂B : ∑ d, B d^2 = N' := by
    rw [sum_grid _ (fun d => freqCosProd m (range m \ F) d^2), freqCosProd_sq_sum _ _ sdiff_subset, comp]
  let p (d) := A d^2/N
  let en := ∑ d, p d*h d^2
  have wp (d) : spectralWeight C d = p d := by rw [weight_eq_square cne,massC,ampC]
  have emax : en ≤ 1 := calc
    _ ≤ ∑ d, spectralWeight C d := sum_le_sum fun d _ => by
      rw [wp]
      exact mul_le_of_le_one_right (div_nonneg (sq_nonneg _) npos.le)
        (by have hb := (char_bounds shift budget mass d).1
            change h d ≤ 1 at hb
            nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+h d by dsimp [h]; positivity)])
    _ = 1 := weight_sum cne
  let U := (2:ℝ)^((m:ℝ)/2)
  have uPos : 0 < U := Real.rpow_pos_of_pos (by norm_num) _
  have dd : ∑ d, (setAmplitude C d / h d)^2 ≤ U := by simpa only [ampC] using le_of_not_gt diag
  have ed := diag_mean cne h (fun d ha => hs d (by change 0 < A d; rwa [← ampC d])) uPos dd
  simp only [wp,massC] at ed
  change N/U ≤ en at ed
  have ep := (div_pos npos uPos).trans_le ed
  let L := -Real.log en/S
  have Lb : L ∈ Set.Icc 0 (13/1000) := by
    constructor
    · exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ep.le emax)) Sp.le
    · have eh := Real.log_le_log (div_pos npos uPos) ed
      rw [Real.log_div npos.ne' uPos.ne',logN,Real.log_rpow (by norm_num : (0:ℝ)<2)] at eh
      apply (div_le_iff₀ Sp).mpr
      dsimp [S] at eh ⊢; linarith
  let β := (2:ℝ)^((241/10000:ℝ)*m)
  have bp : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨z,hz⟩ := recovery_energy_four_le_atom shift budget mass C bp.le
    (fun v => by simpa only [β,m,Nat.cast_mul,Nat.cast_ofNat] using mechanical_487_translate_eighth_bound t v)
  simp only [wp] at hz
  change en^4 ≤ shiftMass shift Λ z*β at hz
  have vis := atom_visible_to_queried_spectrum shift budget.nonneg vne z
  simp_rw [weight_eq_square vne,massV,ampV,div_mul_eq_mul_div,← sum_div] at vis
  let M := ∑ i, B i^2*g i
  have lo : en^4/β ≤ M/N' := ((div_le_iff₀ bp).mpr hz).trans vis
  have lp := div_pos (pow_pos ep 4) bp
  have mPos := (div_pos_iff_of_pos_right npos').mp (lp.trans_le lo)
  have ml := Real.log_le_log lp lo
  rw [Real.log_div (pow_ne_zero _ ep.ne') bp.ne',Real.log_pow,Real.log_rpow (by norm_num : (0:ℝ)<2),
    Real.log_div mPos.ne' npos'.ne',logN'] at ml
  have atom : 513/1000-(4*L+241/10000) ≤ Real.log M/S := by
    dsimp only [L]
    apply (le_div_iff₀ Sp).mpr
    field_simp [Sp.ne']
    dsimp [S] at ml
    dsimp [S]; linarith only [ml]
  have ent := paired_free_branch_entropy_lower (a := 487) (b := 1000) (by decide) (by decide) (by decide) (by decide) t
  change (F.card:ℝ)/2 ≤ -2*∑ d ∈ range (2^m), (freqCosProd m F d^2/(2:ℝ)^F.card)*
    (Real.log (freqCosProd m F d)/Real.log 2) at ent
  rw [cardF] at ent
  simp_rw [← mul_div_assoc,← sum_div] at ent
  rw [← sum_grid (2^m)] at ent
  have entropy : (487/2000)*S ≤ -2*∑ d, p d*Real.log (A d) := by
    change (k:ℝ)/2 ≤ -2*((∑ d, p d*Real.log (A d))/Real.log 2) at ent
    rw [← mul_div_assoc,le_div_iff₀ log₂] at ent
    dsimp [k,m,S] at ent ⊢
    push_cast at ent ⊢; linarith only [ent]
  obtain ⟨aPos,amp⟩ := amplitude_energy A h npos hA (fun _ => norm_nonneg _) hs S₂A hexp.1
  change u*Real.log N-2*(u-1)*(∑ i, p i*Real.log (A i))-Real.log en ≤ u*Real.log (∑ i, D i^(2/u)) at amp
  rw [logN] at amp
  have aLow : u*(487/1000)+(u-1)*(487/2000)+L ≤ (u*Real.log (∑ i, D i^(2/u)))/S := by
    apply (le_div_iff₀ Sp).mpr
    dsimp [L]; field_simp [Sp.ne']
    nlinarith only [amp,mul_le_mul_of_nonneg_left entropy (sub_nonneg.mpr hexp.1)]
  have qq := queried_moments t (by omega)
  obtain ⟨q₆,q₁⟩ := qq
  rw [← sum_grid (2^m)] at q₆ q₁
  change (∑ d, B d^6) ≤ 2*(5/8:ℝ)^k*N' at q₆
  change (∑ d, B d) ≤ 2*(21/16:ℝ)^k*N' at q₁
  have s₆ := Real.log_le_log (sum_pos' (fun _ _ => by positivity) ⟨0,mem_univ _,by simp [B₀]⟩) q₆
  have s₁ := Real.log_le_log (sum_pos' (fun i _ => hB i) ⟨0,mem_univ _,by simp [B₀]⟩) q₁
  rw [Real.log_mul (by positivity) npos'.ne',Real.log_mul (by norm_num) (by positivity),Real.log_pow,logN'] at s₆ s₁
  have pw₆ := log_power_check (by norm_num : 0 < (5/8:ℝ)) 59 (-40) (by norm_num)
  have pw₁ := log_power_check (by norm_num : 0 < (21/16:ℝ)) 28 11 (by norm_num)
  push_cast at pw₆ pw₁
  have vp : 0 ≤ v := (sub_nonneg.mpr hexp.2).trans hv.1
  obtain ⟨b,c,ePos,env,sq,six,one⟩ := measure_six B g hB hg vp mPos (rfl : _ = M)
  rw [S₂B,logN'] at sq
  have s6 : Real.log M+4*b ≤ (513/1000-330/1000+1/100000)*S := by
    dsimp [k,S,m] at s₆ loss ⊢; push_cast at s₆ loss ⊢
    nlinarith only [six,s₆,loss,mul_le_mul_of_nonneg_left pw₆ (Nat.cast_nonneg t),
      mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t) log₂.le]
  have s1 : Real.log M-b-c ≤ (513/1000+193/1000+1/100000)*S := by
    dsimp [k,S,m] at s₁ loss ⊢; push_cast at s₁ loss ⊢
    nlinarith only [one,s₁,loss,mul_le_mul_of_nonneg_left pw₁ (Nat.cast_nonneg t),
      mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t) log₂.le]
  have ez : E 0=1 := by simp [E,B₀,g,real_symbol_zero shift Λ mass]
  have e0 := Real.log_nonneg (norm_at_zero ez vp)
  have bound := numerical_ceiling hexp hv Lb aLow atom (b := b/S) (c := c/S)
    (e := Real.log (gridNorm v E)/S)
    (by simp only [← mul_div_assoc,← add_div]; exact div_le_div_of_nonneg_right env Sp.le)
    (div_nonneg e0 Sp.le)
    (by rw [← sub_div,div_le_iff₀ Sp]; exact sq)
    (by rw [← mul_div_assoc,← add_div,div_le_iff₀ Sp]; exact s6)
    (by rw [← sub_div,← sub_div,div_le_iff₀ Sp]; exact s1) le_rfl
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos (Real.rpow_pos_of_pos aPos _) ePos)).mp
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2),Real.log_mul (Real.rpow_pos_of_pos aPos _).ne' ePos.ne',Real.log_rpow aPos]
  rw [← add_div,le_div_iff₀ Sp] at bound
  dsimp [S] at bound; linarith only [bound]

/-! ## Rational margins for shared-mask interpolation -/

private theorem split_power (a n : ℕ) : a^n = (a^200)^(n/200)*a^(n%200) := by
  rw [← pow_mul,← pow_add,Nat.div_add_mod]

private theorem first_rate :
    3669*Real.log (507/500)+331*Real.log (13/4)+33000*Real.log (116306995/100000000) -
        2979*Real.log (133/1000)-16500*Real.log 2 < 0 := by
  have natCert : (507:ℕ)^3669*(13:ℕ)^331*(116306995:ℕ)^33000*(1000:ℕ)^2979 <
      (500:ℕ)^3669*(4:ℕ)^331*(100000000:ℕ)^33000*(133:ℕ)^2979*(2:ℕ)^16500 := by
    rw [split_power 507 3669,
      split_power 13 331,
      split_power 116306995 33000,
      split_power 1000 2979,
      split_power 500 3669,
      split_power 4 331,
      split_power 100000000 33000,
      split_power 133 2979,
      split_power 2 16500]
    decide +kernel
  have cert : (507:ℝ)^3669*(13:ℝ)^331*(116306995:ℝ)^33000*(1000:ℝ)^2979 <
      (500:ℝ)^3669*(4:ℝ)^331*(100000000:ℝ)^33000*(133:ℝ)^2979*(2:ℝ)^16500 := by exact_mod_cast natCert
  have h := Real.log_lt_log (by positivity) cert
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Nat.cast_ofNat] at h
  simp (disch := norm_num) only [Real.log_div]
  linarith only [h]

private theorem second_rate :
    533*Real.log 2+10000*Real.log (115113067/100000000)-3731*Real.log (159/250)-5000*Real.log 2 < 0 := by
  have natCert : (2:ℕ)^533*(115113067:ℕ)^10000*(250:ℕ)^3731 <
      (100000000:ℕ)^10000*(159:ℕ)^3731*(2:ℕ)^5000 := by
    rw [split_power 2 533,
      split_power 115113067 10000,
      split_power 250 3731,
      split_power 100000000 10000,
      split_power 159 3731,
      split_power 2 5000]
    decide +kernel
  have cert : (2:ℝ)^533*(115113067:ℝ)^10000*(250:ℝ)^3731 <
      (100000000:ℝ)^10000*(159:ℝ)^3731*(2:ℝ)^5000 := by exact_mod_cast natCert
  have h := Real.log_lt_log (by positivity) cert
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Nat.cast_ofNat] at h
  simp (disch := norm_num) only [Real.log_div]
  linarith only [h]

/-- After clearing the interpolation denominators, both proposed densities give a strictly
negative logarithmic rate for the stated rational transfer constants. -/
theorem shared_mask_interpolation_rates :
    3669*Real.log (507/500)+331*Real.log (13/4)+33000*Real.log (116306995/100000000) -
        2979*Real.log (133/1000)-16500*Real.log 2 < 0 ∧
    533*Real.log 2+10000*Real.log (115113067/100000000)-3731*Real.log (159/250)-5000*Real.log 2 < 0 :=
  ⟨first_rate,second_rate⟩

/-! ## Clipped transfer certificates

Each field packs 513 unsigned 32-bit entries with node zero in the low bits. Fields zero
and one enclose the scaled cosine. Each subsequent pair contains an upper power bound
and the values of a positive linear interpolant. The endpoint and cross inequalities
control the three Bernstein coefficients on each of the 512 intervals.
-/

private def packedNodes : ℕ → ℕ
  | 0 => 84973514194427228107914725197253873912178978953124143653802061325474433226138685324313891939419489923809446780305897170685695151624695042472501914275495830660453673230523797725917078572672867887445333459613469306467489597387741995414032360826042580366641422942973186395727570677519079561422143063506152397544920192550191555266213705464027314836491816926455967195520931410359721286848454364184779932321740943598883717170696982673567823918781337995902645062858760255237406610905753327986443715061090900365562253035544354903409799200828232376779397153737598355478146349612428960925863632807700046065401106664203640399966737282813983912746309832475850554862862800195944469010104616489292694372744851231612954059981895067712054945311406734188910159959735879648836324923335609032033400177207470297238211487796901686879337644145785448554924620537915273367988892999801784666065219545707702065921849925065895424037414629519225766896404790068921705238449262208184947303275677401503563110162248142788570529552458500062450057643904822928037707241418054514768715434960466806342283280129053741114315326917681757950358981286809602601120891285772983976501619991664639591324306627922906794985831180544148622697938345329196290235206864389683421262426803564441988940472525874607074332588703098404628985424630080743458470252853873421163759218071650386075881064453696169820885534831351986948775947711234799958026375536396351115851242946126591117306497050001203218296945309270663773480283117385060367606515880818790324723379786783744762475962839736025183313844165992373525539379153702644047397667417772562226392096678594160625044176165686104125661170255110799899987305109302032237483242174277134933265539885903958395933863874854871440278659631297743070555146749537807335331895105292323498101570604076984544015768669378248668512909314804832055101190161414462061110158766460759490738397568082932192275930506701742622782051632590332419310452283883425425241346125968412163153682399457186963461989778765495289818570008573725751021124883448599454498564599022150198473574711129859150027340367373693997657440771248298270484082429316582455976510148543495580077107113720098889958378716222053867420700513674117451168681256573655469035582530498145503192986352604877135952888165312584518306802201311760777616352503859255689629922452761054010204450776023425358562430528173119971281756438286091237991971003777196797744301563238825685450717390231487035825625045737377846195069798258875353171179606306736046322615043313622647142965964153444992527158888338543862235588465804019366645997857800190100247776266128681745470267315485455194098014408654608689617579051762600897587775303928912890332671297261847767137107357449128491524188422609927558445344751969039174976029334510405957389642549136563867405580044592248571180469547021087561757935630842785706019858507376168079972729691830471413741723569701829572707047230834586096795978390231447064043610480437778798721210604559214967184851791480418904452004962079140141917048630880700264264028750968709963250724084069930753264866724851889259499967712671101238140603472127301577273349985661540442124562140129529404022530836592793173264880072126249766644348709141042293598805314958076716761844238139529350527179202226623981527981616982456176150879357181362997398252758569639193094602695539204510334309582456656251513350296544335771152267177554129606587907670710358696006262048534989165446749361287496748734982781451568481193307202808293852556976096649137753499246994659876019373073629105823233658255900005073857684695057574546950194653345817450276067586964682699260318378162859757706367205815001340479026078024427280529452731281229146745045586424836416578117050070533323871018668511238212237996916944382527347963324909493459653737973813571620082638815004037699542846203556268035345737652813869801873847552814624300237608527529948321266969781376481362638124920938461669845081446685928750533734877754191586570842262870076754202128741431267090488959912428163977991452868869717038960549238128282654713130482923910800148020981621741309034361476380932849497161850136700277097785589817727784083087567795736528037236873554776753735567683427325910858187440766269637421358802850121087703988947229328283515743293182370241248599277057330214671386151403251201559026507222178387666680260417144819888086055854913304347017707986833478408692860617084411416329376353938061887261313906555197443429107797114131968292581228736359290982554905471610517409461244472245524867731209025306661226911784636219206473287916680581712216509418860518239677261030598473528677009416646476005432109328619240812615432006112022451970298406849671529988915756628090253613146204148493528956489519702925072395606938745900692203407163123927029225796110612826460181229248830271944602626580807802846110212308493110702505304955322872942712379692633368951832756458593616237493909116063604134346964072062936511039200273593688208073863540993076730860592382196174754421671321856
  | 1 => 84996228682319339753140547460286764241808853205888253960058768757535266583771208799976868633258202543398913952908554834977080868005326541022015185556277464055297318744055056541223375874671374154420776188822243999792912469288063595885156857017437061029143132402289792979069161097905890705315769586338638291025035527660890850915341696258664461376216512290069825517096692682124612557157740117022375290607802292748723813850921543369997508054175236546208486044490424884360228660389305232412241561775903006719193500105695532973505968658570996857911679743320957564323280859082541156272844843296494302930132952278836549456824145834755171601630963790014990426528315728445813702990957741540417130142009683874708791715131001669597405928978466114750541456526792764274403728772605360172012218151833765409642823422351631713599875578824581949510154073457529114947834008686174555966082897465867319168825432034438789794116315302177714207357781112976372217623682067082000164830325067412041045061468754771714054670360164923894819676302746175881112901778927816859116425571945635077856155984208078410330052247314398829376940349989041968294162495477985267840051489234265019006208466455480770884175382197810148854742205842014674712785529444489151289200229005866751699258202481774599966992669180412686943796031480457302574557696945930940264824066373626651051577290632733736282931507904114142959436284873973833750949390296634632999195253069062878002690585286179626750293765929636953537976537372435986047462023194739123245151797969106125998811612916827481716071364619091624882019475529633422293465611494768980232804872998890352073384794586953524055261901373274235341575221230508261683639784226558875816094949480278657271269469627619058350286648330343264455566903962881247698142378883622715535568842851178459023273917407778786667022053311514540804360466275399648810687772894312942334001518484486342582473414664838045657552781811476669795596448324945429643742385541545896737436773348661163954093413293293792149437366520751098496781685224520721253596263530941680269524342691739558916097239463110901824577686533673725152314733268492265739363444854247617038761968063387681385948154663710206993581279561580274377759286393529413395313376523531118469782066137522526632848171405346732202505685695215830000271342628659147098466183725712691080137132421035679032986061818875424680999656166436320859508957133067817627010954111297073614524864816200948390738743379390969075237422473169696077563012254829166282246242840354551905703606830502710782054552718023103245367663866495750162974026534251231898537598089340303768662245794204575479716205135792603057113179155836107640678087134261925623185718528117157163069734748754851728480665825879623372747417465166431359432516679049867142653483468128821424739242904818217954963916574779220055297397552071599015050252754176697108820963059442630504283074507140285471046799889002410161524548591272210782213549471069593665794478348129966478788536093781296326891221119477581158208385667633686681449708421173591591988307143076474820509833587242176667895439597901571823194379419586045410225134391351718126921295586502133768690221216547326772593014317041698312061445699298326572049547157801094345980983557409843448746711879126598314535772869352158876725742626911078604753727711530277340434531137565820126468796377820868526874409926203815348581705905618757104274788119846197446391296049064470980707429446077042162629924684666025259107699150884208428447322585983206818422573643106912920036447400918921441734414506846960833810261222668282829451240234585163678168396319701919649515334767825124871959501624963585104151476202435881672398607297845851379977510914513881115011789523495958274065184206205301331128974771105000793955927461560446176082591236851529037844023973655965319669164175623774382356468306630893076289236264160310513035544947144593609948414043332938959143333202551080531780186286250259030914876242098635658479098123796958808338784302694348755174405318094809308184862749925739320982571524373899405108725334376636136831651645413142921305724175496242010691362001888448854449868165547506466234939926022276491773593798648491135598339100549916024866416394595909621335102823719239864665011937741034966011778112653541725162797621782906417334396104567753130024135105117338026723689481004210665071878788321952661699789480935416259931664969534628942398132019414289007267576827506252266844159505269381973668741836458387383220863567376296913298205552797766573210172514062993262370536524530704461172257922707386295988792052243417185811325929975615663704447060901754704460382231594763758981773748521589551873004614798570597330821406051121203461244697940034723168299189697667582466802616979913110191794806106236995787462332254143955230198930825611865601171064007694471405109715946922849642333601615922947692871758356222372875684241950726704016683230970482618460443144850972715652061845651272227936139139412079599933329274309390712253680312576
  | 2 => 13171970675866482387218828433559270862494531782661301451125054970961197449172647907569161326922748741215545535462510341879417374700195919626760678702100256463435510828727012229849107491761466068612467319641951469932107642701404131216235890825096703360710955632796389816164022814226216632262723732906033073311060178446390659180635229329850859547231135195954234002741408319233644644976245720465318129999420713558081924290670792683695520795373931661306545168743388406703897292163216233821106518728205256999326113402915669794813126522613102227335656230829840925612655238852970521167650909803952796293694642286209408555580938150214063906387712185901186892108247155609191858893564752515095510680009643833998083602009202653803146849929831180922848880322286514632729038696943701303427877664823970655346062015307559544375718087741332045011729564999111354185167025953297537735343580908050239135598001250281563833280601830464089055006834348769926690095008560278863785363484808451204303178010506153823537480017748787046230971219914333127435565375378632552722949464169572630312593560746818313065399630494764556780188270839553454986186672631173559086409767645887651842835654924081744038134507499869812782442590266585916488805963490484127651203914540831696927726683439216020141289229922880795977008620208092430008405773045807502264989847587530149090413047229241498865297283957903161151656000844377320792388912057735917012083487855573887902169095315030100425491830348196013589099276991888167363192119751071395376206348983858286771020579877973600552205481580271366585735846248199946290820033038827278240446956669908812354657457486877534033152897333775389763042962083274221369875501481693058707777359577093667482811676262674237968033583092291909393296486991490577677966424318930112153958977908650315254972185920837088574756738872645386771547164822422262741876869811304290814410818414866318351498316918923463548711278591989005598706325171356139677609263425556134154932813823933149449025299917362993698753222598689760907986477276120643077453888799555550744946835440244427677418695624268180832894491242831788365022064772234059538166595907192625810963302443565034006674441297045501651086891556672988976947826065324801492243975977552660214831641496729345932335332815592093567522227289351945493270410944686841846913616201784315419722507013131245413694908137519984330974801948327523583285924659998640539598675873866874012415601172423123804796710699643903861806155571296823415201627358581369922901741746404336304695847264441061623530132349417849468045592445284057632790406980616664595835742233126616932791684372924660703248474131226416747066225473806988198879741059587278253695924854139829847136766390953969452265479291700703303722755668401288024098431192077314234520947799701339589261153800961114639219475970472467695367104509186129286969659279916005132031930892740829020048946149025001219616588506002092111596881938936695906121059263958631501101628586554338514333531829388483005169501449430465668825760730238860260071973747034278571768965785569920260277448465387304457632781622122304727096566735612266660349691038842867794699046374913828613137490179630946251224086074305795097237165395421548387412312989674807260160033802296705702967848575670648462033202491538510819043666004305513011767231840401970625950261296982665699515861440690049791892496384024348168211825187193693917181094775729514233379644629554237121065950057585267025686345445555091112406742294162434475981892133047175996055231941705716379977237976500544472608654991950117452402932442734001377930210192763932204064142096276713845890264049798384417234058940460896437802368803495903417123476915701495621765627293575519808337743452245879522231193551795871211848626785430503536014341418542698886246560066098665081426017619408425833542634708388945061779934460571781453422657278810544661396431652621177211514347987147762161682476816554023608387439995962079253856245798966063808593074994227070418446684206851090827762252134240189697010051928831616496860232580927096752251172120989370976248095241700355812757473508923723547927195853135083735892096153330196205532295819888984742963793824023495410630971739827908906867520390614149017928858662966938865799698484082949393891375622963811719125463660564771863588463560009586267341574115786184008998934988027195925674397883938298469690597616428834933494554859318941176979542631645136348117238045109572905838177977836485021755233533247344084253040692140745722989053599321739318058920039659905036475754952576498593074375008412267738829480630392581618713699224955403851575410148187136999377062645049306509755792060006403166643995759885413386506379476183593708098082553729804737606364664250609053147906031619392430105521902036146352397469056618502215415861533947091445608672931185251023543669702081843723277741944749881717534559513884082005356072625975116806699085740966618267674250989029820930091530041163556539421632748092170192769371844657823164156034305072149355160017
  | 3 => 118973149563423507789291560920921246281263008873830487745767644139987942597738542583628349482984329905441566877313784355868929617036895126650771590921229124829528244179261701532944020267257355748552321345189696854692534756787502236308089848824552213818897287048891229816341804893257339767961440235577768356097749630683566374106354726521137423531256281418542979675683894223201205235791269819812112529692595699983216018181522178044771054758983504583312317494366202619858989904521468194178669471699440266774824322123079100224122738910047243585052934894881382182645032249630584133112732473908906087978894368774814747920543896806744944423320641542507240449693511863431982478183204728817852597539028787400863963834778773749061956975232946169200741009315719746587950476375331547747832704666418254494055378270535902671111745406846553794792161629326867354621935681222959242300695538919292514876908980053097826204882825833715965201937858310211285730394122534208199882269326071224830080284398645087762271103343514843670065132908263639768686111460337888396784419643012395082315199381826896598442653073949464244681553137874999291056069748337435985331774453093360705269550849601964475775478159421758107327555859023384851771354182974691323145003908722749557965486743606830945543003261864535124878948232781682090542538516477312186431581168996591532225605749478066204445682113160064797428505452253517294510900499099859293497683861443622076405154655472359463997158333738428571629069970866666386919779724299925910421815276222636578716148726863695807583504312798184784185812826231164473290170896273216030036004490587690069840926097350830378339150119827801340422646227452568541170903296198433070144448677283839065727560907381420037131862380017734615665283698898465292740652923259862305450113493975515208853799298567729081058080883958529889838097020629720051621604629203318362955640231359584463077115706088664809799431671825576449896738062049697090403520424900160234229578071916023212319673422334626527731764495580580845856240006482698944292147794680841732846712584391542092942745459396690362969322048797028975760376523177821904312123610233227817495628744730214053874736046435418884762759780924770905268788493982043976747351388775854448898453140952349936642385859855610413202728250579641113622511034131726236350545583465746061985616024469796483785990054025536981327927998475689211231393872013649965120043539957557108510474048104094049634284644153342120007106702811489432211532250135661333108377885447352042648098861128149435237483817092850819942227400570473468148846013330007394057505079955881080124264526091467107179284592577843781024417052290612986937435006357794642398895838786304108776111063732432008573829151295062771500181525819621261793276389887977946598881837497695333365777884334948844067926751346405023944016658035181531142708724678031519426265404566949683354653715393739308098199569170691674251739682733119590610335899836875233715639281390298883459509117442322628005879547509272490286581965425295492343303061389263450277886869989720503540599349121412859644135107618202152449596639729959391926732316169113259745866908307500091059044253716838770751853169306776550417606326034370979991955983619992337757039468777006146879397479472763363097239283878229474592195930677555421018246280701448801808814572938767686197069462540333290448657483275935070085177078764918784936118662352178500944986418174645049382793653608136644101694309579413005069850585124791873556184826023671277875985109070781033587814841579596555208320082293675754306754661298085527846956024178724670411700111053452740541604919330726441636661439855330671132533482928661964161381217569831587071016240316752282792353502448708613255815616713806205935812429030400722725814892047749790559850021480323137984127457597440843482927235520160986243422624206713558633557650557492591642115539839851280309175089945066836024167196855654793343929497363474211175539314602231757895853510805890007101822864701337382363790011617396540452689290250198995401421640895118289773875959901369349151940466150878890142964411327038846861899795509035052469067856095300553070590850027317387710815646962230309824602458237858116091114076801478732091963715510729056790646515942584979196342236061513555799705320776794265111038035994841683228440095106271949718940585883822594828801271754932392020700888363387782059716737030734587381969248830203691780277002948953060607673644101792097264670458040253789293570535139031690245598274602239948913805231382776481498336225019292786294644841640515180800572761025065675907537252775172574962822669723680302533499375623602303426197013991940738585737269904481547616375029011986182362808130679696598039956643767150012080126399655048951978165498106264436236592115073168567741913834712907444337318432556501254132277031790628658423864537773312759390456854827257944174055456604111167124119126728544258105358868243672939153241538723904796776599218085807446161805446265920098455286091780518165437866240
  | 4 => 33506486633825748626940164159918835799464441087718676506023114677456072300292161241278950657986835580879235313213050773343686353601989480569691925559426042821275943643629782175507064957079213979456893909252998845988134909321977343216308034641386915790371991570836239034168839582212795128693775223668933554164762854386230371467456127247515511171135793969928595646618110552561257132873719787773747936790384642864639566392409828362244647748204396558833507341374306328843501006742262702651761043250900278003417881330568794852769960694497726252038753072093411210763739793196138037284501309002256480773951632220383362709099846095818726842452980731980447669950165373749270245147604039948866571213700928420193416888781634161882768265804191069877764992302430433183513187808593757608059369119941923414253210992449375420394270042329838661552083686905902608904705487815183131881623001751918949021045687820058134843358754201400057024100383981047548746829589588969700511650835947490030985132343672648024155984856004289006692109443195297975757895299304046135057330107369204964148336325188152103173632765388139623540545021877858871254803742931253879182092801102105406361780641066799960271284837840779269377267896610791056499857953426297841021772290672811023841141273637059619028668297987949417905958174047463548304787509674031166334689954583660141430293848049543870719654329821268590555796918643219330538798257844447269366761346764023645813774124756187246918583806747774823788139189050896116403526817155016534773784365231824979808162420721902046817862464830914333221840668303127603079359146479555800637446146208088651449957885509223275418082980144177193760782988198898364238494613231118546983121985175699636859150785228720221375786097730369975701574275909721088441962215471080937176467016788069484954874978284801932520346370409839630808832143256375255749970810756161518545798832348573835341427956521403980556332071223704812009616882924180683728788839846074291783198439924602367241676530469093368058936063732382871211488405521252630061753522933298025218945440153295012218542243648317918034741545759071959842080250337709242635695254289419459569419834494999035129174939699709090516268181130993575324070094979143029625941878326884931335799934883105110663144149081362352684806629220126503535326546066248112948692158448587627302587869448635940343785513667721239135449172926903147686463567296710684585007325842730604954449877408874655165767597515271212582399352410152883117043197798592184325968741724151190376841240006634458846838501474604958076687076210228966242035016647068685586806283290828803732043576550831860875708460079226416749299749750813181046604829342148437481498749733105028339018455401413964995174419279967948705970617958153611146176867172615391256169839242982735341669926261793565534017499853855428547248386040394611658963115435005133736675547084261041713387959754459326361331471954890788628200635560060262589185424318248377755485341406205223117914077605872869822976181443968410607737399860452449395717674793847267884566073370595568231410032660860812234663004234615171524247495382450221447682481286077232369800535480679817758127338508197028757611965908930956482528058227769047492783857370370674611371668108651764044998109092425479087399963186902938879589554770574863851063777794115961711283891541258626614519939049688251826780021513878344083885125264950547334425087089024851631024724195696557276911477371842433833460600599502995947789907359798209638857647175022878723401473399763524393207976848221384763457953498285848058362243476379545923491940514092929195052677029070314166942695063934051782693557347630078757838786633382967970330124805931015270711304292094945137445411265043676815757625694606170454760152523561410607447380280143567120452253880073641879935417738993654998155873991941342897472563506687983894528906762013115192371865818787951429122179894072267985004211631842647033219193821027686725069065752297032972633374560026687563772036451330127253656259249203318917798618413433309011423542910097871520189789206502375518829055043352383165843847804969186046149157966029880890508569650326320815209811774554620786277242916054693140835136453645689054802548478217541238014743316857938682341830214916671354703770880706648202047088420114049316788007159702905518971529171902432594103328077724628335615929190520122503388388583089509081445231010035487250515831363632030160521842259332264991267583922781501251425692228136957173538743016437541157778149852968460259426636477425131362158349585522016963276290801013867249788815454382815222034541927865096227385907186075190519826017278202936616665198938712027686564708162271354066648211864461260708786195283599972835020240862866507043458807684964030390609459153024698761436340672459936861989336704971727083644610696381834052545280126724379254431709849282493730643713599506981961385477920238472495554198382735871107907432564912792320166095398786517789323868215860409503001300792918243472116779823161995395719959
  | 5 => 118973149563423296433751644430418096939109053809739886919727850946620204118417140144515967138997573926975907864586722424748636891443331025720012762002078041945528854585769705481802587902678930540001155569019353882798721589886689264090762531038681881749340794713090550660355842817113686417593586219226106410606498311947618046890711389558918791353723895067965429227760245479917954689699772359196303315112328637729624204663528556901797475164128586154981492698901182939240909310687354659288284698474330812192726651175518010785968675170106349937943280328389674552014811163291914258916467711534119279373164460696278543566731195789276535988064490514137046204244705639152371953921368209624032569506536629382453098214680782293714068758310277944776090844101255946859168111056828720563164881393607403176060124500309814326308923309304527375061261213902191105572667177158898030287267167290166877415605532928907880864623146161217369959540726293890744544532336147118878887054029209877474014227202773742096172101651550061230764226627997245308924972222103873024561394090004428366233518739931628458677842276474486706714071718514880431982204506017581453970542079144367707017956659728598256136473540547568373000034607970262427057576733811384016316041415047066151918863889600681873257367510444105704968393427129632984795186749698511033925055444700243237344607048571016656187804792308653385020182916151739697213095616617170541868988473158968647483188386389503643888206533957187303305123491570311671465066177166230180109740379293665219473933238517894844480677877718770867702096962125163758407505800736513582186616937240849331552017305426463811047126405187779769513197252744714812390062639716686714624478767094524756532758795990674328900339716131436694142514670461241693554187413293363289517683102615008328905929215814344267397791192134889737356074166448581076807351522784353600419161324058457747498842634855055947109044369668604522174713525889252955625232782579054755492498741834837124295389332239588917677961239456967193757353198232464004019160301768690457259272792318113659164171179985126689691159038751141365905321783489736480466849173060671123621226790937721226621312999277348771082702293654933242077613963541796653964055217945703588187518746766772802849364087051896544764462063581253248644525498186990995544108859771371683804190198893722382706831024564184013704066484979453891033313360450566231799817235909870703305251882148815300039901182423555720744511097191213558582333947486145643936209436429861459818657165514831508995532806095767573612897734931934464457439186256129656870180427666798177226098162365206843136388958797315823095018961161830060067888704158411113021936699717488537043818347327514186705539936039538089917206525650777440441346062193305862694848455818214924048398677393321802223098624883869842467143479928126850611020348180949785855592598401719545072696543894743248369052867260843453445485718938521282335556753891879162649110361308067436206034036169938892478827427045351380900771417917341900028453307130545355501211463304632024520627655631821070230532118165612376021356965304021276797851727149351693358118162279383298348636031119364598748197168554755468465506143138394794665897010027395635992754259344415068221547935283939146172819880367129476284981480296416931637874107767133833786888809722208517695776440344353573897884546135810985909027560710704307142935931101585529006027771142519309378351443783507236873687517134531588491859128766426771450736897669072758998759705713140270845930529961800243051976653606849389185950429986373431666586169305462940690289784524045844349552856264004572609783489393690483154857765166987788602703774704146222307170389002227550099005148659957156113711056361502638037178225680332207288388613121781659178117389527738151276818782150215251349178852784854243423601193903875503155599564442203298405339473571853767701741321819489988397892044349927005902930385022329761963129751207533010991149831284647904349622816661089731308943379674209476168909101352897154699576543629790775773277290964925862325584575366817615306559956232508314611586292419264544676721238266117662396106039364672157394450463235740331638755658967396240919081606349740298963781938108735952574294040982825613875704250366264905689434893900145844740362431879855413210968922049515514568780972925384107788266128513896135668182287122637536361134934688920840694857247177005622664559320826073517447289551429738007077793084799115183245028096844363335782629894479377135343196815159724132199197865834429155329362001390537312093021770225921887179221066673476583880189060299653276073036403317153122429950629463879046129162127208971808106237203217743041017419835418193641055310586469744597242977588067082492950586903864356742399034336282604608049992449469410567477244747727514991619102240574166296860961212846450694662317255061346169711735204143975984308762648769682409360298292207183828803141862582038635673828646890806868080008248417839198078312583456777808890945792
  | _ => 0

private def node (field j : ℕ) := (packedNodes field >>> (32*j)) % 4294967296

private theorem checked_nodes {P : ℕ → Prop}
    (h : ∀ i : Fin 17, ∀ j : Fin 32, i.val*32+j.val ≤ 512 → P (i.val*32+j.val))
    (i : ℕ) (hi : i ≤ 512) : P i := by
  have hh := h ⟨i/32,by omega⟩ ⟨i%32,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.div_add_mod'] using hh (by dsimp; omega)

private def doubled (j : ℕ) := if j ≤ 256 then 2*j else 1024-2*j

private def nodeDepth (j : ℕ) := (512/(Nat.gcd 512 j)).log2

private theorem endpoint_rows (j : ℕ) (hj : j ≤ 512) : j ≠ 0 → j ≠ 512 →
    nodeDepth (doubled j) < nodeDepth j ∧
    2 * (node 0 j : ℤ)^2 ≤ 100000000 * (100000000 +
      (if j ≤ 256 then (node 0 (doubled j) : ℤ) else -(node 1 (doubled j) : ℤ))) ∧
    100000000 * (100000000 + (if j ≤ 256 then (node 1 (doubled j) : ℤ) else -(node 0 (doubled j) : ℤ)))
      ≤ 2 * (node 1 j : ℤ)^2 := by
  revert j
  apply checked_nodes
  decide +kernel

private theorem grid_cos_bounds (j : ℕ) (hj : j ≤ 512) :
    ((node 0) j : ℝ) ≤ 100000000 * Real.cos (Real.pi * j / 1024) ∧
      100000000 * Real.cos (Real.pi * j / 1024) ≤ ((node 1) j : ℝ) := by
  by_cases hz : j = 0
  · subst j
    change (100000000 : ℝ) ≤ _ ∧ _ ≤ 100000000
    norm_num
  by_cases he : j = 512
  · subst j
    rw [show (node 0) 512 = 0 by decide, show (node 1) 512 = 0 by decide]
    rw [show Real.pi * (↑(512 : ℕ) : ℝ) / 1024 = Real.pi / 2 by norm_num; ring,
      Real.cos_pi_div_two]
    norm_num
  obtain ⟨hrank, hlo, hhi⟩ := endpoint_rows j hj hz he
  let x := Real.pi * j / 1024
  have hjr : (j : ℝ) ≤ 512 := by exact_mod_cast hj
  have hx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc
    ⟨by dsimp [x]; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) j)],
      by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left hjr Real.pi_pos.le]⟩
  have hdb : doubled j ≤ 512 := by unfold doubled; split <;> omega
  obtain ⟨hl, hu⟩ := grid_cos_bounds (doubled j) hdb
  have hdouble := Real.cos_two_mul x
  have hnn : (0 : ℝ) ≤ (node 1) j := by positivity
  by_cases hhalf : j ≤ 256
  · simp only [ite_eq_left hhalf] at hlo hhi
    have hxe : Real.pi * (doubled j : ℝ) / 1024 = 2 * x := by simp [doubled, hhalf, x]; ring
    rw [hxe, hdouble] at hl hu
    have h₁ : 2 * ((node 0) j : ℝ)^2 ≤ 100000000 * (100000000 + ((node 0) (doubled j) : ℝ)) := by
      exact_mod_cast hlo
    have h₂ : 100000000 * (100000000 + ((node 1) (doubled j) : ℝ)) ≤ 2 * ((node 1) j : ℝ)^2 := by
      exact_mod_cast hhi
    change _ ≤ 100000000 * Real.cos x ∧ 100000000 * Real.cos x ≤ _
    constructor <;> nlinarith only [h₁, h₂, hx, hl, hu, hnn]
  · simp only [ite_eq_right hhalf] at hlo hhi
    have hxe : Real.pi * (doubled j : ℝ) / 1024 = Real.pi - 2 * x := by
      simp only [doubled, ite_eq_right hhalf, Nat.cast_sub (show 2*j ≤ 1024 by omega), Nat.cast_mul,
        Nat.cast_ofNat, x]
      ring
    rw [hxe, Real.cos_pi_sub, hdouble] at hl hu
    have h₁ : 2 * ((node 0) j : ℝ)^2 ≤ 100000000 * (100000000 + -((node 1) (doubled j) : ℝ)) := by
      exact_mod_cast hlo
    have h₂ : 100000000 * (100000000 + -((node 0) (doubled j) : ℝ)) ≤ 2 * ((node 1) j : ℝ)^2 := by
      exact_mod_cast hhi
    change _ ≤ 100000000 * Real.cos x ∧ 100000000 * Real.cos x ≤ _
    constructor <;> nlinarith only [h₁, h₂, hx, hl, hu, hnn]
termination_by nodeDepth j

private def interpNumerator (f j : ℕ) := node f (j/2)+node f ((j+1)/2)

private def crossNumerator (a f i j : ℕ) :=
  node a i * interpNumerator f j + node a (512-i)*interpNumerator f (512+j)

private def nodeCheck (a f p q τ lam j : ℕ) : Prop :=
  let U := 100000000
  (max τ (node 1 j+191))^p ≤ (node a j)^q * U^(p-q) ∧
  1000000 ≤ node f j ∧ node f j ≤ 300000000 ∧
  crossNumerator a f j j ≤ 2*lam*node f j ∧ (j < 512 →
    crossNumerator a f j (j+1)+crossNumerator a f (j+1) j ≤ 2*lam*(node f j+node f (j+1)))

private instance (a f p q τ lam j : ℕ) : Decidable (nodeCheck a f p q τ lam j) := by
  unfold nodeCheck
  infer_instance

private theorem clipped_rows (j : ℕ) (hj : j ≤ 512) :
    nodeCheck 2 3 12 11 13300000 116306995 j ∧ nodeCheck 4 5 14 5 63600000 115113067 j := by
  revert j
  apply checked_nodes
  decide +kernel

private def lerp (u a b : ℝ) := (1-u)*a+u*b

private theorem lerp_mono {u a b c d : ℝ} (hu : u ∈ Set.Icc 0 1) (ha : a ≤ c) (hb : b ≤ d) :
    lerp u a b ≤ lerp u c d := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2))
      (mul_le_mul_of_nonneg_left hb hu.1)

private theorem cos_chord {x u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    Real.cos (lerp u x (x+Real.pi/1024)) ≤
      lerp u (Real.cos x) (Real.cos (x+Real.pi/1024)) + 191/100000000 := by
  have cv : ConvexOn ℝ Set.univ (fun y : ℝ => Real.cos y+y^2/2) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun y => -Real.sin y+y)
      (f'' := fun y => -Real.cos y+1) convex_univ (by fun_prop)
    · intro y _
      have h := (Real.hasDerivAt_cos y).add (((hasDerivAt_id y).pow 2).div_const 2)
      convert h.hasDerivWithinAt using 1
      · rfl
      · dsimp; ring
    · intro y _
      exact ((Real.hasDerivAt_sin y).neg.add (hasDerivAt_id y)).hasDerivWithinAt
    · exact fun y _ => by linarith only [Real.cos_le_one y]
  have h := cv.2 (x := x) (y := x+Real.pi/1024) (Set.mem_univ _) (Set.mem_univ _)
    (sub_nonneg.mpr hu.2) hu.1 (by ring : 1-u+u=1)
  simp only [smul_eq_mul] at h
  have h1 : u*(1-u) ≤ 1/4 := by nlinarith only [sq_nonneg (u-1/2)]
  have h2 : Real.pi^2 < 16 := by
    nlinarith only [mul_pos (sub_pos.mpr readout_pi_lt_four)
      (by linarith [Real.pi_pos] : 0 < 4+Real.pi)]
  unfold lerp
  nlinarith only [h,mul_le_mul_of_nonneg_right h1 (sq_nonneg Real.pi),h2]

private theorem clipped_chord {x u t τ a b : ℝ} (hu : u ∈ Set.Icc 0 1) (ht : 1 ≤ t) (hτ : 0 ≤ τ)
    (ha : Real.cos x+191/100000000 ≤ a) (hb : Real.cos (x+Real.pi/1024)+191/100000000 ≤ b) :
    (max (Real.cos (lerp u x (x+Real.pi/1024))) τ)^t ≤ lerp u ((max a τ)^t) ((max b τ)^t) := by
  have h : max (Real.cos (lerp u x (x+Real.pi/1024))) τ ≤ lerp u (max a τ) (max b τ) := by
    apply max_le
    · refine (cos_chord hu).trans ?_
      have h := lerp_mono hu (ha.trans (le_max_left a τ)) (hb.trans (le_max_left b τ))
      dsimp [lerp] at h ⊢
      linarith only [h]
    · have h := lerp_mono hu (le_max_right a τ) (le_max_right b τ)
      dsimp [lerp] at h ⊢
      linarith only [h]
  refine (Real.rpow_le_rpow (hτ.trans (le_max_right _ _)) h (by linarith)).trans ?_
  exact (convexOn_rpow ht).2 (hτ.trans (le_max_right a τ)) (hτ.trans (le_max_right b τ))
    (sub_nonneg.mpr hu.2) hu.1 (by ring)

private theorem node_power {p q c a : ℕ} (hq : 0 < q) (hp : q ≤ p)
    (hh : c^p ≤ a^q * 100000000^(p-q)) :
    ((c:ℝ)/100000000)^((p:ℝ)/q) ≤ a/100000000 := by
  apply le_of_pow_le_pow_left₀ hq.ne' (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'),Real.rpow_natCast,
    div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (c:ℝ)^p ≤ (a:ℝ)^q*(100000000:ℝ)^(p-q) := by exact_mod_cast hh
  have he := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (100000000:ℝ)^q)
  rwa [mul_assoc,← pow_add,Nat.sub_add_cancel hp] at he

private noncomputable def piece (v : ℕ → ℝ) (x : ℝ) :=
  let i := ⌊x⌋₊
  lerp (x-i) (v i) (v (i+1))

private theorem piece_cell (v : ℕ → ℝ) (i : ℕ) {u : ℝ} (hu : u ∈ Set.Ico 0 1) :
    piece v (i+u) = lerp u (v i) (v (i+1)) := by
  have hf : ⌊(i:ℝ)+u⌋₊ = i := (Nat.floor_eq_iff (by positivity [hu.1])).mpr
    ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  simp [piece,hf]

private noncomputable def halfNode (v : ℕ → ℝ) (i : ℕ) := (v (i/2)+v ((i+1)/2))/2

private theorem piece_half (v : ℕ → ℝ) (i : ℕ) {u : ℝ} (hu : u ∈ Set.Ico 0 1) :
    piece v ((i+u)/2) = lerp u (halfNode v i) (halfNode v (i+1)) := by
  let j := i/2
  rcases (show i=2*j ∨ i=2*j+1 by dsimp [j]; omega) with he | he
  · have eq : ((i:ℝ)+u)/2 = j+u/2 := by rw [he]; push_cast; ring
    rw [eq,piece_cell v j (u := u/2) ⟨by linarith only [hu.1],by linarith only [hu.2]⟩]
    simp only [halfNode,show i/2 = j from rfl,show (i+1)/2 = j by omega,show (i+1+1)/2 = j+1 by omega,lerp]
    ring
  · have eq : ((i:ℝ)+u)/2 = j+(1+u)/2 := by rw [he]; push_cast; ring
    rw [eq,piece_cell v j (u := (1+u)/2) ⟨by linarith only [hu.1],by linarith only [hu.2]⟩]
    simp only [halfNode,show i/2 = j from rfl,show (i+1)/2 = j+1 by omega,show (i+1+1)/2 = j+1 by omega,lerp]
    ring

private theorem gate_cell {a f p q τ lam i : ℕ} (hi : i < 512) (hp : q ≤ p) (hq : 0 < q)
    (rows : ∀ j ≤ 512, nodeCheck a f p q τ lam j) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    (max (Real.cos (Real.pi*(i+u)/1024)) ((τ:ℝ)/100000000))^((p:ℝ)/q) ≤
      lerp u ((node a i:ℝ)/100000000) ((node a (i+1):ℝ)/100000000) := by
  let x := Real.pi*i/1024
  have hh (j : ℕ) (hj : j ≤ 512) : Real.cos (Real.pi*j/1024)+191/100000000 ≤
      (node 1 j+191:ℝ)/100000000 := by linarith only [(grid_cos_bounds j hj).2]
  have ht : 1 ≤ (p:ℝ)/q := (one_le_div (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hp)
  have hj : Real.pi*i/1024 + Real.pi/1024 = Real.pi*(i+1:ℕ)/1024 := by push_cast; ring
  have h := clipped_chord hu ht
    (by positivity : 0 ≤ (τ:ℝ)/100000000) (hh i hi.le)
    (hj.symm ▸ hh (i+1) hi)
  have he : lerp u (Real.pi*i/1024) (Real.pi*i/1024+Real.pi/1024) = Real.pi*(i+u)/1024 := by unfold lerp; ring
  rw [he] at h
  refine h.trans (lerp_mono hu ?_ ?_)
  all_goals
    rw [max_div_div_right (by norm_num : (0:ℝ)≤100000000),max_comm]
    exact_mod_cast node_power hq hp (rows _ (by omega)).1

private noncomputable def clipTransfer (τ t : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  (max |Real.cos (Real.pi*x/2)| τ)^t * v (x/2) + (max |Real.sin (Real.pi*x/2)| τ)^t * v ((x+1)/2)

private noncomputable def gridWitness (f : ℕ) (x : ℝ) := piece (fun j => (node f j:ℝ)) (512*x)

private theorem witness_bounds {a f p q τ lam : ℕ} (rows : ∀ j ≤ 512, nodeCheck a f p q τ lam j)
    {x : ℝ} (hx : x ∈ Set.Ico 0 1) : 1000000 ≤ gridWitness f x ∧ gridWitness f x ≤ 300000000 := by
  let i := ⌊512*x⌋₊
  let u := 512*x-i
  have left : (i:ℝ) ≤ 512*x := Nat.floor_le (by linarith only [hx.1])
  have hi : i < 512 := (Nat.floor_lt (by linarith only [hx.1])).mpr (by push_cast; linarith only [hx.2])
  have hu : u ∈ Set.Ico 0 1 := ⟨sub_nonneg.mpr left,by dsimp [u,i]; linarith only [Nat.lt_floor_add_one (512*x)]⟩
  rw [gridWitness,show 512*x=i+u by dsimp [u]; ring,piece_cell _ _ hu]
  have bounds (j : ℕ) (hj : j ≤ 512) : (1000000:ℝ) ≤ node f j ∧ (node f j:ℝ) ≤ 300000000 :=
    ⟨by exact_mod_cast (rows j hj).2.1,by exact_mod_cast (rows j hj).2.2.1⟩
  have le := lerp_mono ⟨hu.1,hu.2.le⟩ (bounds i hi.le).1 (bounds (i+1) hi).1
  have ge := lerp_mono ⟨hu.1,hu.2.le⟩ (bounds i hi.le).2 (bounds (i+1) hi).2
  dsimp [lerp] at *; constructor <;> linarith only [le,ge]

private theorem witness_step {a f p q τ lam : ℕ} (hp : q ≤ p) (hq : 0 < q)
    (rows : ∀ j ≤ 512, nodeCheck a f p q τ lam j) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    clipTransfer (τ/100000000) ((p:ℝ)/q) (gridWitness f) x ≤ (lam/100000000)*gridWitness f x := by
  let i := ⌊512*x⌋₊
  let u := 512*x-i
  have left : (i:ℝ) ≤ 512*x := Nat.floor_le (by linarith only [hx.1])
  have hi : i < 512 := (Nat.floor_lt (by linarith only [hx.1])).mpr (by push_cast; linarith only [hx.2])
  have hu : u ∈ Set.Ico 0 1 := ⟨sub_nonneg.mpr left,by dsimp [u,i]; linarith only [Nat.lt_floor_add_one (512*x)]⟩
  have huv : u ∈ Set.Icc 0 1 := ⟨hu.1,hu.2.le⟩
  have ix : 512*x=i+u := by dsimp [u]; ring
  let V (j : ℕ) : ℝ := node f j
  let G (j : ℕ) : ℝ := (node a j:ℝ)/100000000
  let C (k j : ℕ) := G k*halfNode V j + G (512-k)*halfNode V (512+j)
  have ce (k j : ℕ) : C k j = (crossNumerator a f k j : ℝ)/200000000 := by
    dsimp [C,G,V,halfNode,crossNumerator,interpNumerator]
    push_cast; ring
  let rate : ℝ := (lam:ℝ)/100000000
  have on (k : ℕ) (hk : k ≤ 512) : C k k ≤ rate*V k := by
    have hh : (crossNumerator a f k k:ℝ) ≤ 2*(lam:ℝ)*V k := by dsimp [V]; exact_mod_cast (rows k hk).2.2.2.1
    rw [ce]; dsimp [rate]; linarith only [hh]
  have mid : C i (i+1)+C (i+1) i ≤ rate*(V i+V (i+1)) := by
    have hh : (crossNumerator a f i (i+1):ℝ)+crossNumerator a f (i+1) i ≤ 2*(lam:ℝ)*(V i+V (i+1)) := by
      dsimp [V]; exact_mod_cast (rows i hi.le).2.2.2.2 hi
    rw [ce,ce]; dsimp [rate]; linarith only [hh]
  have h1 := gate_cell hi hp hq rows huv
  have h2 := gate_cell (i := 511-i) (by omega) hp hq rows (u := 1-u)
    ⟨by linarith only [huv.2],by linarith only [huv.1]⟩
  have nn : 0 ≤ Real.pi*x/2 := by positivity [hx.1,Real.pi_pos]
  have hh : Real.pi*x/2 ≤ Real.pi/2 := by nlinarith only [mul_le_mul_of_nonneg_left hx.2.le Real.pi_pos.le]
  have cn := Real.cos_nonneg_of_mem_Icc (show Real.pi*x/2 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith only [nn,Real.pi_pos],hh⟩)
  have sn := Real.sin_nonneg_of_nonneg_of_le_pi nn (by linarith only [hh,Real.pi_pos])
  have angle : Real.pi*(i+u)/1024 = Real.pi*x/2 := by rw [← ix]; ring
  rw [angle] at h1
  have ref : Real.pi*((511-i:ℕ)+(1-u))/1024 = Real.pi/2-Real.pi*x/2 := by
    rw [Nat.cast_sub (by omega : i ≤ 511)]
    push_cast; rw [show x=((i:ℝ)+u)/512 by linarith only [ix]]; ring
  rw [ref,Real.cos_pi_div_two_sub,show 511-i+1=512-i by omega,show 511-i=512-(i+1) by omega] at h2
  have hg₁ : (max |Real.cos (Real.pi*x/2)| ((τ:ℝ)/100000000))^((p:ℝ)/q) ≤ lerp u (G i) (G (i+1)) := by
    rwa [abs_of_nonneg cn]
  have hg₂ : (max |Real.sin (Real.pi*x/2)| ((τ:ℝ)/100000000))^((p:ℝ)/q) ≤ lerp u (G (512-i)) (G (512-(i+1))) := by
    rw [abs_of_nonneg sn]
    convert h2 using 1
    dsimp [lerp,G]; ring
  have v0 : gridWitness f x = lerp u (V i) (V (i+1)) := by rw [gridWitness,ix,piece_cell _ _ hu]
  have v1 : gridWitness f (x/2) = lerp u (halfNode V i) (halfNode V (i+1)) := by
    rw [gridWitness,show 512*(x/2)=(i+u)/2 by linarith only [ix],piece_half _ _ hu]
  have v2 : gridWitness f ((x+1)/2) = lerp u (halfNode V (512+i)) (halfNode V (512+(i+1))) := by
    rw [gridWitness,show 512*((x+1)/2)=((512+i:ℕ)+u)/2 by push_cast; linarith only [ix],piece_half _ _ hu]
    rfl
  have va := (witness_bounds rows (x := x/2) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩).1
  have vb := (witness_bounds rows (x := (x+1)/2) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩).1
  unfold clipTransfer
  refine (add_le_add (mul_le_mul_of_nonneg_right hg₁ (by linarith only [va]))
    (mul_le_mul_of_nonneg_right hg₂ (by linarith only [vb]))).trans ?_
  rw [v0,v1,v2]
  have bd := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (on i hi.le) (sq_nonneg (1-u)))
    (mul_le_mul_of_nonneg_left mid (mul_nonneg hu.1 (sub_nonneg.mpr huv.2))))
    (mul_le_mul_of_nonneg_left (on (i+1) hi) (sq_nonneg u))
  dsimp only [C] at bd
  dsimp only [lerp]
  change _ ≤ rate*_
  linarith only [bd]

private theorem transfer_moment {t τ cmin cmax Λ : ℝ} {v : ℝ → ℝ} (hτ : 0 < τ) (hc : 0 < cmin)
    (hv : ∀ θ ∈ Set.Ico (0 : ℝ) 1, cmin ≤ v θ ∧ v θ ≤ cmax)
    (hΛ : 0 ≤ Λ) (hstep : ∀ θ ∈ Set.Ico (0 : ℝ) 1, clipTransfer τ t v θ ≤ Λ * v θ)
    (m : ℕ) : (∑ d ∈ range (2 ^ m), ∏ s ∈ Icc 1 m,
      (max |Real.cos (Real.pi * d / 2 ^ s)| τ)^t) ≤ cmax / cmin * Λ ^ m := by
  let W (n d : ℕ) := ∏ s ∈ Icc 1 n, (max |Real.cos (Real.pi * d / 2 ^ s)| τ)^t
  have hW (n d : ℕ) : 0 ≤ W n d := prod_nonneg fun _ _ => Real.rpow_nonneg (hτ.le.trans (le_max_right _ _)) _
  have hθ {n d : ℕ} (hd : d ∈ range (2 ^ n)) : (d : ℝ) / 2 ^ n ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast mem_range.mp hd
  have H (n : ℕ) :
      (∑ d ∈ range (2 ^ n), W n d * v (d / 2 ^ n)) ≤ Λ ^ n * v 0 := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      have hshift (d : ℕ) : W n (2 ^ n + d) = W n d :=
        prod_congr rfl fun s hs => congrArg (fun x : ℝ => (max x τ)^t) (abs_cos_shift (mem_Icc.mp hs).2 d)
      have hrow (d : ℕ) : W (n+1) d * v (d / 2 ^ (n+1)) +
          W (n+1) (2^n+d) * v (↑(2^n+d : ℕ) / 2 ^ (n+1)) =
          W n d * clipTransfer τ t v (d / 2 ^ n) := by
        have hchild : (↑(2^n+d : ℕ) : ℝ) / 2 ^ (n+1) = (d / 2 ^ n + 1) / 2 := by
          push_cast
          rw [pow_succ]
          field_simp
          ring
        have hang : Real.pi * (↑(2^n+d : ℕ) : ℝ) / 2 ^ (n+1) =
            Real.pi * (d / 2 ^ n) / 2 + Real.pi / 2 := by
          rw [mul_div_assoc, hchild]
          ring
        have hw (i : ℕ) : W (n+1) i = W n i * (max |Real.cos (Real.pi * i / 2^(n+1))| τ)^t :=
          prod_Icc_succ_top (by omega) _
        rw [hw, hw, hshift, hang, Real.cos_add_pi_div_two, abs_neg, hchild]
        simp only [clipTransfer, pow_succ, ← div_div, mul_div_assoc]
        ring
      rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ, mul_two], sum_range_add, ← sum_add_distrib]
      simp_rw [hrow]
      calc
        _ ≤ ∑ d ∈ range (2 ^ n), W n d * (Λ * v (d / 2 ^ n)) :=
          sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hstep _ (hθ hd)) (hW n d)
        _ = Λ * ∑ d ∈ range (2 ^ n), W n d * v (d / 2 ^ n) := by
          rw [mul_sum]; apply sum_congr rfl; intros; ring
        _ ≤ _ := by simpa [pow_succ, mul_left_comm, mul_assoc, mul_comm] using
            mul_le_mul_of_nonneg_left ih hΛ
  change (∑ d ∈ range (2 ^ m), W m d) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, sum_mul]
  calc
    _ ≤ ∑ d ∈ range (2 ^ m), W m d * v (d / 2 ^ m) :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hv _ (hθ hd)).1 (hW m d)
    _ ≤ _ := (H m).trans (by rw [mul_comm cmax]; exact
      mul_le_mul_of_nonneg_left (hv 0 ⟨le_rfl, zero_lt_one⟩).2 (pow_nonneg hΛ _))

private theorem certified_trim {a f p q τ lam : ℕ} (hp : q ≤ p) (hq : 0 < q) (hτ : 0 < τ)
    (rows : ∀ j ≤ 512, nodeCheck a f p q τ lam j) {m k : ℕ} (hk : k ≤ m) :
    (∑ d ∈ range (2^m), maxFreqCosProd m k d^((p:ℝ)/q)) ≤
      300 * (((τ:ℝ)/100000000)⁻¹ ^ k)^((p:ℝ)/q) * ((lam:ℝ)/100000000)^m := by
  let t := (p:ℝ)/q
  let z := (τ:ℝ)/100000000
  have hz : 0 < z := by dsimp [z]; positivity
  have step := transfer_moment hz (by norm_num : (0:ℝ) < 1000000) (fun _ hx => witness_bounds rows hx)
    (by positivity : 0 ≤ (lam:ℝ)/100000000) (fun _ hx => witness_step hp hq rows hx) m
  have hne : ((range m).powersetCard k).Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  have nn (d : ℕ) : 0 ≤ maxFreqCosProd m k d := by
    rw [maxFreqCosProd,dite_eq_left hne]
    exact (prod_nonneg (fun _ _ => abs_nonneg _) : 0 ≤ freqCosProd m hne.choose d).trans
      (le_sup' (fun F => freqCosProd m F d) hne.choose_spec)
  let W (d : ℕ) := ∏ s ∈ Icc 1 m, (max |Real.cos (Real.pi*d/2^s)| z)^t
  have term (d : ℕ) : maxFreqCosProd m k d^t ≤ (z⁻¹^k)^t*W d := by
    have h := Real.rpow_le_rpow (nn d) (maxFreqCosProd_le_clipped hz hk d) (by dsimp [t]; positivity : 0 ≤ t)
    rwa [Real.mul_rpow (by positivity) (prod_nonneg fun _ _ => hz.le.trans (le_max_right _ _)),
      ← Real.finsetProd_rpow _ _ (fun _ _ => hz.le.trans (le_max_right _ _))] at h
  calc
    _ ≤ ∑ d ∈ range (2^m), (z⁻¹^k)^t*W d := sum_le_sum fun d _ => term d
    _ = (z⁻¹^k)^t*∑ d ∈ range (2^m), W d := (mul_sum ..).symm
    _ ≤ (z⁻¹^k)^t*(300000000/1000000*((lam:ℝ)/100000000)^m) :=
      mul_le_mul_of_nonneg_left step (by positivity)
    _ = _ := by dsimp [t,z]; ring

/-- The two 513-node certificates bound the full grid moments of the maximum over all masks.
Both inequalities hold uniformly in grid width and mask cardinality. -/
theorem simultaneous_clipped_transfer_bounds {m k : ℕ} (hk : k ≤ m) :
    (∑ d ∈ range (2^m), maxFreqCosProd m k d^(12/11:ℝ)) ≤
      300 * (((133/1000:ℝ)⁻¹)^k)^(12/11:ℝ)*(116306995/100000000:ℝ)^m ∧
    (∑ d ∈ range (2^m), maxFreqCosProd m k d^(14/5:ℝ)) ≤
      300 * (((159/250:ℝ)⁻¹)^k)^(14/5:ℝ)*(115113067/100000000:ℝ)^m := by
  constructor
  · convert certified_trim (by decide) (by decide) (by decide) (fun j hj => (clipped_rows j hj).1) hk using 1; norm_num
  · convert certified_trim (by decide) (by decide) (by decide) (fun j hj => (clipped_rows j hj).2) hk using 1; norm_num

/-! ## The shared-mask moment on each half of the grid

The first field packs 1024 upper bounds for the five-fourths power on the dyadic bins.
The next fourteen fields are positive vectors for consecutive free steps. Each entry
uses 28 bits. A query returns to the first vector, and a free step at stage thirteen
preserves its bound. The integer inequalities below verify each transition.
-/

private def smallFields : ℕ → ℕ
  | 0 => 153354947460052085371197753340386110458452825319213069462888900321615367468667218224703835030632483949566775586272017397141161862028307337418898638783351575091013938623764475713043172910223158600122943727169219672993963331163817472446029456026985663693497570282856424242348899121644857068116575400457037483486268780884407309613408603175759403942556057970818813780351615161839994167795784311579063727998244265026680215613169745241066517331289107865171253270119549636355670994460807007743028967748319882531153261288934189586282964495673703039320556473622964076693299766476877316576703692618843631631711466988814083300968735617152352884559042894962384947732125936924391930794980845680231493314277768123124451146717646709440161593325784840697355536865902186741269292284990381365138645814666570060005762402566771231398557125755468571867660112608197238011205278730398029991869297852427215369059058698649492306379548378686109397693629310331976284492260687011645251363394904837227490634421357406142989820661944266670944796699093264121885892546887309039296753130146871566268808428227627049017079254268320277105323004053801575342491448068066913839438019689503518561039368812561848742133832477182957901279266610190681869001689325295777506928163278251649648606253205865143360319675405213516394241155187736130925328307865227582412251087950975772506599302810070720295406498887237982998287561803044091869711939118878530012287378228202137041652120856138076180278785177549740181162903567693818259590032326969968141743861540764803933421310592985980836788476542922057409484099283514009456022667304882515911456526539210727080158971463050331634193495609570550977613133673526457843676159845720573361847523662381124594341556502419700183112175366886559708438678685694477738556335000982788249767363727172458436313365267107955361087745481366349283280993635026357171962893017392809551806308696955083231601657600559380703082627111577334967850274741145206676443725853571328343140872997664429150182766686756827640184464502741264518333471918063591889951161575725737964006328880660769367832300742141023093438840355803417141828284090621297257013421440559490562658064146887257973294808589663972382827261930345557756705080061333458620358565740579810653518630919571571484026492915180428363303758651566272946234082466675713377912868692596022280522749254295006849910548991251893151560688710628455270550496840174664702747160062314231140412929724601158394486267540387424703063363127074894452643810218347786992417551735273305666384667606284475930512094051484440465864103769768215661453916360413133065472210658851323114762707825175733275655195314637204088973356570835774947550906449579527053956849134806074341592138579945593655445471249397810125425177982257275221403788361068239903548060225114345957605453042091605663318519483269060049787613575691284259133471358359216847707494078382562861996731565451524716246641636258279440971284019607290739946222067023225840510394691529593197567446571960482483929960696739719028121302040529437943392129542901922449011961155369501653582690282684811690289843509509868605948168121881021053504474550076461834761992023810149875832691678940043452021542263368771613707843364496042702699069102659816201916051009669916411914412002295193402456041487570754634722838235707015362781561296649915925474611585547727234701122747804119353108238764168013639066688834369322913005706953992713873672823259971322045259149761319366350498210168156470667518442513505778807168972422657830238195778008525602882813221377998127911301820238706058520695355957587248955226537876033449732346111935191144913417343266733125845607889061000078133954926062202293419033586958746739404326221108098238687034458039129664509365853639803613805958928875996290765342366667819975530036204679363791368369220991799962994928479215790541213594079579337572463403143851539017090392821867066499214490545299863406568270984811424122483948720930818747614123188479182376637515422901743843151257343821753556518052489122285434511664754070517237316499036003357723981759893668669510883720115581753896818933912116148359148683201732425442133037362704649873156512619978573840272187214878311176862775486925291899715550553844171010724128600761425915604755047366674879535073670228556852263555268745520929142444198218512384990620141652069259748628089239633010185741395441724037333235105617135907955180408417374111484981298345078656430862885052110838563722019934039699320207351679936034918982229390748834420520120083870386085893204438799564083747352749232849815822636593597604957796941362252021149368349367686075362995070070621656628058802952285463256422438617668394185834997760900315814304849087975516425429870877668863371886769659991068483179062852391794591775771858822476619672317295856468238807394614990918386876101673798292718274548013945796321286407025489687443932797365650659065688877174102531737478824095517152165547027407513124298285946269354940835159323338958057103529489703491939399184078833969502433790580479128533617584258473060616819182492679270479152436724299563404840225659133469975183881757776031286601103856454432456994636456945764593099309574884620871486855495028158539578145079027212159895683206262261707000856870179464723825728522399711786049990804341037826660948292354214199908443988844750476831422872882457133117728676964784455884383864303299298248256822876165961715626829173436218063664458890436858670871676877099446874254195091555863773828201124988258903639479433874002918771593966996397534658330062425129876608851938933105021534516474773623775824644797169005752858651597133387908057836836211321668852197250509892261397954749038302045219634896012866349763117575961831880517206297242998718361754301876456374746086163960059215091101522923348170968319978993586438018761817991986892573858679826576057836529444814059485675366849653214113166388673072287109319921716697567814813678341850942145416406359658091485214839254768114433538984803990827222414940095733655570397223379341402361399012733895598128912760759468095934096194140689066207726386657201009058338551193935475698531740645563713246586415907405232868311782028146605173732577929646060551581817640518761471794948038525545043374170014405284582886193856878500509399157624804397339209825292669882665004370562028461702749797056814470514264266956162065179982362487349785452650468740585572502337692686114110648619790353862318121758686491927264054764522303898695566624281775109713989027584443475799033336396411712005351416320840228224929433466494332420975525706890366354991392716973974451364949675641765142572811030147097898328997542631783418140616513273146795710157280509750871682401655621809583679398781245153300037781755995003335342828085110188215339169076352294873500215692660209374459624027485337548205396968435704373153412781888287718801425517921221555512390677422950398582935812925541027414919489157119131944546246875308643489333027033722259712863341339604502381275802011105520727707264000017234321485783120418039244301049619657210802436922024450617214110981278507543562867577354148224035726787443432572851873829293713394604358614392588555820286769108092443082773997752727106919066087635553858230841001197045045599758620981534448003333383811029392039310668154226787247968579242702166277449455128746605395181160095902520546752741921526206075939639908310084920120792964473273088646772476650293915901452132883192608116839809824957242411418317498102742095719181020258949888580972650905276095918046503462635852568202476424315848527408624526291415743548262293022182500740890695774211803378022045871675386027001401092575540627584355501706893700684250641330297135572043386597349417400026838069849535782944697699066670662763093599532922013693653030633375449098898817918580987360357942369283067868229283914227468813488116619779260849978094452911088015632404440667204258395523644661625851830614212357627238957728475390055899509154529327932820547245621683818023267257979770836293478388954562675288223773483792925485278621173753544985861297419107544161438800704582027781572165199216837337764688655615271756423575377562209008621630037870976101197576764649477472548537300719698979433298931229296333012819305354939727823487515677510380755955972188801453498374963021262872146386683296885303537738600308520870008876472209854360711463869791800435886771028268348779862324204429870120233369481764979045993366375594736163157039687439722735139613622606208407506886914161375539660809151642864119652865530596905616230169227830456057491779289222490248760424130295649180537470963950230273157976092322854704533161273921000940616736409366641917547452528374174646421620343917037445204422735950651537244690949969989992717015780829528320119958250288012311519488
  | 1 => 504888874277490043927677093851450253905469772189086362428872844290659618405449819029994025288560956669670407268078819856975157528723209138777668422970516024439568450929961444292746219505881735555620341195659635728784328588247075526144792112502439850443341790461215535501713296889979326892659627774003755293638742018392903147918897218634124340443352597349964107215110363399923683413235767684353583653590184088532207843901416399193065357299880158155569897624080743090160243943832981727267438148468363807567537908232450654270087520990067571256184423210970015674005912634936570460654427348672717556416946052917296704258506357200984207812877814743847408861933775320853041654137571172182469156493297545071908583164189798971109522168415661455885520427812348222626446521901306650725008135188184071110286359816976456159026618942862662579941408634962474834658431139795203099531545361172578159278471407266833396325340360810768528636709806657101677149804104253668226508734032524034811209156315952670347657123167925997916557484335021519489899401208787926880053174307573734878168049777613298386786691211889420390119887866521289105175160034073494381857343680915023616668460132715900994305744643201554063163400717616862363979446848143769831515567502999897183603976520957487553280934118394177299311540048280062628981805357546018404409930162216806873609697155631058957214308737012592260824960211271677516285770369773978530839875352316011534176644979276554587490593737612841604201413674874657722718486559840701974784619921482214866841295117370850864941625213523111708940030130853680254312986969858824740635224970055208862482042819480007247876519393205572311737040811876879685087617592242446038601963052965932510308204740159499158429807367046181811859982566740168760735356696468452918319533839119098951244616274966986395212315091042477001673853813608332916207968197102414441643883405185527126839666227656997362682452546739252822828485447232833547359852399032962974738775265544462510861356102381841154960168422883536210690323336757848016605090952123222791315670896758443106927192505204746414555916915809557175432495386876663673807054250510597806059391158058529741069433163126388752805273921737985068995278159897958929134585571243962471951949100234097656845051553834231404878624998662231362429635004442682723485511991330767455592119922080193476485053287194065390388845978541227250541533811918528508462592223869326619343270352307286209842907342093908193673079820677853974838794425407795304940725456332165156033771226125260631701205680456282329646150160973215884512310706447181122254791516616811558749049775813011119753708706584830207402718154822559616066362391988048244693214773191888792626280558874405672454193270121583979628697267160519711759194610031183609976090589058513466526583807063169269551923494084663789841942030595980564764544913098137856158589622470987919604858423475360541079814639006418651832193924523823882370778739127898656348019531023993183254700874818590466692618282371825373668251266093220394262695570934982667764935699141764458586965392314694689538648695648198984167796599264273312192241622618595584414344468980993139964129178048263246043031766895738682242125557046855468653060430598177972193713940743104087498542113773780233681193611896498395349982205928455193371085371345895694602151414535733049219882728850827969014472935281948376397909672928257443845035631249517657371442774360009687134982944049514512752700863677612172364034831653296829151079867501349284730620029672962891782095226945554100254185652027203567220358056364498881718023674803755039567211482065672872429676403873728525036857288191606877805641053064941351117683644512326076395414660366296603189935488301326510814777481701167352561157169740712257130753032674407751274766941311137670254606028815148229062254620688112146986271908301021226506205332000949087200151484665160727017884167905282582138216194962695233289443442432839054846066751425878514918147891015947512256134985433757040488297232985607757190399236937637752178804967649021749253755880579763722994713568387408896579079672210056813851034226817638969027289393921705525833572672216795764700219742753434794659533602989669885823002307641558282472409827707106410254133246392077606035501009705423973588414488965651509425521482924041677186368661962779123201334102432585212344163630095053157784276099971881076439855011688302230081371847106477480909486042735394652177049281325268124883341923631093075880139282684048415844093998168637045591389998988088588424552608756971851633957379926029607804700262319286194682318800457320819779272095299716950323479319882309789567707462742373730479097665502268722108830517480829531359453462944557500959798813500072551517665277532283983279224110756931718282507038386097648362800915528382049950955956023610879728096723112219452473825778928726344989294412547164766171863292226641328377779926278889595492076503721954554215676578567542394043735789801667160648251704660769623814434543272496295315787578960667705635997223230415846109421698094280728950643708646275028518406106539134344599718870705901648971811021603208022343400758941335938389717425565790500093377646949429435246310750867827373602487222574695065925431965503414255829952634745054935736735230860873786879674846708304022965835827067538320767510581275708287737752414374865689554750646292642968116141382980411713898583398999694954642235573181166272323222143675702919742821818000799911406450459295474333802562745887582530349462416776569432944339445409533607337992124591659638035557755260373548645281357437410654126672304838204026057488897140889846591757757017904134122414718285153346548832192283957103910805614677570255725103934489479222164002565450835795832120783325469163991024862149988868590296137128758704365034250326626193186303959123464142832340582518555057686167933596449279104423100990471134749736169220993026095447310682299730257378399570918867212839834109706722270544802950418544804158599910056952522312577207248500563531409688315349785906990088325182890094144774957038965540088565864444936799767779062718243325799487134827601354240547443538742119306860743684694794924498664256268457819662753699486916899034749937894864553234146866425564790610245788189007674030493299189678004697813325804858138316661150701061070455815527283891736007791593781488487396895057702808187645493801200556065031913004165363437755391620003298972644990001977498164771837026345265379309592806560138413816772058071104275920874963486869484249040350959699504015591336000435713510830878271829552781651496164125086369696810631445201716476335317856276400625348152479355635677983469870253115832641799447386693238806965912471060473606683018178384258170577503071341183212299435361327447048426813367516448741140258100591815203734126882377136127231603733052345103778878511577491940072796601105384790059519751545611768296681588574477213538893614452381694220084278651721718169126434297390851840362068280483207187210734304704567754036889898980571800682984646927312989996747282944488233193288699668844231325270926450686546051581372158977477603398362042379145698300334120174702778200364293159782006166448986460756811526320769483444789073564328710708595213182379694646054993233050212895618156008067067672822651250570822939922417872126426071338669482923295488824605106273517152799700344097220880133928072375542223759663284100247312471222114675468629828001023520549825230946569958153695247209872335666224499569710922120716477117700191653149305530184476830111662000127529609929221962594519083414224691687184498852244763654057602847650254512957574138725225955391638644445737481313151031821168784620184723538472736065921485471045646275652911098901414736335457531437492548362657463874789039072039241513155350169993888093763476575957333186844023024960722099785744291997421368587292930441322913955088039329362864220868595520277022496878026603831113956600902635500254025900409432832133548522891706815510048214002540332541066368122355669837870188147279053455473366172324655509834562888696377676660652266253421433672577210053352345140998134441549495899547773923142467434697409819219033806346346130468180895988771085360457834273815309624692317524480746931096972120648222092486656734020703794576380608356771710877577569875230392811686505525362582379854384689221306910477707582308810941485458435683907951291794444852929496291860873423702560697338559150876336554083168100090631498330854127156529298521125092499537110010912831353766799954636800905146913456699764980377412316597363370936065378322895587525693439501902533542668454369701132698367020140839039452744975019738332895208827819853452101952744373597612442834466637185597625894336591587805385062512147014166501101900225333027072
  | 2 => 498091939079526423677157461250440826505753361619921899946875359781019562489502364556151558953446999776758488054918698191597521586197720981632732104198310102457533058509410521810766090856628950746865581887123420784584216121779040764326953723102385582049203602826548708370250641350489478238851920843649817823692087609002773155462572918436246562124840600414939958591397421301757234209552022441224836205060061762245501352074671957378549475643342045928449801417611091600702743718856104420539957978839922037320507049684884586348357485097790891034066310275993248710975973124243133076593375222984235622256159067455731120535450669729527280798267285480651279908798845852651731911475317669419345389756719342334054108416031782641452301162565222023804040729010656626766112696059668395824200974488925710496388362803034253603730906325192166058573065094213487801875214094879475440835452158683510244928516433290025668373944110592384459820357228282995543052965013500026704822296388153628997603690403600183175793556762541660777668269458784055431228392022834963855691605789127467581582822226727252041267476458259154950493484063781556949054527475604088411977339124127467537628180585647883498946669084501516073524120252966544124386118733081401608003514054463679991704190573020574360684852040730145529238248207401765739155850405351421477917084126672472207500034236484001006066150977681804205729606826869252701599722001287525322034382939305496795156730607428100043973979032990921807839815803868912439030086802892010209874935746868109462582520901746872722551464018462005168198938860747654148313201966583978897112298331010787778654997242536682427806171315436540713155359690586130173879306607820461423633660953963776566992566509975260054865185222387429728974645330599757631983467718262648208662994747772775763693055481745007090458588306420780774616608953693830222988975147425863228111831211447153547964675757266463987787527130099102653171378606616471742142333329341075384210681294378126170773389403853203432691199015428867661781481385784981716240426356882927393691870888584372982096699450376328010259792295507103701876224166976569632189398323829448230754457733366945205329373195316057460139946206399411262340643348376207040328602198161486250899762275401577367351410037731561333916456063074223607010514965548366507099777310814773085186316862145863131360185974405782403569995144909187861633230133408571022589173425275877560775640317106928947008664186128643585649747594185312944863716461855459812991706695354191311322298499811750708020715298260330914706924796849013092556527054698009700490706973960743934827742039140480781366028535298897365080922744693523678620831978050588116229670471314938141388329466791545202223614302029481439945479824247617850367039075159976106438077047304104487786013825657776176228497262156131094628518847446317019084382231518953548959073564175561448519249218556537746717855235709058629386848089761716488626879435357737751416481555488333152046077871126214959932372313382923398603351679580315294509883467948847925484320956615281231757763273657882197110459247813080133720823968204010543056314607427726425534281322991204678810897389570687063396169409836048003572670484573692862786079856410901977047330161020780347680411900676381577908944617948686042514845046925242661242612024400800812996364145591247901466832995131095456985782566206077006487962338995574113689792760084013852648758821435860031593406788892268015597040051667998337243597474387828713458580237077040632648368956756762805657385183863854114247072401493821199962801594267179199450993986653992649303658682533559988416775906320651180310055524244210281083354113030607934440148488742937766595999740130410753121803969162497414290991683800151026533447252050204472403720093823701142549792970198501316204319455960179275474585722360801979775251751610688549296056037474758942499610263773112974350998741605330645186452598363740135047983706915348412608022632818792347285411781975364329034044302695940898379467704601582754106597775295865567527497106478732177814633215365477271610211424406963641999931061938964177608632369094140853415633758000405354318545793720351234735894785972622123987137294530811493192519779761130661125674994722576681495762335599585382694376917275673287604466270989358315120274314342232717190481149975989427864840457968427150137514134131534911435991590626662006381106720781696608688132559490397795376284913239842531620017618911056316208837315160966496594116793814173643558324986151817497013620471022370043736968285440150141417427750868704519770970703893763435963792696085463066765771327655324652013839057721050421418522405192630881453003195428523987827705965218051657693461603695552176651326413680465187137453920534619387713872159231729334114460074128194313625639055696156585229907146156464182247523327412808362262429870727686308454392825152622547742565220126949132152495367303748119688819200282713713223492081165488758514350938415939413224477521818718127924516351493081974784812499958335991764638339424299990820856210618532747995340146131015922162587886120390996322486013066646697346507980550604719809511776805934571525714788510819846453827951200313547519941117091313837672028119672799694537409999877008789442635461641358486206412388469692378399961389377124603490799066896440349566902927275966061517451120950619886098371403891775236388839570502033953871946611186132071428690504717532716436562627340708919358221753443039569468969458113371312606000528986683083990126866732310463575542192188900328396535258577102354352620009932603449814262406371845982467718007734298118917146557733744444078775930222674071874794105301664709924679097075447774135282566200939993778315636815128750311049968285123703559976352273377376993402384510945493674063370799327294598839023618931440465828698577535245956267028710180654908747785575845502727566947831033779398552055504022286078207524642072096392305442386689038391824479685132655518822740266179244990031873560303477549177849376589451633889784099860191249566746085999822087029192645363342977982167159260351578226451604247187168735445334095774077659085337545430034544678684397347291170645550780905167989105030136033054391183061069783496365460527220755737256412288210757986405150511974950178028606355690364766618056587810329695671696296053105283855182427000603755934737937524230280871596857704564714294417457933038011138069692694781456096663582317943450752842182418056933856506017796331882312882524909218719546096977263466800620334915703221175758556337769877449969624844838161078667407383597606237707180090227904424655060323401786861952077687733872421809452932298049031385302295523323842648732870406087607294251195101948021375626477217329869294277468159945509677065931556652031998886350187817985084944880782825393550084109539962061133267234785874049691006289544176009051768725055724957066037714295553290604754224109498408534791792697564176623736678363467394108577104654819452947212740576018050739559841483483114997335265794724124386223785867758074036338749823941927594866973952491737403680165413207613011364110829249729731427479916264273325096065692043487433168553215803563262093630876498142816990266905897560147396412495975642923919028992692383835340879204016154362307100257336565043231943739136904864008832801647603639311141070290948953534558695289241242585618619893616968433730627445051692788563162839154632241666339164868715241544104692109103600081751339597630724315109314931912006632492091793777236550031029513807988049361805026025714649247251826260290736099730025150513415049562938602139309393629734776700616046782263493661630190141665600565904324252944769838492547153627166698793662883711762503772494740547659844092202929870485984831218996423397978396034545249604815562723360188626850704112440445583463205462732146274899470283538425375046681761016310031660421289004160437071989618027007759633571331064117170565309553999208828569537501939682463366583881230120373386445351118884659216393170770947281089453370647778958869221302395767852821464862139890713893827145570657916145588889024375849067609583191123382656438241791677108940480755161290567520526997210682983492075025115804546924489946324150258359453029644159333664532974644023860107304561020655383313384581015667693102344226753943522215829328363355608059458001644558262133041296607026922212507057073948085363677091635109532814380807936514950960303804232400328673665687379426272524570759787825393417632423464879408096593593424247209680648431557765730073496448252854471798679125392429974723819333353349357751522739377829064663332364041401941039167559262383224037335201839594045129858319144645642455201822337852551561097879807891037348655183589451711978175695759698461424679144332202169936
  | 3 => 491428774188117822963485528454558874579198100939419664416062058968047766088236191626942727564954887923777390366990255669714062812354586970385356935730327408235833002383595021413488917696747730104465734463487750888961638637410744319672336162335674386506428333308946295949319469411858454149237687514659834790750011620931468241442488876253181167565034409173408807165297172954558671424339350452332868700143161791081882751264777889807565539205587989749380625707631857424066573790574667405042676623384109976467976348644629528868421342819388553258855640639248717809722784887786846025109885626580182839954540534425303620462056706573381603800131752190911015447088321660322591502853538378319739428069048786420601531394461588433315808101275740623204817195632749366990834974313437514221358161546151989770215183279009114758791668743237528531208110708414918090920081689445118898324560803180922217303439065178939077709572781707441570603954251366018595538835862116032367419878201490822458057899787636848131556316276933580606389483612712554204709588297445135397928982711163448334047918699585979899765803078713017081151497401301888235326475676107478815998629848516911485238286226691842712371205313319511377803782136960530454172625653809648253354837462922037088825343358004895319549790749324917361891463541022015009117827294484065843381865916841374775671932025977360303709626101649338177934158257421133864448034822000576256918405020905589331871429220631234665087138977650945033154349477302042205743121286841700072093755884981289051783979763496351954236115126125924354660846926039959114924283420932095207683175893652793821074484861985973253087740750117221716402619156128537953831258105884324884755165018714453977577465164503785441148307211026045325519731769773020199386331800873398031436527578005324163368642229204086809323768988966303203805452161570018483025725744149266259952429920194953190330738946470491614436487902328132188069019799762575206572109612540669614805980191403663836550341745176875984668583124441964410611539210152615205546771920226626990279521501754015859389713458699825834214205887810495294584819432375143500468156425342649714853621384334185599138715754099413825020627510611425797365388055459463702827508954850704131878395716218670461152114406326028478238200009881523461869050255802750797162707420458736920002110692744675516962104839559965875428743198441200310876288407826818422155795239487520998639175840429456588060168583760412464734961488022798170267625352376353077462249363654574966681271656751689927085123390166768322678004456292742387904265898363746694633399351277307455203716191100692296876149980608476853922453819941073335151616439450805163967751544866188103408005340942598268501676226112922288323904083621004031595055702293509861319388598658213128443932215460952421231514084200118241658299417624968758150919484969390120983584522432398322965223619194417119651644266494495979915839954243403608095412803677577554241327742008122995733887022349726398814044198179737156388822818907772859037395284704611365218381329679502745149845504602608102579919559486424975822884160711088960493350147274633192278225186283878275252298228450764421635545473266750286329833865228118628058102633580107364381570843770972123104141807041815987803585836104479044271825717182490703144133798910617361811243877293012922117132942331034276615184934067800779866498707579692846057402123691085147508177700539948630139682133333255717477172106661365220385228834765611245842218350806661903858593540606665518016803012724090520290393466963710555010655501915970617136727850286177249971586855862626402016185157084946994382907690511099877721593384007464103418711319008817103515922998732424141189410387208492226935159592973301880279948885238256548450620112749291949385040969781459542484105463787969832281322976372503810099897807264978354695233423206858266024454055815987173854432112280629861014175401690825458209216491324456542492023667359210422569099754130057222796577565295882530254151527711461852856396917864284950008631895940741749519063119227849129238814337510655433604239743275870830126843856281504574717056030966127579795528737819289201686265692232359456452878388273879457078053594910345253641672217773567158305648767695596170217006952822271329011635835735210863984553577162747316750886529040455177177298267902945028377943982065668107424014858794250660420675672672417462725303450224196965463379469759754617041148491618414462339829613161090134690134412329567471718053610045794924691374236161268995577471675774891338631265940051180536619843085817293468761400529020248146790784865288188001870767977826345751065147143923888371273629399558829687060881863713342106554066560858088193421351985997251247832596659748003434650912620716290647542098883566463399751450982997041557302484519286295353409789893584355834344221108302814074801508385608195483310547953963424008467033808575666546970928972543514060378907246863088508312327672573002498344585586826202082761816228136791741354166800496536590496239208781850473180497650756121169522420692056649243303854056375625899069610541253871707864066695004199021188430203427357627709656697251308712666603896368072849856106957859962460757606996357401401070109885033218398929706889172653100248600422085231094356655975447729114812971915307547884266596171940566474766489229249154831347419281464918185386321649928500537536902010140718956018824267635451598034899557259820806844960550436039797385891586712481678165065141275789284213398969037861804871575262943886614212576026315350831788879056110347959493874033852725792508675244577661391803929347991212701010451091520908847293584931738632894199850462508009102613517755799753717785722591768770454886173503932690148665053255621582248503559719756412491056894106499166318381501655923677583575337779332163963057953630339950340854850917277619183230428223521978657881023471209338167828169392394774944898401794589002501687541186493173503782690212948015146582673967796228434751491366994229964192143100539192859247843638320417833097414879432378218899551487152862028102341780832920770965048083833952730393060792548966647248266806757488114635065985894770187950666227650846706342111189547098785743327019824693586522480845284095248909154954548181930712737613850549764252248111867316179896682008807403096081689092994314249284222406969065578799015488737530117211277344114919008330475791344436891397612475413121114433155948604873136444894155478553344462372543574524556404615147209462028567151756001354039656806008209911943436801860743626833706616470470129682563869964816208642124260375937725788181490357705135342156076575929761373671914564554296363451618096320892235065715131288400741213299660123761682602841333186421259849522429582773724580098148695113462352627866711916401732141982173763132508065629728215312173468748612877142196297707696133906019994105480465276974916655092032631920214704461997676957931568445263532027327832004897110637263118778193868558570228499680587504673792093075773675897068564195411412724129806522528201310624479186614354078392306310188531042417940295352640059466617156369588106881477539915057662865198442120413431260606565872892399816188563077461983676597683955951345475035980360003753609047711682824492445769947371294245632903093742758415481718589863152914252422287684899797515323117109470511076749591595035727241698259147906884884121695827142916513677404678493556381826552037056789020291605096731183249985918051849414578436733890800403628230252673742234162270041158056221340335108616407492798234074256886667924841405711508355240363251005523917351215423812035058818488705908610118842447933267386251290320143356896107882654395275651606191872254840631863128032526107318868009931931694850066269337504543071748426444191669357709351855367409615494141784656028080983564164892464047107651592695067971928693687388817867610159868993567199314294132864461797897683919495463989853905948114916049935300456639631884074766891494079986457579216159680216181368618500808703387972588273965434664471660752776853057705877186661751879737682602350494134641596555512446153706748371807443053162064063949493846299711236730649958644424372727403307712814537995043470053479195207147419997064167727458966669336283573948859962206435443309004400450337154691008752339457377258176078482579254635543740512819375607595752360843787525721181165051789117050416840861948026692538722857568528060720316922416492968927414340900629415886668752691040795517913252267938123425590496385264465273716558649409614477550380775590966861196866735758937606243177799392343781340545637805558133946249485988959207421199806665659747513843803690769065157395739801112350580591560415884684526201581233492397201007160146148596409969509567116063
  | 4 => 484891624510809727519433872950045082314050168946561086471696524856560968040143413847394650543546619605142974479814036995474019452238901061668273945263464514960237554551894333229283101905818631414463666015508777215765443083993283494708668679865250747858686608082773520395491450247495497132306818815342630021580124034752104236979675390326780285130365331877127813063745619829169054410456624076504856209992294418323877883510682970878487719742846970699876527895988764721155047106908161856283132458876594473640661107623422900306162738761571605103414190643913363365278763282436353616286887611303110991296128903560441181008884522333901714023808967630569232851215059367209184790987388687056860078653845982272394854219490280264403998191307862139692227790141693708858619895064499247195498302590109710634675724651259278258794116841413175953181258563163726753261394055770271456318009138202780609235183390167071782931401864481839523318923022059059427125497655604088531616272054286793153101154555995373847686180788976865114839130143132093345495965138401110015285146920868690889874449979278149968172868654785065475795537357553351816460532455832512380017873259705836725125513844700414024132670660327521162993965047985357782720635701111277105762934436558905922692593765768208224914660887234588113194718136875478269990382689492849180223970999698422414901918291347264461460828727919682551634117089239726179167628679346061241689856520669132726845521413833794672810410536395863031309480573351886310574662577410837023215150451466999777375842656453630835791561821164275731729748836174191167830543927062129868541114359419317820233809994282201290206039745021609315642720276780250289838151451804703543553988213523351487960151609983736488255638411161138509028518556204720672035735954020332755485679671979401930444231449199732068619873454486785601303121976923909489473828882132798132161275813193263974577534546472512923674914222556062044417416237426225170802491153417662265947388156754469858327643486671758580406893371510051305508499299628619629129812728201968813182640447783698349391913722272684807273522982292746234738810990800618224505478120235749382398181343658578739632111629972403728503792054749924597122874049212009105216455141808227505358854512468172351808424844015752693370297609373533579703736759899103018448278112112813461748325950575524007159031634980713688898912160771937336885721355341795701858524633459392228103596516797893260106897719724266515517362381441417208594298838181472652612219858150860365150697150928756231470687718312663850125194157781206353417031439841022228381560333944683665146261327183286491465368808615664066202532224336883457272717071281703978711556024051461230200831088375220610830761001557245835733669147550912541240203006684489388634630330523201905206722340351901101058986519091717900787306296457677576606872617563034794655303189070430087012549121974531110716383718910422806899969492659156413961322433109154095634920513902337555545194938566752239111627512057755527130163408305483223934031037007852625904101787460738085047722609629550002731365695109664885014773530579150541561893026100625377271307325273934109748878887552236543898624914839940643915592274939846650990216090225229250879442665416591397871443358293846545088304706472643404942073447709621688997974616416774775493035698143385577531106498562595653299744639204443926295234393261429632550173078262025569086284047676443874126269288380883069563221289137573187429658007692607321645892548137806317199652972736155134874758563109696078250365367234293357096684774466851264902204584788232763897494549129905273599669363832466013268553871104104081056077874768672203274689385988095220921708948766746467286957323553851581348414638990986247170727919615179596968297532411173754566667749439263402600955259351138701275822256909095771417959027801857677959776586254272876844537995710190131038859536853295852761467458763259360839200797228461460042998390765902105674745304063743804568544223802458006781677550570731099520462737770536565003823717925085794417030771732781653735699742061476288721556252612537897830891781486217562636452092895496433309125617273998591010515848065757204874243555567864668746180854101686662687687501533365045718642142545446407589529637406569110376262534563437846266207504898254646765609756048163108251793548579924108016822411783895530224879984510445669131108705671183222922753968949057992543054269700937673356206198326028664962727461310888166368178006084368394069680528283969792209363853823032985454745949152282833965471320436064145391084198801854588016357720740448870932553931666961174581896045880153083691880725323669084218751314948566678385852030509205113753367386895694864848985662388148152890020909423984724989053192428670449502539000806258217889198750839629199131611476058039965498601855274514955559666820935866342918926778644769876487514165283104369993730646606619951630959785799140180551366336671308190604089555235672799338074077819039207439192388290858446421207970877052729637926117801554378218781614054034150147391381333584480442967275354298369914830735056076316448720043520547265012560584039039704099979904708283499216995842163895712154691570787704879216745135184091601587145379158783114832266215593764127957244094616393003547382952674286189898058578157075718156976974318478811148271628629324017673029601423737341415630065329202253025404939588719381526584433740481065282628930131074023753161574760757270215465635982675991873277880579687673526263798633937905277702671618604384467715529348006634810599602574384760372953722879153001767036981928355361949253654072431778153086046795539634534586845956054947002444953891858957677345795051670837212406255201583104412796721236081925406762457321244198255920608228709878644220672999407518601813773172335233861533154742793362516601488021477057016874399318765430751474217779996831830794986322986218828493456699045570005026407242156160393336668542888863239827761153047312286699151508710431369754781878738675465797929860124045268245468047936639257658615647699234404104466671954993493745618398351481663623464882910168715239857961268363838924169535143228781864841866539937080248445081154709386883417238914748749520867111244152355238511913796256308111588828501208613184899740058908470638709663766336375259621818922558651272284738321698832147190861892368250752862866470341534388325669242444514942876704281568298466018017139924719743321879713404428206024634610848150265486605409929342392180746037793814466661886583684985151778850408641960369534482621967095027088151436134712891236222096326578163839489179828603809218009203274040703751225377366914848953394391161555474196028873918091657377353589503921961130208926367221504329435794072384680993607531952866835263329413075612023164918364844523691764829112521669428019941035465988566627784779549887288184988785817438663987996387047716239309084750033207023706246553365183333422625173076347381462551483058805822638112345124030958344317689818762230960046257486376121134736628249345342669956902502354422624464271036494440490869610557010080162768852226058615755928748765195266958258854134145740208920798053367304465955645641314394578791979949493469074587021679179327982869028451527246782909273311498337571194984686576961904401568638177517962385058969745775612971390850462593753228871667265484301558974433827183660255325859567054797970340555095151633681536424550543309217247375073615287209982740217504834844637483868008765008340451833675178661484117790400839537424374792418037992396720871454772726934288482932785398748093558232869743352266979433647000676588812409359861539220991969209257512406217980071015807056824103251465284150888738545154057464357952680412073229353424773558700054254101098865676443029706726738262393353525754383082164373743600255441361679295090756834030969970708637244657895415177320888811968380361424740325441635439939325889406720438734967869692943720979650756862874051182239449046300353728314039575183815659781686561975227784100431389794668418158932102768652476812147422021143513134144484962542650391015088184860890787701946931365581681570526990549844873971174994252747114825969145420497240281610329128689547164805494417147639280793960023655326224415312258025797955371379428698556466549182798698343037974089344318622804640818039673501716774040308641268327694284340974912966257292731136739168218189700740937525738907455201425027315940708231465726041084372641236987248836272246791443353480158643410559699927963374618133702650136506517207218016455924666011387793966820330777816508981203589021065420362855095171463081627030988264953681375838151705035975646603137359270683553340857523046965108546260170519044062425145099656709925787651276247798456880803455027474797
  | 5 => 478472502705609506343075515111471148016771409418156074529707936543746411381758010680867067092453755781340324528833427088790698109208008848543971597878010932441806280152471832442172993264744917622288616557679983390604740502252854807834477105661903451620933452826303228597509404494526483822452383690393902004798126905259197996828019690497937252805395530973137522715778909693519549473339753868444041802047376850498436462404017679698520227044545714215663944308919391834047402463149541335207143741608171029482487744737691052601380284830841208472187547326084429483323185255184826982578364536312483525177946521053790380248095849895331192586502170276945071394639940396315217603473423324114970247821633136425553425230037591926435403364300439536847172822726804089239564119069778629682121724940061527031785151389077945328164110247419094259283421697204392658915299016563573312804506876572054961493135633258494353609638451062323515059304492451059971959398408494255777559773453086989505396110410222253110639541692791669574697431122751987803210484943501303920370129125184091844544201843574847329963698294580941643689927653902289843592393772576306809130401851145604952910908100751272807587756878784754277199702241512512248666864820044352096306775048480640601570220922987224030862536311816968471274284161233972134569256319123446004303438958430451955829628463135632289604277215129640432959454800583268861714306632232893293360554880247679104380627030436517315434238160486584752947957278650216105742498609880164110626281142649071590126460166456527785276441598892017761120160699144571794836254656752914629572425913719236344616513211711748433590691316444687550183377962843404533719475234705740246115378576377291903107966557210770851462959756717849767402068941983880720123203433503466907079824255459595894168052481949694921837257954599988794034700177397958870691989263857630908263079566105678167162813137832646252152644762318702559934437816165077286615383774086448867256871100834616450487101737846517113443761290239428983365000145260835650511951005695372882964342242919881101802970858340317004510410058880977453214334357344669367965891186048923582802417378243465140103235702386864969741626182390863617976203966615507017871001409077713288788902505501886473023672153519646259983573840031227628692073802206869575866502318534727244474109278811452997658913807644505570230214801595954927633721152604668515724265993501880318248569849748913816994848555378843618092427077250003607637171196008582410157600564335438440678906525908766308266673959489015095881844624060395068356649129277253601446118072292330667381580877655573407842634726335192515111196713546615176025456807786447193999311029519215570902919056366383684124487918082801069853622680380137446557697628834166262646272759553360316022166462897392708861427472777066876618793516197910405871523072905378823003341746097069645876573432421472311608940048238564405300828547140402023491046623441848273068562796389802178302957042729904124720040018862178972335946583196273351924576989247016078913093279622902478553918763759453164258483035637726515415991938264645157421697395541229991788087614154932980839951038483367402215549639605836640041001633393631811764139355532708624588707692855274012211179675932467898217983704103575345634187709438217527714887017580675860448227420916000321264530673640772635037716353812932559906536960404617417455892368427759490404132263701329076906874473280784595471840243031775578033635233447026027973979728597989414990559608787210395671640794188031293619782357372930355464923238910102700789134289236204657748615374588176120518556270340505420014330270045301732417517595479065795644692873545113193410979612321974548221848097903356787431751052137883166457604133597688808471976700718618509156529512032075310393208255965072070029309888377536272035574812722696544583899083931509959836458548132290326243173618477918074957215274836026691902332884178123709395005404700839820735146019245543631724387562824940046339812173237124354651556378633556418417384530832704113024902476179818214756776913013319450564345352384405359205991487415987009890647171582360050463801722672310264031248277775309708806843451847980441407731648578266848018308213974993757232358195671458460600571252527482097285916890477196105831134389735705395015623847612955583920920463723105248705287895272131006315121855993235011343336896692247895871791470438903075015261736146689643826482993669209287812162737388822589021332930049623364748010304917255348550870621501407871293385804272501632351845566929065672160865316942940020246050262312525971597836815031772696449049148583048466484712068854836999774768029833499204036974803712684372437361428832091557867752146083779885025976372554209207162660602690105316224425523008610620481206920800621838911038998753981339341118263072410365273004566611171879504399876894765470801203519794959683079442942136330251685186495246967702204836311014685199780503505006011568059349973346668614188365618337240549050360440287356867215238074222411020082604017453312939808900921292653021032878784863105626075876574606454660286284188513994983846279288454695531577739160292172091206675500141886067210036899206397341290955744201217850353111469621030570657497128921153782595239468009562038518434898636432659027937512335583582857773470129942303912365706700841344107131138439575139824853792155422979763734659948491964137649323636404407946696635588304973978686934719336225744921796339279407570091142936253724900816410347297477213532593374586363776848055031551550292596804272002622200644205343632881445961831741552169865681008898122086959344255549712676207594748802018414105261485196915043173268153396696793876036920994852302620862962859140560643373492148737010861342897080108968819371946637505416205400738908149828144771718277201483865883048529525340375881504670803607916581911782761001001147189250544623709630828045132466221423985767393686796597820747249391688345189841231081478261122644151467254799869259285672571766307790546692971465174369316051641847216008272135097804622601480335136681376217652003311641063681011866107086965470490765490943288304901225261957799790135504412428874796391617062299105933012132894554559585605163508677944243097540689473955619335178493205947897537420470686587853320695373261914141274738936711881257067374282028628831968741723472865057597764081746227016571525584775435931012879767822169070931419276608046505005784805669201338378149445655211173206633320551321205094275978182072921215306795677157332841054414372933001864207692671429756051798589412228605976144025214295259529552393781564334035651912472291352401247580353245977552051377196532812567032898853387112321070259413317307108686521121420920665252700689881577156619890373677225581450425337135684867430385465550949085435967709659764571874004121873242906812702394226816021678076370897876848497825554688173484517090790308841344058797441667301231626749326225359198360420493731240777828673892420013046990253872417563674738262637486342316085961993246010649814274190875198235745069815434964996504154210232723398190264810752351386266682325056564018991453451421569985699514500594367882066645516055556603993384014083256455373858408808163513577556728534746543446406940614070343544480100595533711245559785533275245148805675835102670687724574961020298155536306912524161272522325504939630602836286191640720155225716443362012230787555432127347687782500749754996300153375635500650311036112259720002730957603641846719963351767528508261957734229037522310885786522791317102854413572893505182087322548864452770494559888307166279172075849640298336305735599724715322132748336884057775498381160867005718930710001168431469287861277472700086916335800000434323779220588937935499325092851233176399220507293687995673196486649916682525649176482536145930228337889930150540949775987471837155321605901588231238184930493305458011839014139796865134323849837255409366840606414302157250731304481627237371863852606597529062660468028982693899910442180405811794623646804170300721086148636293108080631942802129392023419384579317618586796913706120554787244643381368988168671204790922680474997702289187474608633592396681432473987321749477477034661246456700396100481800139399676271144076364817610139467563710924376990150785134403157171241391097960563044532345858832446037037983109989844715337464922776210425899972164914601984856072050256138150065336964211119713294194683879340396234799429185434527412610454653863683486612778790318148741431996711370540401241106518869468678984633214060892137773517300370194309250244925013115364201197895397204211897417971737378069422181544665632370257801901179311447778626002435434232787547552112113190848621045425831589022417759632425010124425996
  | 6 => 472164274692727323789621766273372927488604451927696933020190162342756769593133557261295940183322568379540306703893066157623479157393881485387226374665935720609320754689121257922143431376652474515107656942852196465421624627560071026572448405241091863700715461476040705505930717403244054383166884346179930855442503739502089465765012120921667905521926073826811258514530538448474938523692245774726209932774125931317617055642554400703579742788672197521217039394891074000809247300279253379409407857983714373526072044368598111361544046551988019118618041101751450363918010957928392436238884078459373543314821818137347697583661389058704936028423802493447247097282136913437210691556118270747707551323391745076919100181302365728683133917963162443339010732467932874610047277016019075280466871116254244001068918352037235086537282970350851971772663418311471385381320586277250738947242733405940090828238637097952663593375555179750338399103446600527625988196773931437030200831282750899335462532863662970077702831352664580396136691427690265306876400742320849811624178618767185579517410634933636201256149793227733311494298905097069953390709461277699986241842563603503545340099745974275313115351813896335481956948515023535258683648772697466229376034601150379612391384433195068481005789976899479865004515443285763118791058759513172346233100004001982708833955113891388493521051132643886327108732956054506970184665664493541407024397947451290987795927145554685642199287430651706467832067038936218050711487335402647166165589307322747909782886226573595198939753509943756825404746525237077443679846215334761602800416997409529677971584104147669249643402717000490171583304930479302107273009053708195874720896327935473124384586101430785003217488043076908180892422234789980630996525804262907288558797297037331727101335740639650366167160709295960023318779940706045715452216575183343676900334812823105176294246436028539280986588853712404466852894449337782207935262233737983959022319401528941703340756400835644078741950228965095733919418009774825004914327184679397427980713535068321111045915840526220878747810488932670100808691782040208301635116623953373124819335874942424838949969474679740785457921596241454426615624691257475720772439637132407896832556234617093743263215385810940567360155920996172921884461926422338555344925989478412609785251101553037100108235189113248845545192848847576526713199326861833462976286958058400497024555313544665286736685526375429716857832160091760100939121313028553767192069633797631865717834571861790699690708566787462779828392034815086037783748998695326938046194310971357264789817035752375605070105389603044980246259537256927051524229069640830383958260644776349256364443676146726841613210679289536719727748679754646544244776386424338190116876678112555914492216412292764273630972368002580210054821765565145299552313202782650378127704886147863157198082383418178704952005907016660130582897355365765323585199828204432363181888637573437491332932620055050815135718913363812282116062574772790639390484206314063908136574503523076251442791340157786965045710252410590178036126808373178183543575806762708615905663910084725236556888425742252145704518434520342254972776410870876871933699897383603938086356323531560032524030350823814938233570622268181198881043448518473638988411731931953207584907361213666423450709059778081228180599833392991077414951161702342366484252207388906988256229756781405180998693018247023948766102334605063483661403018249382183519069504288530029019135844255175846340578384718038124568239096031277901030129512944892929515787095902256606705595895138916680056362884216274504198077476344930791474011435464157952840908065988453505726145140308330017398663906563631463562243476418335375661761471161259542348399199442610065305692398640446723285224914088918403723789678367987700243281894700950820076620244884576051706239199720381380835616844630181214318290783140639351556908494550484308434495340762798111437849344746580486761037843121183498253781394242300732468429450418766503523927287084572490275539878116525168721026547293288999693653531104840443499503027179638829032271902580542554085017251729191554296791853139694719451227361788381180649825180046325199909087591996880089408606089853755073058556379031697740399566312015021364412611891309855592916718197202707781416681044629188642588612676027816290058489708731339631377150443703438676792233327530648914792585615875858981705968140187430251001024447033724441873854594212624385440871397195909050667187921716849491153096161375366761546107539695672283774847522734703789094014052069941589116904172760109797351632724987510980164541443782125054882233590290157874167271407607778949504400382915399824039691547251756356575802192312643387206529205736054704186070994460121368093047655668032105132048966084332061840452781484539170425780389817130054963349443608997673655344604302839302590584535819520479223723606417094098614885057605958406089789454298120055018622836146007909456078413146851560488381004374385784472056889130404360427822141467566226614084259713392043767196013652820097830126040191291273401455147119763175591405357810175430445059886866020642954973122416634017755829564045089151804551281821180949094031020939970581159288651045190542341008671648223475448583445076979668945726013271040014039291434233257574296797653372357236077762710833897586361978297906889286025776642099960250369322027942399651055826018931015588468410416843384840152708167980162020315652763101350838371901865615095596842381112176625681949193191489278737724054109580117901345881253598424299524195552602624074555595209385516925410785238738025267363747789092902134811776281690719813173164733542543354745855836911233819440050737848226700856898124925449960552510496547307483778863135066421994848682464000122616973344397502755265880298626182835429215108840525397419597616002154694841125653789114244097894885954682872562559712866463072195501367400796111288169037027881808676350712871455721268632150137772381821532769076692776967995553421795178459060587301289258932726102863975523902325840308184555384604180490313335524118713716519649015719627957406950322901324352293842075545904220304951781949887684109692494275653391528828005287094886741961754878984907366089784852744764045658051839392015319103762543087907993437698999114852782477515908972431272941852506857673053160217359851069045124132531665089474692327227736078187003549503009196628861245227909027249399934184583361085882411235385157844357733637055516183458591830369341184206578026506246560444755884482402851573752575813033834002633113372793517062485169930922687167970580192881552460895707312029546876979981739148761714959915739761169771758282660582705725100632714422652642622379344971418624147408747591101848037850761935398989268118368604799632642901250497184753910025301226428466215522259940562567937277479269796108498165402897787165119037486756636776509186822251045539073539619457719175103318483243011839010776062493875359073589385531783032573461748145169345462330082167487322776420764964506608283526840964521112477472640383447976289752223495397020306125198367305482060182748407112516793454419150330790151428787803519441396437703928123789199509330595806568377870156130353605147474448051115460517412098781129766772646635490703670642955900599972363152499109044811198567489396827200579805451535465104960578118973676246038393177774002851390175391164985339155740959713534070472034361221398201446682069902559570533263397149807097098354581035878758569075407723858807372400539065652045638923639342456436285090367483471564782152424464424790873162041520493328084844571409773328924888526298142677101777674642888083313999518430749782499932762145624275708131452268879001353383427165520420194869181957666150086320891849207754228477357779246914348675543955212777245480715723939506826066289076004254661529981959359077179764166302608726747359663859988882731038197759193509773185125211748664461666214453404446690736519652270702538766030482528487601289513085739322975192598790749669566373345156718236679433080166718911168819216330508445564775979896922643895433364835882758395585495329215518771052714484751545656647815779868860562164272558049838747060978760623826057891604487654021589076320626288237561752205192542788799542434324871413721353860156217085700157768415819441404507607570298864826034609630096168201432946729924209763887340708196303568166713471415326880270969457329076083158124450665456558901733465331223385311997398479597127866808585084293922582095466414929837131011259022808241331802798133994019005774971287505813269436681385853350790403773484753786258634648562874439964103547540735590984303794774128907121014014360429793462984853979585557947787880638559260555733039735
  | 7 => 465960760632346405779233590959424149278605030991754071542301757039373119117630240154433154708914602377467449138863268082008879296591291875947477325590729597002199593032079893260772812883169977463494692539679872346422008931285393873527062381001622134585187097715037120856345953655296247599910093455929786118060117409715491197738013792844970187757477995016491416347378598077792621703740851819780560510477021752091316371088468777613221099453991538555010988780657230454271831768442781724862152121138246418008304167253286902861814397205337177489646040656578374414713478922021660302559312952434059569887686373131685202751706873050557907070400951210345176398320797049212186722656404959544016787533726611559625347311537656214401031346526933674706351476514710316422303571755819610571829131071664740524678050207639202208319676985993871094704655897903852378980092521333878820409748161084089161716469411556948222439479092429150812578776561997495274272096332620246896509874461108114736203482417145604301324568989550684654722092951073581617761448160231210589909881596847942741587255179994925781600105524052069983603127510612668531357063868438095311783073045845606149447507039439758529493225390547749087538507250398229329359520523806485342060737678797922033328223521427184428100828922046821324816327160443946658438937877233014079950031517786678595909373414167552633554086590624853595785974250607610127795706641487189205235403510404675886660843665820422081651940581475848833474930359112430500008596186776565606819767406000383875145959372174923660357144457058253649331761867873218003724651609714014102642132861668351985191097759025044102524253668443050051328885024706093254302050431829777819275363340093918906429275136088908016652380080133075254971097218285784369147985789610396213600147214040599177357457357466001766038951520266390893525635108085654976555102257947629275293859320308087627298035765517108729549082566771960742752875709154477259424592632166718701243901678248327498610405683259932867468564508566633576644538324433784285322636136588203708667763481068101877315214068144313139658908907686874989272836343902712939180774659657980752982093115699660668562070793473818360463337904188153031909498985046650337372840713800853720828785044776292118331479319954750158423505965492077679577710260058534952671059783926129413330928995242487343109068456609167908226969805399301635336610904836045350508226006100944338317111558518022023103609467247704648069021355467490552113392326220792242569925692729549251483482890498676106270662610747189037763419521428303769907589839902186058876452481741356863004903997717740434494844023564524795107989088390141251235703363899704745306290134774461386841208914575556979535433302235936055450667844879428056343673707257729457879727294972099832293529960640817933855896716789962317294096986624734130344628155244940156485408577591891621929655432715450146459224503414046646933756585477420930336037527520256945240149272164576220784286964449659416528209371055343209069344777541671230159744529052506023126675169152390681721513421535631102894170820670855124468293615183377804381451369156633058827693615420103168447990379610578780006175808968162045888435999819080999909359003709744295885337031996966202276327522148768931115079014096851079200251132742887665589732161457839156561270835257632467341800165361167005766838394621994649889385527558730723368195494881843421038332729553697707862910347499366914261892104175554427031147506013468773958634439497904145070317363161631608232517011643443493739133604501604298771001371437491925021214572540162368044570097869541826464633098069154135584536396656809256226845534466313407074872996861097725697721862319519715519065562953778071033169251052875916682967702738971603855019688905291285465347179785451480696128083647858489414946554355289826870917747487825592227412923331727556662502683095181828818068908570741186727158961839936381276256575835648152135612020316466856784194110358927093687627157577769932240729731677239969356414038363073213854713517648787141138154030893541186343905177068969674718620687454422040144338455094636436931742289563791132527978697643360248212121201483031939620729665574029208990767795059856604491414316556290939924585259445768764230088759436797192170018003605316618623153222410015636892096281187728507159182774300761916308826611761190175949062848601874371252362839877210753140928997773196484543205093480169943202377649482531625938935480193517738675937437207346381162865162670688326947790834929372263454193772708449762613442250574198968358784449369076603212442462751237040777664054487052415574734836576841053829191942742680806062826502193218471079352256672913564771140109534950922038941659330114874583339562323328125885806481327168598521534231812473149900348349456820525459536446358713994024607427794638799134399173905700076068585783406959275107688764584830583183760815043101763992661912956513583946993687305534182065723527152944513579922185291891221234989697823559612477377763765273560309287962333271985936953528036917808736813268543233896318579411473734755657993826087282564554716188556354509396919446601963825199779918302893671898275807644054261355387895096284626994744054507621819811324762096805297992238805481272571822557131020963211620452884956775787484413417282891296012479464560373265808751740802105858616887350049600831193368348845925563267695203309067212884808983041471561637636265397461089788275570139610126257899295838646027784848830931314781472711018166887327983660405596539596874531883050978599816323471725493278423330829269863048133056075092113626123637545775268443238151004581236856949200041743883132827045230909108034668628561618252374161204857453000528544697003087794337380437698026107557274905911414069329263342122793420854239405948309479423176342880605032166261232893732037966542765823632251487228283721956978918166688274462696755678448211814513218820285619684905720045290498665100118203347920970587814915070990007316171154287662913452071458701579219046726462481596575185860852221197557388189606751778182598476200455013285382550703129241632068769351715743211643622066792457051459094035840252682093760935490435662907779939075603235632500270662642583787305491011911771627561399884006016774571901957883466222288744820844004259518506578846521491596717339592770176431774924838244315879651371255542235339700885244474656243045429145122270720704107167265728292904342336726723641249034999149878294420210759062705068631211187342300567770099386056891155076159964819582483641542181132944728350363447527216913126857517768769453531302541503717967446045614121959086220976175223793454839195007838447874434383777920973587487868034738337158670969388647648329740915350267679069183766581023920326026046535292506819177771859881463099978528042704630873755910337517501023878881584686919498414223130491925169605609009138484960082658858763637638742695888601665375863359206389121747349150693082552786618560344603412837616765213504513654784607463475644165598358700900233371330734971450709568861507479356295807452310534258805482623174254837244730372238394636573616507913911276368008076155293587713747749188663676782050912950952265344124189302717920877911809146782599684738970865478480143052424119488740715065731219463828416047661393028285145917394802828358144707461425784738909665981351521923766011177537850132755904737033152465267634061069574615553132743538458864857616986732038319314854544365468104399875453158533823064005531105425601988841684070149007082110876014529565140390050005782126715241715652884196479808171191362665976282155305930722797573149061872260367392546485067097927492382435355933891452658250259046771835300009417599337025836500860720902715943494840729778253164220998848489063616749823875831961338535691848281724821642959155570505193882751609198345580065234665863219971662596834212167725167455535399187124467651879543912572234146015562578034045881046945893525479771344908748487691215975830904966434878609813099023555895121560355058048165780175140837170301408247140966713917886101976533824962426454372392975410583326279888409490542832036250895124537259566474359886472822997566527266373517011001927336811247125818301168487988221659947931896029424644661497101333035867544383895096883189962978390364997595958424767017467602242123064494521253556948906205504874410979402843502891726150543134150752715926041985782300646600772781502766397405359150952035313417415609920180435387348019563022111268043412020976096146543700527020470394811928856785524068069106172194116654680100293542668104674255866480995535671725694479278699260496872944265018022856492824457197093490375223307637186503464158434814066306316410525025601813205909543971088409102362114189095998087011252966
  | 8 => 459856638995735892602199040391270391178635909636589194345215402767702874932834434236005465426887432846223388563312191206320837461240571216405702419884238456565914133257033641865502969808025696095800871577419956796599399781023821541703838047197132838667119169782301890483368813229393670783536585235919685890424381032610760366232259256765580987462779861446914188937079074464782400385234711040184477146673522674067212283936118968421660051804789095970567922486601297960049014287377619352881238904485842064561571621922679090378051415447892651208118763865534383658332370476737689154207325649714897543264568027276526901523729385659568065964393629099904131818560973010568798647153430468636680439546484787941703021599724794867275834683733210121608139050755900753343180598570820707171391102794115977657894873676274492101901397841911821540816597942075319473313821088954157619298395119573692421641106602687817065735644013782756288035193705667908892122285482229338102730757649849862954941806656660476905783772219454324289822578753835258446175091322609404803515772451151779469025273393033382079704462216252701059109352673513647255350918396695656127130359703315611012683233579052929199925018280233666942549895236290919817600177917040492638318041662018102837884995167942110525040294071089863257811539780196372277684662945513972652161926723282792267082915975933676547029225535397310299163874945238567141048651466437931159378711873298112829895017335711119560846548521185257716360061054189601660807723778678458035720810463526812587407088923807363999550768727030720661233857439344878618346357603524701461990001331570710731597230467689528530853711918907491919114590338635178291803833491316316810655558246885466784742877940453988994609078454356643709148021982242116285322863580379866386336781271254039908102266327533852373537386946405282667541607914265726088745286510512050561234729913488157853777517028107373412464609042260819333098180226047639589386716697881126944047361851534704722185268596575086124466821687018964756503031071889932462609373816501292503822710489839831302677051572991484864989272253588863532107203362930594317554566025651308819703618199568124523179418884159253928659648913747676918050257830268211615293182672642468038007248128362033037786400593376997704608313332500502812280968554044034811734498356464342826711804657393025161109056995057044542470965270662828637999948947169275667350388108913077862956882165824437475110023711426544625920373510722093646883543521255159489858487879732008268682927519521654574533909750642088210692043694250223395320701718776058336273625320686565467193860258135916901342190364087139188068015290520999852494106166292421153240098030837178765001813884407153780367745575064908855125823562593481354678590932103397727673649774620710025044495567306983344120532400112905308152930136517762526250200325413019600647159139475860393446227394859916701932326086384854908317753978674397148157825528443362078478300027520018983016468650396045022542791079713284804761310482521313691919123957933717342560997274055389369116973246056569521475611866657796969259290963430656515014403773472082986068898728005369149543103008393075068382978122136276412098989881103158625120065077678862241938663535064753703427993085440372272747129754692817001244956893213599448797888231578759909293440398743665784422330229007860997680777889526289707584630730774265528950243488857207027209676215310168477654208762243046834146475528272341760018324431355607625817697104386007332762600066764320774898030028458113888210273087778601539403784110477568300562834006325609240580707089233694323841758263518078675065291209840822180821578667026721291743209533118070730964797930538314319137416418381950817552275045033190987999178207119192710325083684190953522141572916595232607102032680245741847192519522214626481955758607330015342861326576674808355625282127085287547636766998277310159201022665332979929907426047060823746408674354813333340629659034686879634182667303931999585047743536320975840800068562603939467717681092803555174460706151817066396385904699071186050683916180659411279000746989380499039083143458154740980026931702605369765459287840456891837391125621913836304405084594997350226580786521799230852231064105705330699026789413115109863384530061503962986311395229162881078247287563768761169178494017737489655611556294960032026045381807420084134797116609572922799149093316967782315138176003757131569238909520257673901808537221254146042037377623474120902677798854656242506931443880569122459936868829499487819599109767475473001851527487956883432848584628980730912227564537871264048707334468975925451116409306139063456152903446291210902401410719921928743444200263141733339547775417561852583908560543001516144389110510026223126427424227388016163288860340898640750633036708526757856558632255437117908118280204260127063468460239288451648915128292131436433039918861562363535812614190324128652745900430873293405396084658045340008468859970153928580988550212277130953139576461730732396679142002670942046880405072798697135342387727124918849599198699013164684376830181111091414620976848382155030115401432821506779633802550033534977603189850159554770829960040889584528030590836901346207459425792407238447229029139133875913071923039835176316850370769557853707165680826652616611141542447600798958896946900298932697409103642798159296040852285072880001656532370202105925489146981566366623108511316843979983542042718351900959109287503414603652541375211937546483567669627563586288319746990055156978329699219272393323619779844412856215668192545337977029161115019751790795684484353484791876528947655208826638899949711627606650244175585548750343712247997585758397834419815248262628785116576825335005669758210096416009980757068193686320253388106665298527174278250767289290909297008573926445739038903598062281451586249871721915259739260217445125907920813146672497839879012291900489083834297980567775120430721670334610180702493630076647443018835989437232965184489746044663518105606234590181789366494009895359574615210895986591021817464737693294573708149259440259025972361118551166658976757843381218832399455518660641147716361489992642274449219776240123607597209482746390847228835107153235811226621918883385244620146975639075474906595979462340192918343208196091733018029023657599838157237087918318598301806777804367345195403752160610519664011495255106021212819626472016257817310048914564951112925638928403263297350472454743217910985754631648431942415737355968981005182490133427159609492168592588849285264783015526928409845629459618374897537261198130241274793389808649453382653231676381263544764416686764389759020158399806138363777746507749846476411436252823206443907490688601808582025554103557734248410640843158416706236079247741741476437943081659780806489040794149935575878358373245743856124031017652389072660713022021565047268236041461789675699815759811942111574244652164963372924578936463121686732779870780377430626841050126810790180571744910017136944458573264537470882883566519513371361462205675408173318233508571840494968119330889939429590393068485824052678771377616907026760643962334427449510003419520674050474820687893276433270249334834722355489208113963282238294795692730992465866279056306718172219565283686753480356069099380869252178387163098211354320225415980569596181108465504754654094843175421155233706970215838217152732294981691959517046392019629322567156094340020246774709435726147118490622275569666031861559889521664010815062168640387372676876548190165089253125364065399621870506917254617246363946160448159180981092640798233079939173665481976272561924611954899914857420200526579475310570503036701922162720731593063838329402878348860686927220338479810996845935887031908497339468288294076066716629970540798063333490953978852888478252619581493084176311131177798427504363518677070860431766464648263989511108561830384381452104140453655377037994327449856811563930908336541317817334258770390780062285171260675520307994649314959953660278775807980816539902464860965203894442009403864392988161143194980325302694176419551267169779642423942140848913046701078106601614708265770449638476518698376103437467443285679308629814301518746320930656385548677689301162775804605151575676481831293724592761746753454397736942507839319353595474856179055061579105676906413683127276739731543095236455807927710470015411939751741657224083320870494797140285559834208465785916729125875461281744880301071242324209452541066957619498708645306739546978433990810136710777576991475068640400898813111687338006883118644029415783861618723244145309693074636615001493120541441314594350676828571158500621784392506555267444732990167114697894273098633345171109985357080638487191917121476722641247010738069520107579
  | 9 => 453847330440809472967574052381678215811776413026408294167835508342931811029900772560502107255929700505630923405907996707585739041300971488127651877052585094373793394630722621700789535005872204144797312256298289530555534926470439162209065240093218287467185684773812578551993583320466498887108326283981021579843482783057539685735948844631283459936133566506898939904818738541374456085997472067263610319202301839334974744325163475231745694970956013758290930716202527356968694168900024396492014063435811922362772879735766752965981123519111606105940820608987840142247186928199249868324601378292346086376852548300921156065643716505014503662024576819638714049936377387058206222158337738158543173964475138522722038082835067446626999862953102372627223357879288145661314858087848026266250414073811218475508216257244607261503352096902842782231690167508623031833834966820105897271015027355772865701966612670455918332620229882410444285948195959132981138300125702129153075084336723795940586751517021681375191848310621821893655566205984050149038281578129987990397832164238633800525509320312300844552055640036112015172765932457745763591213791005981177630777100518080154806398668133961519276238105745175583141065385698251425991882005534114109307513941598909068371621434858305928552441980031817260237428684084720406230821478131399996143397010629986750758510150986141357122301621700369684481222848322234902596674707250991161388560312547727026363254863224318674450557683847312634766670175241262402342843109123613341586052807183661818172788879598034398325400264026192151128639612281332808019066141869720172193067315120566663429597379044281623281667092292131015102522677246237187803340201300026697699787063072796984273676056527714189908130381985018431160553719578994043316841578304163870354015678468238815183330337607781994926859726410931162919663673482413207584228343980031224593438668910900891291433612284155787502297048186900278337646240041531096551793745831957361017173889054337949103496565906671981053602185639980071060179541394671195580934189340667440925767559239435908388588557699973218110048955873851676989107946022777750850177828188495258941954627766796404935639966186464476165618802551696337851656522484761317603582833282350664695165128591515708914577313395060657546945300428064097884304292738179291214204318136632168411903069299885457043791082413648043678307794013743428698761773623689594409469238253278556240301953869743334942307315224726266198070951038771819561728471153575146752438256831934622834484708827645766836641441605415498952881195153395535012970806098367358323153722740490738499820163917564110441077087856207720625010472051846260542926705663220695576239109489947800224677346214168654408941050770802022934619695267527590543059718897707649228850137345644698448575309056846741332609169268850203448040248881291992945449930252864961569285748774614367897004598623329849574591402876323564820008149429769695920188483921056061661929590581200085306053750219327595946388457769662234447351090050247393472591527498605266913161799880675352604244609500479197588981668675413821789104995836536131079022730380518398959398970020574266205392241206056705486002981875503870960478632362289868262696560374781453901105203014463426821963729679553900693091863158506130994169046928542829412530728881359329228189895712302430139222044296301862618562330607803003734399084796983516298958250985144998931859222391206844611144132233590007359609065123402715681337739573040509095269685041366598208775315114033211897697082090365163002985260706850591852325363472511792806391881465230236016265135084266486692586430037474359835712065859532108110824547613572869833169827866832545735505039128030170477092414349335201824766977086559373182333781107624984450901244457992135498108203058179794358383850621671246077307060365603575622667917781962887607220741593600788876329994478723200166251518453849046721373520770308885090475615108007872490817362528625208124118275735424302327287037875191355010413034424790985661149214725531827217018947013499680882322475556546352338306205039341098968444022367066839344603487976253339670208757376667816918311099164708492359515457251756154342018502295134678141851178080334466503459293386826161803919123019460566763121998070797259026525548104672284642424132073680887850841798950516572471092093362229849421616473689566756666856976641575975206315698309560724323519067008394378644716118254144019096972803453025767606043166034975127137909305997592562805536982539535747069099833636435874997391565119476090332383210324610294184405610253910657142933868716424598691849494366117353511447633018348890805937651027984323928203603188372988685778998722893542389861542702615404715463514046341499257351602764768542749682306997610621052227134556975037850492147349764415176895861424746441452811809563972401956716063208478000349827910717384275925411440264458542197223020665502949598880706869878510390816106469500237796419789181144281143517353035547810302950565445627086397955003733320631830840803247135194170373368107329671764573772974699636500299100160031162670805183866450973066410956438131087722162115265890105684663632847449704330351255110662530864441358595769953551652413881778541528651429620591037285920490015376466970956198977767588545247431232395818517462741823582747944157316803835731856292257695123854425897419842725965238029607758948226566931431515528727356374056792743637994684546919687080713858911169437839494853381707183548801781758809532523645842619189017865069657199903773766357141046337841775497446406510612632639143396713932369596131604062738164900487744064921144395149376264446952184021119830868881446375344347285704076925326917470407275596855176031343287410259673267661807039930081198568229413119078242124239708491564023188875066310212791256607636070405976169074893112859701462441401893162311063593406432857507848943911395927580101759240845471045662372994126164376945427173825706682413476570808605363376446117625995592766675039190736545181355839363355346732497517086972642362397457568345184860698122015244746132404511906386059154446386928565828155104605390030055000564833216534442785348117697818015110795101261674556648112813860055792041357626193336355367173977769817106882823243387765399050791928870778824886138417281573739323448130023895177251299668072504893455021070861208206768807826010483002576986641914360701082019956013394465224276001917356809516927521869467651330991526960956744555452627022685311639262719494427572348135305196240941508735024358415896045862974396000570138838265728439110397579492830027449793418573618489086394659792094624820566311534127032196359616427342661864643245056561005598782594815265810835322028782139300160748236678523895535198084352809255012421002346771192971681325092183405054404266572697323854921477162739955916114084882107468084772898060622521379402563807143745636828985581286454972541829477483770989699328689604224346648806467781861680968518580770175714026833381638398521413094941945152569084479709384702750214266970066497179405633339570104109758167094411070599121336573092178641064731990213538853653663841459331513424255721236523278165031989237577615656496632391540140747796429661174152750918785352214387449740265774830075538979039807437356317341369273228007018526003857744919239878541994623954070282148597094639257987969487521451988369819541870758016506311399169075120279173346793830945425528710272898682793823692162187314738140482696719356438143230871653125236756815208589870361847914728001355481966091518837082647171441366938084275689094919179510416758459200425885492055717468024700195954332561630866172430102566212505497899497523563502935640468637291813957185727783577427453928237697289187398755020341026492655711496149692047201463975618345081326568286352163377978838253133309854703548230013022594970636353129524737539415750541720265246810865423092524871074266437719682488312771257372642039026960885367927088281213804120306267729597583918675409371535306849918197488376177532018796677602780117015041787728627556956224424781121831865175461167698486403383065182108399718081934992301406235715625446405189484168601128101652709093555100721837364628518046861885599135453431760256238084531840120948930237693112602944576142539615740605967072365482822527621267192776424627609686994418758286616067056374666879718989279496136568015116324712721106367321890679885192755761873363953349728228636047008325996221577015372664408250584039033451492656336268565044808634977171554930550085477146514601987352960508180820837360112793548722151408679581952523090139888351409732179683785188649231251055864414537161764035883612851685913299342737364793108493847051584033453953173885227073503954228056540330473347094898617787544873180907
  | 10 => 447928866541018184707228189176298643611643907850221577240427111403860136324634403157383391164036856715277320881743165762279116090051988833702415739908737625698148159445314809264228714909746356436915246489197601385626345730929160580256783634151847381513441306685802414508476207663866334719387454591765050145657479148809833971917089782281843979397959271803944645678365071211156406266729067059394676425343916055435106431983800854124515677623231746028183725721526070533372401538289290624666740824098404116968672309346358326143478318777642550605943746555823677550782576417101402783002705882479643918433686704772775767288924255373456275519183851392631624858959529235476376961817398472305770177140950578484372233612244316229982182749426298791976286258509382827382626685431170289059516045755913864847014004850548625649337289597565671794845453487682835576514062837901386437708574170402411929724885656261234638427859564966163457660986553124983117254904480454130156594035813842077412739251706811205022552662134572348265167717510078051930100375941957709579724005709692685974818721733510402254133627246605648784559618854956890752974930888659826382624554391472370080772862959929792281781160556256391114075340500542758039725045034487574775138292082985683471374665928766701215889330954506273570754356089280186507422782954570538364754168542870309524971543179876239289032692451661894471579979769801954276893693010323275099256486919595972942102984736562474070441607632311420261415882933857398824475471379807431770259633297996314028585179136099136623481238609070456037022523458378523572604765763498892020891567831268612789183461485043175215153506327776735341845028738274173466287664446583689319410936753116513035764325566407262036207137711736952693491449486607652391584596288690035958340642297943072144472476815378063897140237179942385336567891629579348186123225552206044839797280894541080405365216791048435333530572181798538885718698280577816476445116779094085113677819748850231259952688514133508470214605366235016113599183060687993347037060549970093185076001320760597911359159583571212085240591805757005027881673187721193798488888477235029265755508289642425280939932904810374659760217052899137718935428105031535041177564749843072146865845669513971984081341612765979612936406869254117014782740184412078297620141680880554282056840200278165842637356986779820251309246784469761778575611327117719174177885508457137226278260647714647607083617661689677759420294700908041149117343995688346252773923069383213795701963645884100701632352949737461034548892206811183570189840936987670714791118485738748914795069189345428591467501757747510217854565529477286502228308897762818752392768945210709230599773280609815148262975479309728507232021593886054665928351326728616711579027626216841188066612532314935195153418094769690467852097899224160630390527392266082518446105001542389563884576919726424012517201327230896423219719593537379242032549001134147218081850111399194337302330267722317385589453594923691707989485405631603868782998783519895309937170573094962636197001389895756739960002491158772794384966677863117033075787719537900686587555802317820138781934582912759760882384070421659641032546820003324370731592583538428163307690442077543306260639462256996343910493793059440378397223568504665935140874640801463666597974696351503336955563893671120054237561206082915213111126288448382259048891961987612570910823852624473360094775632153100418108722544646691708510574792844391674220184355634193962687683102351076981001225981175752300182980257049668377115499901836232443285175225551446744588841045278904185512285256673182414146572121495601140097180378412087188293109234858678827077234413682654612924650594172895962045357192882225833091494986512769861745589097203095388394702835663471123243448565864153247079321411996210925663673444556601712099730161530311001393839505809015451971858978689096117408384734457732898031421741189135246731449081943424353617678039386661651705283488977234984333412529601203418838935884469742071872330009234660745210911107827875169578763545634357599871577877304620604120465388367371448183183436396894097838594116883171210387469658954278821218373233021117278119021988920179814997059181989745659557464508600438563359982993217206813238509739020277088526005780762954700031686998206500960174362274065514141205631363327335836466396305064073449631999365860719375603012761332398375766659353701740348842622727004910893452059338118589767587064115649158790226362475620844724687792207171956027576883017852837244819156542170279900252598428558698240706251211327230288125123210223701794663678529961674719262747796232644111934400042392949153653168123084359015429653597074617289856443212532854372025312384586650406465173797988871129036944554783511097205835346586728833839259430693823619426274851798964783389515173213998976620295985507527647242075013839235377013676072151502121601063598049089039395388467746521019084154138461880678120388902546110880206968230922045618064768877348464290552343631548613885482967688341683276750055320603780423386430590036900764306820048702493238434947985707259539070884411730706288556150956916519610506717507944500000510313498511858574673673543751826055494493023112259703403241922762579777108043807215218703902467130062498201504917522954838798128315980972465338208879606544771034771322702484720176637923518442944224898610133134248899483292951567517324947080836432027328197784132436652468655986860782285833015246320241966719773525714203030276603855668054279633438785258475561512716894143059324427781375349509616177291725025262667639274934811249793626383974753831971731388211308776893417672365074006761640655091706074391190311133118345840892249437547608836450108890982604053947099587018099639016370012481504876604454805123422733215163938956784125224349612445605223343333988263544538436635359919523022762197179205777491162508688621373141730363950047559405506898753277517636246574083518550166956703441783355348568966842729119575749310314310304984592665027524150316973556374130880107346800070004114173507698335673968804794068920566517985259401594776191631434575494223637595140462731303529032699364598519772403957567571331416388350976851975846012724668055080171726211377691613538347657514071458306946245662695589108136456311695671072894369042091924260871617201003075637966259747888380606955609954471948807345323057627058886178706925250641435158200494245018612332708289444630346250010544105421729882019781218482283754337571171709716454295647475057863317517713814978047536676053412694423098741410562807322535268137081565938213788938742684462836341252655041385879080449514303592477063650677621743078781846065274714755539172185291502070276779914875538568658074849266739936548929642096129067342257946066772737616429440391947121541151205073497040636551280763218815481827774834241436362585908920042838783913872800404276719963975957051931334139121440836432319288880572263726122351525327834361389575492935596132180548830144226721918066973019410121938344576123787912049752354336610882199924014181688006145264816795992323587763874590401857134065667540477247020001467465387978130225604203150149639620947479326257553260511622877620723343515002108471139090307935010594939678887405130661316112042360696797698359504772836280022678193179766037621370939522348394949196911242324736363609552324513110325774095586705907553847799513819449144910601019741639153850372760226660813987136057950736590805835203727948933016862907958878007476799579895116226384989346505385204104751618855397398804172522089269082001292055756475800876970921106021019311469601952504351809507533411388211907986249602423168545234221707432665590106946077739284484957575629537666638014103807489649639641226117390711040582371181794096933913477983914286571758427952344970053404376023962099555875473214066787500489167304641504179842739233861137521075701779462255011313336146316720622022915329784703330023678964211948918636162150018192590409939142451608500953755657735134960847764815966321958511184912472279124867839227104146580410102965146029146951093704683761322249391417116028957324655951771138172154433701253371537096542924111999167229223543835085034990885595005327250278638874566028152008824211623097405847272807785581680937149245277271360043838755138982217576923111688896414860153938362327506218742646317589686405645642944626523554454024770117313690368541398375534480013968830252583306356349459580979247881156719543132178123311396984291633316801170602735604882820855933156447325744749899476398419334481456368679565122544480518334288239621927450246739756399613165203240564908653699327870499393458675529538541888948651995565479453234817809847932750414641224664175031106159132025655255922255707108
  | 11 => 442097803954241787602537660571784837441696551712089071446762346172744019297338203918826356923946231969784566113700226785851059027509197133845472377098581081341369939818371635305411637787606175742381105571925145544973107970420727764220339611066877709308120381955133556414694675656811229861413574739237106868670957508087639999086829630524930270570504266920230614764944446406596168966174043552183161435291754108396150975382157678609804185963808378251354114697127061699841678015813629626866204529636603486506692670253958502499717777262062283280832281056870689308192211691456239261982559825011130220211871536889876136756745833331015840376506760561099834088318386271761359455958140350863265488121627377109836817124289209391609191910039942537834105043087518919001588241295487527433975572647303237363300731389080946378064829845992232580025206392668037882398634168718378072312998152900290906150694201163284089458414871263930864958800973847877767140998923567257561661200208747437857656373150321656996372521112685162283656196082271858526270671950470970915620855073601069802312869700084603356348215331418722086244741567975035577535572548815026716364097475217027396004382123105830051545765532692647774657443565921008955352760345509948783295355597299099472805162254980226942754154810903602307679502246714703091176525145313720659637468325133704783472789813435875185985798226037977870144819833113029981065450963547294122960114260103744924366844602805030308273211958086348849563596514850808337652168847993126257973762558535044042001790697910780480928186483800570873921088038230079919593305241445288557998791787966496043541581717621078214271808064097249555640832058369673246664663716764923434145721960291073533617377093199070812051127392152804474638334431240393001200932236938278017323972364827348504285733144335295337413041239612031909386976611244870263063150943213246919482921542732549879658136329780401391007486282403289978169324466819984191034597456079669941121540949400572429823697771406782589216042436484137268133558211069111231368440570862668038879977203719779928298801324832293063517057618951427338996672580933431416427404091852744933076091001659741880031363846814743219300716415896111963262878770698125042957845239187482712082676595401658069591461473416865922295709354147875878810497445120091966109521610628634097780925250521663116079407399495262671587266481889366449045395671026003217676655202756132928828838843870968198121646520405441012219666817624863567273150875113049857708985346113944262731041802932162589515553008646665723860042732140077993263823910853125631642259025286262771423870151541816849979592851718806641344215155051790580302430980101840821305714240287377800110637700839146516962538789739714314191017317695796642836393376500326162371260479695625390252051522361309738244602589575842403973336572168597224445681818961883253673737378686878135791083101098813295333923205384865504363406045520819458378383348739534765743482546004015765566991690741284171239390257527556109831585984669791712758379849277876247363741510043795239631786704576533562033479015854169427017497968453739316819776730289689856212090596237947818894189790839891397310634715602622576114186876982450218149482681157800883811980261192784086296342955145376019615910910409590518527825626691008147158299209870768616291490716282317071410878035366577983489558457427305358464615683435745260347110832164556777509359429520857280761308641524175131144310727472393332978891725629345402555098054746700779776924067464146461611847430470230778452035406646377921278211186280436222268803951518377077731961154431527602385003118718331854408481583502859309319697200612662903925757390574402103804217583486064133835137268669682968706688275029339827187574945232629369811255374880166122174531211530918355368071876037793809998674728186214198495232530019731546827573513916103817241528087626336614847584785481175382281314332945023467774449432736061898326517906058029797438459973239849415405395584035260373850065629301011120312441397120328982875647254951988558544608796252047368236396313715011611183955787034790292180095731000368321752094299565537324541106209463571213014626955846405072641672580539231635809046077374806072174217343063150256308065228528812550629467307660740987881783350694748312170854715213112957285658259035215744108282919926845285814316846375476957008548379943915531007923365850052487168218472937577045393770002718798559752398538604761232212908578385775489253483970377015191020705711589724577446726855139685034492625893668479659078514557038650855105372623589534103628491120388105695525841571612523910686364095650849584605146500067123269610533440397783073219164965854909660895842832292245596807292102718458145725750152922945792425169182787024338035424681123667337776749176929446637563771406157154423183635941144889939813549091225196599289653135972357269504026286357098810783689775167529462032508506070893773442842439878596228069473885958701339371638246581417432265583347006663950725203933751033027774830606009751130799884388632354555444187316874266481925032890541798325698124278093889534663294030071182153589127465035752796241504064771729302880959443332853972667320589783350871768510489588446763081249596333913322234635836924545481774466540799450939758914731905604679174671558686377981394074340427385034689478712781972795301220809055882794325222909593385633105147605856478259791115433147313715881517000026688489581340128861222594509030078951473978130289457433326265870211710907617695309995630814328700644459550224691469761389112937653293560954147154331822286157786101607455287366434344979343033591917381064758417806367339485301348841385322631424020806525553601026775891922825396307802621830025488556267731220885238628922645957164630352139298127775390276898986353559913858184510611396445801344227202922169193290932986549539974331239432109711022867899702486977226831179826753772540981070317514372429315562042488883354245131387145771432274593060162885237201107195084617526057597067685576533136772040891341467035997645199730351601708341192925588138436285337903088432380878882305734142916978511813815017775525443712480615844989430322711840149544649611296367078153188595889977424398846400652017875440234895237464589097093834515173087514578055564535305060165768085401887441295959949242695289140615356101332795950101817980115224299138791705069905734238520654457430538580269280877052231012439102788758067039737986956295154184097373175054934725955129359379538770862682203118494830611350905966220040471094114705506346042820861776036272546017639920449424558330811883660372206002932099195469302851327451489628312147550767363885651835548633754647137649562704262918841801281998490983174060416951716202487892110423885483966975828353081183835077244115073994745597759639062962253077770221608786607193274762873323470703079611373968662928788984775725944348417316799637391522939597363125367164821205425750665790752942218344380786957983153948488000022079473669386194160108569096754370537120879452963034684528836817499791790899692464201648387108937656144822010727947991456274679976329947423592094594509350489570180101234383103021564123316249266594645093379838032146695594335036086740825969704834847348047417398451749641075672688679817955176173982780274422531829257784652573397830453165318199749527253945235212966569406272455336073102666156657321964612708296500174904428265666242571598960588110399718957137820975396609643055266006258762857099579758958195527758443741396730282034626193578507266415102227672903006047955664326346133245487048054624880204757753771354961180160010623448839311884541911089114824150758779754599880133051260332411840939663539464356646985736739896357328280304013175778899673500280678719393734285274477013439302866363412092473015669463165576957600726418721542095329615539579660472882901097968955359652070825575224549656346067759099066076778225459251206625927703907899504672225748391620857329732511338474523657440442291543488543320642939748588240488029828820229280492738739023631869094671190936147895735187230124397196728594892295655612992522235055706189999590811821311399636001284732175826194807885982189141410133517624737226285060431338886856901371789910039478178240814522327048882610039343187568445901994565630967262890964930923134071319806294903801690499220268235439000637371164310759151865568869329404225776875689868198591696073102297345512185805163357614200122258554150299046412218571562467396779880314049425377986239550100418979895475256627107438122549502140332328040457791456945856118421177611947792798851034851784710295553982805707518700016606379890559388544451211526582187770638116547679688774008006676209674195838322617139349894602499424361957445412272444763590494788732
  | 12 => 436351123445014114780715515197954295757777766203630161430539552407538515307856592053503707493007125811390626025851491367205025447439745474526978430545885354898395162949811134376937345433940280004627163740558042813079331831095654039089435902256282086366089792552975322203787811341577889135423277701033292970036723088604018453542318609494931097108022656710714711374982481653103767452472253031054431373323063896347509863439734345366206329459185344464769627015180362068913296734224810411692024464780230840915287222212864198034686372314380196185816442624837081488071356277215739880487291481728193915468762993931497102789919428040356986654105132230232595064540973996046390152106931174820413253741979187839886640985824831795104698524130178509933813367088637629550008581545319109968105098285254028017546464891781967855455333852538225957834849614981796748564451786598631903187441582252956017118659154792464192874463457253412240135073591029640868803959346049151916586861961977078194206068878128445820571411183762581179663935410769646458489729906866626424312183045501468985043998113731470149243131995499182727691761298843885384140126066536267412324393335715475232797567974412202123237282732774350577310503255323907715430979562525581622044199870053389437284241294417583653461222914736451527648769473522652562983814240720957456680159319477952121729289069491060480109711739208972382359150376647350638722002368891383045570239742091941403226130996016463631271671291239326825895091829345633943726567430693443728839077697236681171456325604248411289037261369261796444158527598527489590368229673190941090454537147790831861039892328662726965071369856790615209182319121730225687414608723838320506816500426884882866805046485414989748183663301197147607178208381945614648561154753124079161314806795973528289460577946976379360563177392318884783697570584147057162325824222262539058840061400620992166530256967095868349710792340861093685513947574355137731859265227959178565541991744897093511249339275514237380103721782380724914158567536554757099665225883422253399348293822840788115716057369698153247267448024013121974262273684496829433146783661947888525942333300608627013981900915539080597098148858832501665399592697908798932678558790023870590071757041679363881447787946853655510640039514189764926204118766371711745273729479862911670368221583151811937867998154951825568069762726894677957746729298939223854770844226205426417975373980249669699364985207563562899752687488555065672894336443919025636932413885670430146788943378501653117548019013401904242910814343900474123778491114478404914777108834941353459178747300202347062024230383882623842600094987866017135567586134564722933716951946510379823474474057434690318101401806570349320923872204074723540020184581634443493629475859051103229981948950447520458289287166782832843107391827330009423632701697502638996015506952110508994088244635690834645772886788980958254747523293774476565972049072005267783881014020445320022062232864994548106470275162994888365373053448629079188345955831953923242146764580018449224174558730904473394154190507934067746878701844097437939301879441901826057691581393431435938761073346174417239310562871095035157115272416300348268448789119284918581222836872373133963943357879517325658980572289448313988458718206203876303069537644012190477497001417098572772777662316935440247229024955937539268991200356230304840212688043252651521710098263368478998312958851569558576241530402314611483539396980551626777327603156052579032810561050461089082500080243086435711327196014565970444275369521460829887485052246138848429300666655504448428010398071020389778036944990150724328234821987612864003536135020363459409987652720676953453110807688440555931010899317786287601235020253881925277256976581711425127141719646852006677458231178050441785174024131080111324053262731890562326726969600613331395617006835587072843844671286818318440699738647270875765415577822959519779311943176663684754736675149416837915171613005734054886711534148461628973483091310893535729977337706137331105800235422269625150959241443132407269472750159397555091793619174122633874315025515081532672655312029652678076131092147972644276741594061771464912532504928948501668012124868665907217190611646261746490946558836701561700628270633237401830880362491417989380657115831785659346086346984363290382699306126806410636495645536429010688939639671186844265531703320610917241825213089218051912139845383753779306447921769316872029539574841552412623413883476825079868016474377427461432471296462013577200270823294373344050552836706699968112159753120050428368558133911682189950672364731083373624650608610213115180365882434193285164605871422639588951418367549544660477798353413271129433532037225211639351393705591366443481818615362842806834817979100600033888290954702472658434572467578664409077633797964432053217376830694792258196213461128010665609870850361510779984269853512285939572222483150032528747348071378054816521369813972890932055536354649524089712687024673496421499907299713813351608322232641251508303813199730658543617382079144058380108098594789427443389712908730793562309454159581884568794411725840200807267970204154650402225425512457494049296770257579251484932870266979609004596380692198086794669871168396404865542946316169621156549594226338479168529590222231062321655742152259836411340715496681243173189564186800404264281510065815353117807270252930264214104004659873438247257679468938853810694424275303894418340045857471331500801222548456446763335646512247809079137856664206923564368305007553605971174589685713521248023143017795388644533736665891487829882480118431580565802329221832206254605815462553116414617578224488431441765937403425049421986305324683467483809613804194051972261587241896504695862178776258722117933283385213353285605514757235040354030593019970529563665431325714513144165021313400781917421816879627859443344426373082794926646248979515340724470072977591626734313038531380840469423893793950275286850412738203548860916699455181825265152718243919361629451139955722749644664486084820230884993520164326558806951706128832130062118617899425646828649578387871357857701285006764942831669420224140666195475425827006442056796410175862238685908775453282051998398407846599593875064030528443302947223512921411781995783823615932237232861371837498292713799351666422951120054546308645625220344766196136902799655859526477185675769269581055760421297685317117616829302923297805585677247758417619951991233433994050537370583583721723186526245779554656588257901274047353452514742849069677865485874002736537139250598066423574207955079689343654090962372522545364126229866956663907895617440128637006026523891198218981159538982303254322093065546507654388931324642428577663873871045455609663760004523454256870381292792454195990361787724406724202759629286609732194952153167066650362168221757398236702417972282340809305013038339930572766283699103385586858986732104778896492612648070972226132352306204343136659355182006877753841061485548092311838212941826913934990738318504159124235427464751790020642818141018314714323385399908675305062510244010101617122716455218106701883375891034297370741004469507806641412633307126094335358188353773304415106132844575329157876976270997580377807203546411518817851196383177280579473654744065700822229615088103838474945997522634638203788423114719331822115509656816239670621128167731426067591672791211282641121029949593650776875166529394314221865764491887688710789795786936665178256733986897243050100261524211212936550527515159306525997333864401933506528522401788104851140513812308643969916984060680920567644612266768626760846362360012158804791796110772771389739086626761919768541479282963060635277176939639189684695781575319182380667529045992448129718823317944961013197267054672623707937037402222041287863395096488890816180052072827579672204791561969379049812077892583899069657541423722874548767096126717959121744339071886491782573387821787853301171145508301466326276887638999494172923689830959443632998920660045937104479901180587712040144959289911413770959221307686174337097336755692308136978895904102341292987861281101351971816231953032700837463659720331118351394526502932475875218251507788524949933035107276746670949407554528756651103943204301451012911525339704010228236674541758286787154316140632146947503624105908891209425315649645488892548062991570854284204211543783602421425390332231230513053715532156219585786211045899020927613154485676499418299776504863929835143718839232477293312665319636000114493992666282929670790667218363704285861021750717426629212255268273990048983044975906065685067797849961689869707622778627142839664309799830472335850129794556001254132319803987597722092333880070005952027326794207649513053
  | 13 => 430686154151191780622696160971513944585203747028796035588980545255371212997322178565964399283534236757149135107804587570551588463414412615551279617638380154853251540071947006128647906221466894243261626921779216529847274396080182461621014740348780489134322316941893508618427749292252497026114305496089861380400103404162440523782395285373636540696569745070557760728048764396163731969613381226326588320882105526167937304217327313563963381724678630683001088627663340177801611414755518718537731998321246637895387718904182656615638458124028604615853033281783854550630318018513068732261985728526117119116414931472457123957711481977609305587595027231113266688007543519382711143305003603020245311896151153617610406026830071414735753287303742922136791318266282452076579202252454286386506593503877224116940327558170577638101736655603669830319238460025736401010813233822104424902306385383897819921710997931861419664263695982543609669497744344273102182734997942323487312277918993271076472625177481649458574260504123256328862423640037435726452427561751233143451029616432803394155017967019688074756895596998565876885681189736169489193304369644410495311096514865784980430249911388626594320713239816486301731234798627886453141649413054828380321111828680329787553230319203612368779102658886077580881448569969894489047060216950532568377659149592004200087395009903540324500304669257037786806092774785523413905530388075249225277233876128001324627221940657308834782222858673492921829614703759110740747938062639346213388192629020565754206434429873125863718585228402597680814075405333413787248996973979687953575438342553617974339951277460096904906714739480005166899681904380010211330209957266731020298096776038542910183128482019963654130617080477968695634115256644748192132796029812663736602915201819587793012609938864109224911304752208552932071355953890066813463999964421089513804311754873131075611138471974735274892452052358463628827406328981190418452122734905457946362694619664536277055325624429395579431546008290149111082579929296340312622126207549833904663668184649178147448386821792420444578609237765716232534476665731728349058940012169159234656786763794718555262928220787723383192936916797736106213854510841613777297860831118226508992487510848140729830960660841296818624825966967573394061380936167223798325815286433320312626335472108086824976215538732324378888664898109751187258926690328996423924100304602304422415802373876362581772035394546619895755057287713441995159613470518640102475810385362210416071712614260335869197388775620326651316536278400404464678598365524887545420358378951275535430103863532891742402033349197729825165568201396258136513174073045519138408468781930306538617851999841320782973990072390012217183506809869437597877823853909695627537894032939886447446751867515025515767391234469167222643571713901516227919563945273066959095671271521625836612735986499272238878427170650766752422821653339326111691991378512833896496384250224504658784298468769759857135171567362186044558878570886716052672580168376628631124044325819282301616339480056658993910822180197349457073236232951052338299755220391935007523516776553854844095613147425993527515073977737262204682744675397364056956492828548282232916350858708862793080342957392816587128343773344470042886952467724574807854968060167176224950076930725998743721325816726906031566961464831729779431043413371160678860764044442153299698875106108955323632228359469380887794085802402982840611971542390533425567913391807391948872389166087611782543999795623947452729076957037680945001573101010491442784863050119207482258592542830886732557700633003282873403756721244389772119960143994714816519414610182616850598867868594874395136422471190405469528809636627024029865789898056300508495535376111084255478560703753094985599650063917576531474813532817936289981404400224574910724916733129484670421858642411598929537705147320992779265460651020697389525098475456404821456337368170627179573491648563062652093788387199392762779567407229628040365185070960341930032449252173029910784361105574430287996737009061954057290629406267038970589688771703962544141988055958608577782438258880776487103391428559283894869795779818945091896649496729429723757005401143828651042381741945148726331465872123501433179513317422932942802185460410382255848884406045434861712801916961233942783418809247877670700753203873613682516155350792755339514039809306958311010627097432447928885111329536184870139295800294640316162036762010503080137880205079405501801132635167043434538168744359359611077726605489403944199850619924260111547271432596918601028851831487746789588135056454881297724477027028995178461570872436886689641082055039857204651512911605770920006547621035435078994449613415627012973512436638384323020961890458381136547102186764103592464622216001138467830067479881692331496413609822030297628589807457974008704325564959979083437936744123913438002090713482080988879748717778769440435224404911599512332620541100824943685657638138229833643585741072845797440031994766579120836587735400162974614027800885171296648704394576370487932891281893651449727772897179484530622636686501601011677724544418309134857405949029577237666408545235827326445353438522685585734105913560068025064671591259707718725076371076553435672945887278746116942362968899712371574292673091779744749788974049765460704470373102739608539921456974741901125026643766253363098778952907061055348749961794592589634781244765210567390705913715634068058367983536635784313861261554560640677992449197685833185753060296741038843808418685187086978004987073811762158488895945037004324288418792459078467713054227624942258360244375850259055693445854949832089270956068928539618801897187322414688602136110598541344108229352336814132033733928527344955469793928312478561980945315935328717778983169316964455618928490500038650567138806778784619183926575875230535143341624957334658967259072327064612125724439888029688664588742192967675966197234976531719150461524727829574270449270798899429133179275605958338591366993007929208623200420495248346455025259717161368639715580156798874227936869265835197095304011841595974389257386742746176302666571546108062656995100974052065636667410727606852255698693947181344193935550513194614452091831925743394806905212292488696218528406302533917960371088147946420473231983857697880692843909967422130580216471069365569173023222659274099464484040779436953265881711757742371514157446964695880532831378192608782257753855013117025159634990476090842656398320290903879344424024129877283447794617846423683267675421452511268475527128827767697665661558541832763678491360266604391801411879364258921638614501956168636357713656503971453166332756799570328438798193481304829273972990612966875892454387848590728018876579316165906140584630686467842789433969946970756973163048279847665160131391456238011116289494002098437976390428487867745138665719879860509466473520158704722624213939981655829102157909859442207635716297734287140366596526001015285392914729255377490554751244767009825820436428230604340533930838619181161410291762702608923330658815444327136652039298687087561751760479915924493439602534141336488995999607735989993445889674840621871778148947275009656501109843446871230366600717427919109554339526023663442812430809801203030529631709181686071938968685127889687854094022679899016855114402372401243846401977407290934794161293505709966742503447806135516387129157463658966365826044713621638867756434793127447373614087094186879743160700175258883013840810582365766497156590971904019279654501690339605909339381545972174819169390928781499477307832261254722582692943591962294629621925050256052504443406247204386507394124685535953085281048286863445323579078460141302576078884060357710502450764167803780230289264267423955471881380274937149433083475720252239432702747491689634530624904695217635443753651099726401804626076157938080647030450286522813893552658721310844658291585451214545136075529818837728464671295894666301551770737052600179576209048635087302133910243806964773813889673049695647801673036483981372565328016971609349962862886034136907952184438747474887064856563234122923806841387336283137843164954383226715176781807634996040719911132116693818529781722562040112397860278176306413735188063867254469745084397080363298674665436736321639525288267508876714807365971220166623352091953930250113638583378010137817349893733250903025376185381209223111304211789615201595445089064022274296602223815482341978968643120918135690885587902526206501949911386232921525774564786989356803019830935972024633770955259492309962839587291226655667419705305065627513755100789271915036019003684906049281976361708878246783818367282643723735276560748384611566722674669263685668043190941181260275752822
  | 14 => 425100548339510824251582157003006570852193261919749929245536214268629018599322008445266011381289616686726775440523388827716011630121936502947421299467374346766318968185412009939784569120019254087497033218511183120219282570831907022737687577119724151082321623044491382936647371652165167262604831538130095576659655552472069706702515060714999074839345167243858599525306799763905917195500086880856113207210630782997842648052735291252751030300248661604962190394153130956390217253778375510090013946086834977446364741263506265797534600721335158179459400202684587377367105782751452026129203215037654861155701533712585439116339235131672422828023942260644892121768808469224060395848244724501605107442162926945292334074879270849089630882777083073333682362054992350079739392885701300728736465744836011911460770555740257545952664200058315612024788832127061861519971696035977585868632810777459616568090953677056090573788636832729073958006516162949896490939397032430797842262953540139403169002741190766261315217709934529450864071720010528569963710114910241368721497314112855473310387130670754371830202721789761951598890711694457130760198408441087023269967564848416664468617672656429554683193735223587500677994741411163240743349378604544672307652853013409303914474391471554454495418508101680103864221829400670389880912373603696417842937322016843787498871322322822507138716599922747852518758693425998378403496786537439869631726569328683112581032316971729039065329301747147232653338511588155703999211181179987492832057730988911977663922712223547239467352541905218245690019285385608949220105195645972607350581062717634588241233197995937541029731715656769910643484927409855017462215459134299512894462937362721865893989598653801232334998365756111654220238879198986154915564330871200072553558657476935701259763608724424986493939131432317609378231674773901571650252615496433247585242136776486623946409398412450794347350241070486040998782317773427892006471986657079820953612374289696862072353939244569896585646517868472936713936922492468748035622036399860557318299432378762435069396948009533301772876453278786585219290354500163134749395289776469704712623806103408318086359660417287135455834395943937111228470456221578683941125856702711701822165577384322430386066973335558803306018645032667164222836959917741249322942986686489411848390733969619230972357633162251572398447570780664203589729893305147616375329106037516281357723452676911296934912158554753915039980147734033437475156869683395355581634781512885647241879102609510806946777855454143917801176924323533255053212988318448952663478864147430213136317770649975814387393042589053356957249702772344072174439884288574227369514719938739798542531919282129029258523117217416571822494381624007435533004505778496555038471662816330431829087055585181272383952438389451497298691850147908012112267001123512221246033357626237529906172586299263185592375918637675940596968459636674683679195144256062579527210914734779683788214515509472592088625832180376105424640809407331965607497414457138826948533968239153968267888174122041781254793115394355939262795933407163850521208785174086010166890168712717699661250850757911214926789649349412195628082902296094602281695094333624688358351063273508560796512972734347912926037297572051175100589533089151871002127628317902553166751814744323611368460368958990390862048139730829833997391135641292714920613810336327543989336384767381158227922023647586264512905246851726727415205209065819653379158412058594056290334009873581612107208194427677839109128802490328526742142920566779507411456304574289102980109245391167497918298696093092973651798944732717115483048588761382900514381466149125371135484961359375284972912977547958629254915631716965766152194690859180044245468455762634109583848158067010504343602977899424944557709425684679650577714625159038303643351503802295939151285480751635621186559291989234989080877871297040949245163187038036432075941550650633021105658225337952013336857532635783760062151332448923642513322921661643393009989743211262257050441669857056422248643291361454276669426650928837278514599346040095195632237171746365207837722022269613852855512357347440390957948376586647108327356772463796219646300186078838482044617105524025637372503289615585535285041661088680701986147112864660113883475081344051269173597224347866970264171387741350367972983126785759453272802035194752050845285352049039296170830442520837152817710390010679690322391190355631577798284379334844223188716159539668288026889210713895771622690982407297944796119955174176412108056994644840208994585972959957053715458574440963816609463753442817346482884668678339780408009332852311292175703288284977390713236933175703753252878054601210541874752059353634683418902665554527546939273190952606858542267231497419709161152645213123075225691220229940440122073038247833276366046516368248538113362045447772814130994580015716822439104019812237600429471704654896580063428821660397768670926461552651985157983910885744519629794415366936998941300580973755993735990411230061425140777962025017210437873736115886382812976505676030955774866106187240505635103638793028142336050376138140264128782113376456418572399842570190563274007943862200036055654796615612518524676567116736998165076122043102249669272668763035388750033295382229180319960422986638829364984494943895668897602632776140138696265286540961138342837309173886066574977205917624943286131099101117522238120357535090086734484540302434903960892515071963637587103700111691591240887920371696709522814936178959243016959217425194224827305319326038441197742971045152369919812146487236069698578479208463201824272132049699738257511458716353241662483169088311786280657216846778540121059988507411000440247627114619957548836069597158392653941085523336432318697525824141289285361499098863193616672783531374957164702007991528133280042938827338738239791023283694225890768491378454518685290173982996030381201747936025526279398909871832804951633414761324495029984770659893447225187074257438942477663990808708425207440585485664615965573331290180151889735185471995959623971570489103933723821579061271676783028399389743313834144442645591985008996097647669089352049285781877065146428949513289137647450031115672695386607305877400017199897343628704162358755091686629456715456662397515072769825061751925853809773993562596410571740530960466257166559985038917326114637949540454732892353848017377036568671647637687038094900691340943230388993232734499866774991418605779565806592015702077354525927832345534834603900128089504373655662786586355512755211486606136433263613910128541159931376037383521304296470552902515905682583006095753841316453148493723562522423570215356285786721077353467879117973590436300116605960984738472407203775622225336117420980626848181562425308143720120079892700700143649661504127755272679721667921290765960854277123621439856586102602155868309619567774201430004717589914898381897203065693822229239543181748630341492900221768849018178234521515317747746466856745571938232699220769517839149969866426742310135681176971744921451081593336390014996746777919995221764632802255522326944462719079145943336140772082957712058491546402562288822117710309427124272432982968993762187236502297011176108134587779794627371066601645218922931294894345940373942481669170285863824471842018950152412783301233773367637904893807148260329213562727879863906852408397814900652743676271917770690197554793351212378098478620354107004250424092151178663981888035440370997730145549102310802644130473767828933066872396291003653725365910638811577969178527234997907375855232168986968821986797101044329798227421853457900620200519895991065894101774088361858566903599439010498773762309015054905895938554543840554313775373189075059078107380741809407210960004167230971047040250322263307096051164509558442965451092115965630328860144507780471466822739034224253449807117219153318648277676262115293576499197535688597021330531870282980556302374396378974903571092158419192387373996793951646935149015534021605955736653261809344927752608275384369537752773996152797998880748962252608277514688455497567255560476569628293106174458670729298358509005259421387477565687831039046972927698149929226878838498415062756219698826966658481554132958648912113905703900328569378843798266087364566689082477254319950856960806520718526755634437419345488014313111977523980332619648706894147482944670883569179692870262741718728188339556726884052919394969710490284900862115319250314739083556794195421505692726527627306235343583594932620241203602231731195197587995447072058296343498924540585749493847327958095978307634237894005385017489973498128345711538586962262133190499130409171061066884560683368330897097856863311617000796423126774449772477942
  | _ => 0

private def smallEntry (s i : ℕ) := (smallFields s >>> (28*i)) % 268435456

private theorem all_cells {P : ℕ → Prop}
    (h : ∀ i j : Fin 32, P (i.val*32+j.val)) (i : ℕ) (hi : i < 1024) : P i := by
  have hh := h ⟨i/32,by omega⟩ ⟨i%32,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.div_add_mod'] using hh

private def upperDouble (i : ℕ) := if i ≤ 512 then 100000000+node 1 i else 100000000-node 0 (1024-i)

private theorem small_powers (i : ℕ) (hi : i < 1024) :
    upperDouble i^5 * 100000000^3 ≤ 32*smallEntry 0 i^8 := by
  revert i
  apply all_cells
  decide +kernel

private def stageRow (s i : ℕ) : Prop :=
  let v := smallEntry (s+1)
  80000000 ≤ v i ∧ v i ≤ 240000000 ∧
    4*(v (i/2)+v ((1024+i)/2)) ≤ 13*smallEntry 1 i ∧
    500*(smallEntry 0 i*v (i/2)+smallEntry 0 (1023-i)*v ((1024+i)/2)) ≤
      507*100000000*smallEntry (min (s+1) 13+1) i


private def testRange (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => testRange f start n && f (start+n)

private theorem test_range_sound {f : ℕ → Bool} {start n : ℕ} (h : testRange f start n = true)
    {i : ℕ} (hi : i < n) : f (start+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [testRange,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · exact ih h.1 lt
    · exact h.2

private def testGrid (f : ℕ → Bool) := testRange (fun j => testRange f (32*j) 32) 0 32

private theorem test_grid_sound {f : ℕ → Bool} (h : testGrid f = true) {i : ℕ} (hi : i < 1024) :
    f i = true := by
  have outer := test_range_sound h (i := i/32) (by omega)
  simp only [zero_add] at outer
  have inner := test_range_sound outer (Nat.mod_lt i (by decide : 0 < 32))
  simpa only [Nat.div_add_mod] using inner

private def stageTest (s i : ℕ) : Bool :=
  let v := smallEntry (s+1)
  let u := v i
  let x := v (i/2)
  let y := v ((1024+i)/2)
  Nat.ble 80000000 u && Nat.ble u 240000000 && Nat.ble (4*(x+y)) (13*smallEntry 1 i) &&
    Nat.ble (500*(smallEntry 0 i*x+smallEntry 0 (1023-i)*y))
      (507*100000000*smallEntry (min (s+1) 13+1) i)

private theorem stage_of_tests {s : ℕ} (h : testGrid (stageTest s) = true) : ∀ i < 1024, stageRow s i := by
  intro i hi
  simpa only [stageTest,stageRow,Bool.and_eq_true,Nat.ble_eq,and_assoc] using test_grid_sound h hi


private theorem stage_0 : ∀ j < 1024, stageRow 0 j := stage_of_tests (by decide +kernel)
private theorem stage_1 : ∀ j < 1024, stageRow 1 j := stage_of_tests (by decide +kernel)
private theorem stage_2 : ∀ j < 1024, stageRow 2 j := stage_of_tests (by decide +kernel)
private theorem stage_3 : ∀ j < 1024, stageRow 3 j := stage_of_tests (by decide +kernel)
private theorem stage_4 : ∀ j < 1024, stageRow 4 j := stage_of_tests (by decide +kernel)
private theorem stage_5 : ∀ j < 1024, stageRow 5 j := stage_of_tests (by decide +kernel)
private theorem stage_6 : ∀ j < 1024, stageRow 6 j := stage_of_tests (by decide +kernel)
private theorem stage_7 : ∀ j < 1024, stageRow 7 j := stage_of_tests (by decide +kernel)
private theorem stage_8 : ∀ j < 1024, stageRow 8 j := stage_of_tests (by decide +kernel)
private theorem stage_9 : ∀ j < 1024, stageRow 9 j := stage_of_tests (by decide +kernel)
private theorem stage_10 : ∀ j < 1024, stageRow 10 j := stage_of_tests (by decide +kernel)
private theorem stage_11 : ∀ j < 1024, stageRow 11 j := stage_of_tests (by decide +kernel)
private theorem stage_12 : ∀ j < 1024, stageRow 12 j := stage_of_tests (by decide +kernel)
private theorem stage_13 : ∀ j < 1024, stageRow 13 j := stage_of_tests (by decide +kernel)

private theorem checked_stage {s : ℕ} (hs : s ≤ 13) (i : ℕ) (hi : i < 1024) : stageRow s i := by
  interval_cases s
  · exact stage_0 i hi
  · exact stage_1 i hi
  · exact stage_2 i hi
  · exact stage_3 i hi
  · exact stage_4 i hi
  · exact stage_5 i hi
  · exact stage_6 i hi
  · exact stage_7 i hi
  · exact stage_8 i hi
  · exact stage_9 i hi
  · exact stage_10 i hi
  · exact stage_11 i hi
  · exact stage_12 i hi
  · exact stage_13 i hi

private def envelope (N : ℕ) (G : ℕ → ℝ) : List Bool → ℕ → ℕ → ℝ
  | [], _, _ => 1
  | b::l, j, i => (if b then 1 else if j%2=0 then G i else G (N-1-i)) *
      envelope N G l (j/2) ((i+(j%2)*N)/2)

private theorem envelope_even (N : ℕ) (G : ℕ → ℝ) (b : Bool) (l : List Bool) (j i : ℕ) :
    envelope N G (b::l) (2*j) i = (if b then 1 else G i)*envelope N G l j (i/2) := by
  simp [envelope]

private theorem envelope_odd (N : ℕ) (G : ℕ → ℝ) (b : Bool) (l : List Bool) (j i : ℕ) :
    envelope N G (b::l) (2*j+1) i = (if b then 1 else G (N-1-i))*envelope N G l j ((i+N)/2) := by
  simp [envelope,show (2*j+1)/2=j by omega]

private theorem envelope_nonneg (N : ℕ) (G : ℕ → ℝ) (hG : ∀ i, 0 ≤ G i) (l : List Bool) (j i : ℕ) :
    0 ≤ envelope N G l j i := by
  induction l generalizing j i with
  | nil => exact zero_le_one
  | cons b l ih =>
    rw [envelope]
    exact mul_nonneg (ite_nonneg zero_le_one (ite_nonneg (hG _) (hG _))) (ih ..)

private theorem value_nonneg (l : List Bool) (x : ℝ) : 0 ≤ wordValue false l x := by
  induction l generalizing x with
  | nil => exact zero_le_one
  | cons b l ih =>
    rw [wordValue]
    exact mul_nonneg (by cases b <;> simp [digit]) (ih _)

private theorem shifted_digit (b : Bool) (j e : ℕ) (x : ℝ) :
    digit (b == false) (((2*j+e:ℕ):ℝ)+x) = digit (b == false) (x+e) := by
  unfold digit
  rw [show Real.pi*(((2*j+e:ℕ):ℝ)+x)/2 = Real.pi*(x+e)/2+j*Real.pi by push_cast; ring,
    Real.cos_add_nat_mul_pi,abs_mul,abs_pow]
  norm_num

private theorem word_envelope {p : ℝ} {N : ℕ} (G : ℕ → ℝ)
    (row : ∀ i < N, ∀ x : ℝ, (i:ℝ) ≤ N*x → N*x ≤ i+1 →
      |Real.cos (Real.pi*x/2)|^p ≤ G i ∧ |Real.sin (Real.pi*x/2)|^p ≤ G (N-1-i))
    (l : List Bool) (j i : ℕ) (hi : i < N) {x : ℝ} (hl : (i:ℝ) ≤ N*x) (hr : N*x ≤ i+1) :
    wordValue false l (j+x)^p ≤ envelope N G l j i := by
  induction l generalizing j i x with
  | nil => simp [wordValue,envelope]
  | cons b l ih =>
    have branch (a e : ℕ) (he : e ≤ 1) (hg : digit (b == false) (x+e)^p ≤
        (if b then 1 else if e=0 then G i else G (N-1-i))) :
        wordValue false (b::l) ((2*a+e:ℕ)+x)^p ≤
          (if b then 1 else if e=0 then G i else G (N-1-i))*envelope N G l a ((i+e*N)/2) := by
      have lo : (↑((i+e*N)/2):ℝ)*2 ≤ (i:ℝ)+e*N := by exact_mod_cast Nat.div_mul_le_self (i+e*N) 2
      have up : (i:ℝ)+e*N+1 ≤ (↑((i+e*N)/2):ℝ)+ (↑((i+e*N)/2):ℝ)+2 := by
        exact_mod_cast (show i+e*N+1 ≤ (i+e*N)/2+(i+e*N)/2+2 by omega)
      have idx : (i+e*N)/2 < N := by have := Nat.mul_le_mul_right N he; omega
      have sub := ih a ((i+e*N)/2) idx (x := (x+e)/2) (by nlinarith only [lo,hl]) (by nlinarith only [up,hr])
      have hd : 0 ≤ digit (b == false) (((2*a+e:ℕ):ℝ)+x) := by cases b <;> simp [digit]
      rw [wordValue,Real.mul_rpow hd (value_nonneg ..),shifted_digit,
        show (((2*a+e:ℕ):ℝ)+x)/2 = a+(x+e)/2 by push_cast; ring]
      exact mul_le_mul hg sub (Real.rpow_nonneg (value_nonneg ..) _)
        ((Real.rpow_nonneg (by cases b <;> simp [digit]) _).trans hg)
    obtain ⟨c,s⟩ := row i hi x hl hr
    obtain ⟨a,he|he⟩ := Nat.even_or_odd' j
    · subst j
      rw [envelope_even]
      simpa using branch a 0 (by decide) (by cases b <;> simp [digit,c])
    · subst j
      rw [envelope_odd]
      have shift : |Real.cos (Real.pi*(x+1)/2)| = |Real.sin (Real.pi*x/2)| := by
        rw [show Real.pi*(x+1)/2 = Real.pi*x/2 + Real.pi/2 by ring,Real.cos_add_pi_div_two,abs_neg]
      simpa using branch a 1 (by decide) (by cases b <;> simp [digit,shift,s])

private def wordTotal (N : ℕ) (G : ℕ → ℝ) (l : List Bool) (i : ℕ) := ∑ j ∈ range (2^l.length), envelope N G l j i

private theorem word_total_step (N : ℕ) (G : ℕ → ℝ) (b : Bool) (l : List Bool) (i : ℕ) :
    wordTotal N G (b::l) i = (if b then 1 else G i)*wordTotal N G l (i/2) +
    (if b then 1 else G (N-1-i))*wordTotal N G l ((i+N)/2) := by
  simp only [wordTotal,List.length_cons,pow_succ',sum_parity,envelope_even,envelope_odd,
    sum_add_distrib,← mul_sum]

private noncomputable def smallGate (i : ℕ) : ℝ := (smallEntry 0 i:ℝ)/100000000

private theorem small_gate_edge {i : ℕ} (hi : i < 1024) :
    Real.cos (Real.pi*((i:ℝ)/1024)/2)^(5/4:ℝ) ≤ smallGate i := by
  let x := Real.pi*((i:ℝ)/1024)/2
  have lo : 0 ≤ x := by dsimp [x]; positivity [Real.pi_pos]
  have ib : (i:ℝ) ≤ 1024 := by exact_mod_cast hi.le
  have hx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [lo,Real.pi_pos],
    by dsimp [x]; nlinarith only [mul_le_mul_of_nonneg_left ib Real.pi_pos.le]⟩
  have hd : 100000000 + 100000000 * Real.cos (2*x) ≤ (upperDouble i:ℝ) := by
    rw [show 2*x=Real.pi*i/1024 by dsimp [x]; ring,upperDouble]
    split_ifs with hl
    · push_cast; linarith only [(grid_cos_bounds i hl).2]
    · have hh := (grid_cos_bounds (1024-i) (by omega)).1
      have eq : Real.pi*(1024-i:ℕ)/1024=Real.pi-Real.pi*i/1024 := by rw [Nat.cast_sub hi.le]; push_cast; ring
      rw [eq,Real.cos_pi_sub] at hh
      have hn : node 0 (1024-i) ≤ 100000000 := by
        exact_mod_cast (show (node 0 (1024-i):ℝ) ≤ 100000000 by linarith only [hh,Real.neg_one_le_cos (Real.pi*i/1024)])
      rw [Nat.cast_sub hn]; push_cast; linarith only [hh]
  rw [Real.cos_two_mul] at hd
  have hc : 200000000*Real.cos x^2 ≤ (upperDouble i:ℝ) := by linarith
  have bound := pow_le_pow_left₀ (by positivity) hc 5
  have chk : (upperDouble i:ℝ)^5*100000000^3 ≤ 32*(smallEntry 0 i:ℝ)^8 := by exact_mod_cast small_powers i hi
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by dsimp [smallGate]; positivity)
  change (Real.cos x^(5/4:ℝ))^8 ≤ ((smallEntry 0 i:ℝ)/100000000)^8
  rw [← Real.rpow_mul_natCast hx,show (5/4:ℝ)*(8:ℕ) = (10:ℕ) by norm_num,Real.rpow_natCast,div_pow,
    le_div_iff₀ (by positivity)]
  nlinarith only [chk,bound]

private theorem sampled_rows {p : ℝ} (hp : 0 ≤ p) {N : ℕ} (hn : 0 < N) (G : ℕ → ℝ)
    (grid : ∀ i < N, Real.cos (Real.pi*((i:ℝ)/N)/2)^p ≤ G i)
    (i : ℕ) (hi : i < N) (x : ℝ) (hl : (i:ℝ) ≤ N*x) (hr : N*x ≤ i+1) :
    |Real.cos (Real.pi*x/2)|^p ≤ G i ∧ |Real.sin (Real.pi*x/2)|^p ≤ G (N-1-i) := by
  have np : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have top : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
  have hx : x ∈ Set.Icc 0 1 := ⟨by nlinarith only [hl,np,(Nat.cast_nonneg i : (0:ℝ) ≤ i)],
    by nlinarith only [hr,top,np]⟩
  have atLeft (j : ℕ) (hj : j < N) (y : ℝ) (hy : y ∈ Set.Icc 0 1) (hle : (j:ℝ) ≤ N*y) :
      |Real.cos (Real.pi*y/2)|^p ≤ G j := by
    have le := (div_le_iff₀ np).mpr (by linarith only [hle] : (j:ℝ) ≤ y*N)
    have pos : 0 ≤ Real.pi*y/2 := by positivity [hy.1,Real.pi_pos]
    have up : Real.pi*y/2 ≤ Real.pi/2 := by nlinarith only [mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le]
    have h := Real.cos_nonneg_of_mem_Icc (show Real.pi*y/2 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith only [pos,Real.pi_pos],up⟩)
    rw [abs_of_nonneg h]
    refine (Real.rpow_le_rpow h (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity [Real.pi_pos])
      (by linarith only [up,Real.pi_pos]) (by nlinarith only [mul_le_mul_of_nonneg_left le Real.pi_pos.le])) hp).trans (grid j hj)
  refine ⟨atLeft i hi x hx hl,?_⟩
  rw [← Real.cos_pi_div_two_sub,show Real.pi/2-Real.pi*x/2=Real.pi*(1-x)/2 by ring]
  apply atLeft _ (by omega) _ ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  rw [Nat.cast_sub (by omega : i ≤ N-1),Nat.cast_sub hn,Nat.cast_one]; linarith only [hr]

private def runStage : List Bool → ℕ
  | [] => 0
  | b::l => if b then 0 else min (runStage l+1) 13

private theorem stage_le (l : List Bool) : runStage l ≤ 13 := by
  cases l with
  | nil => decide
  | cons b l => cases b <;> simp [runStage]

private noncomputable def momentCost (l : List Bool) : ℝ :=
  (507/500)^l.count false*(13/4)^l.count true

private theorem small_total (l : List Bool) {i : ℕ} (hi : i < 1024) :
    wordTotal 1024 smallGate l i ≤ momentCost l * ((smallEntry (runStage l+1) i:ℝ)/80000000) := by
  induction l generalizing i with
  | nil =>
    have hh := (checked_stage (s := 0) (by decide) i hi).1
    change 80000000 ≤ smallEntry 1 i at hh
    simp [wordTotal,envelope,momentCost,runStage]
    rw [one_le_div (by norm_num : (0:ℝ)<80000000)]
    exact_mod_cast hh
  | cons b l ih =>
    let V (j : ℕ) : ℝ := smallEntry (runStage l+1) j
    let A := momentCost l
    have Ap : 0 ≤ A := by dsimp [A,momentCost]; positivity
    have h₁ := ih (i := i/2) (by omega)
    have h₂ := ih (i := (i+1024)/2) (by omega)
    change _ ≤ A*(V _/80000000) at h₁ h₂
    have h := checked_stage (stage_le l) i hi
    rw [word_total_step]
    cases b
    · have row : smallGate i*V (i/2)+smallGate (1023-i)*V ((i+1024)/2) ≤
          (507/500)*(smallEntry (min (runStage l+1) 13+1) i:ℝ) := by
        have hc : (500:ℝ)*((smallEntry 0 i:ℝ)*V (i/2)+(smallEntry 0 (1023-i):ℝ)*V ((1024+i)/2)) ≤
            507*100000000*(smallEntry (min (runStage l+1) 13+1) i:ℝ) := by dsimp [V]; exact_mod_cast h.2.2.2
        dsimp [smallGate]; rw [Nat.add_comm i 1024]; linarith only [hc]
      simp only [Bool.false_eq_true,ite_false]
      have bound := add_le_add (mul_le_mul_of_nonneg_left h₁ (by dsimp [smallGate]; positivity : 0 ≤ smallGate i))
        (mul_le_mul_of_nonneg_left h₂ (by dsimp [smallGate]; positivity : 0 ≤ smallGate (1023-i)))
      have he : momentCost (false::l) = (507/500)*A := by simp [A,momentCost,pow_succ]; ring
      rw [he,runStage,ite_eq_right Bool.false_ne_true]
      nlinarith only [bound,mul_le_mul_of_nonneg_left row Ap]
    · have row : V (i/2)+V ((i+1024)/2) ≤ (13/4)*(smallEntry 1 i:ℝ) := by
        have hc : (4:ℝ)*(V (i/2)+V ((1024+i)/2)) ≤ 13*(smallEntry 1 i:ℝ) := by dsimp [V]; exact_mod_cast h.2.2.1
        rw [Nat.add_comm i 1024]; linarith only [hc]
      simp only [ite_true,one_mul]
      have he : momentCost (true::l) = (13/4)*A := by simp [A,momentCost,pow_succ]; ring
      rw [he,runStage,ite_eq_left rfl]
      nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left row Ap]

private noncomputable def squareGate (N i : ℕ) := Real.cos (Real.pi*((i:ℝ)/N)/2)^2

private theorem square_rows {N i : ℕ} (hi : i < N) : squareGate N i+squareGate N (N-1-i) ≤ 1+4/N := by
  have hn : 0 < N := by omega
  have np : (0:ℝ) < N := Nat.cast_pos.mpr hn
  let x := Real.pi*((i:ℝ)/N)/2
  let h := Real.pi/N/2
  have m : Real.pi*((N-1-i:ℕ)/N)/2 = Real.pi/2-(x+h) := by
    rw [Nat.cast_sub (by omega : i ≤ N-1),Nat.cast_sub hn,Nat.cast_one]
    dsimp [x,h]; field_simp; ring
  change Real.cos x^2+_ ≤ _
  rw [squareGate,m,Real.cos_pi_div_two_sub]
  have hd := Real.abs_sin_sub_sin_le (x+h) x
  rw [add_sub_cancel_left,abs_of_nonneg (by dsimp [h]; positivity : 0 ≤ h)] at hd
  have ss : |Real.sin (x+h)+Real.sin x| ≤ 2 := (abs_add_le ..).trans
    (by linarith only [Real.abs_sin_le_one (x+h),Real.abs_sin_le_one x])
  have diff := mul_le_mul hd ss (abs_nonneg _) (by dsimp [h]; positivity)
  rw [← abs_mul] at diff
  have d := (le_abs_self _).trans diff
  dsimp [h] at d
  have pp := div_le_div_of_nonneg_right readout_pi_lt_four.le np.le
  nlinarith only [d,Real.sin_sq_add_cos_sq x,pp]

private theorem square_total {N : ℕ} (hn : 0 < N) (l : List Bool) {i : ℕ} (hi : i < N) :
    wordTotal N (squareGate N) l i ≤ (1+4/(N:ℝ))^l.length * (2:ℝ)^l.count true := by
  induction l generalizing i with
  | nil => simp [wordTotal,envelope]
  | cons b l ih =>
    let A := (1+4/(N:ℝ))^l.length*(2:ℝ)^l.count true
    have ap : 0 ≤ A := by dsimp [A]; positivity
    have h₁ : _ ≤ A := ih (i := i/2) (by omega)
    have h₂ : _ ≤ A := ih (i := (i+N)/2) (by omega)
    rw [word_total_step]
    cases b
    · simp only [Bool.false_eq_true,ite_false,List.length_cons,List.count_cons,beq_false_of_ne (by decide : false ≠ true)]
      have h := add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _ : 0 ≤ squareGate N i))
        (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _ : 0 ≤ squareGate N (N-1-i)))
      rw [← add_mul] at h
      refine (h.trans (mul_le_mul_of_nonneg_right (square_rows hi) ap)).trans_eq ?_
      simp [A,pow_succ]; ring
    · simp only [ite_true,one_mul,List.length_cons,List.count_cons_self,pow_succ]
      have h := add_le_add h₁ h₂
      have more := mul_nonneg ap (by positivity : 0 ≤ (4:ℝ)/N)
      dsimp [A] at h more
      nlinarith only [h,more]

private def cellEnvelope (N : ℕ) (G : ℕ → ℝ) (l : List Bool) (j : ℕ) :=
  ∑ i ∈ range N, envelope N G l j i

private theorem cell_dominates {N j : ℕ} (hN : 0 < N) {p : ℝ} (G : ℕ → ℝ) (hG : ∀ i, 0 ≤ G i)
    (row : ∀ i < N, ∀ x : ℝ, (i:ℝ) ≤ N*x → N*x ≤ i+1 →
      |Real.cos (Real.pi*x/2)|^p ≤ G i ∧ |Real.sin (Real.pi*x/2)|^p ≤ G (N-1-i))
    (l : List Bool) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    wordValue false l (j+x)^p ≤ cellEnvelope N G l j := by
  let i := ⌊N*x⌋₊
  have lo : (i:ℝ) ≤ N*x := Nat.floor_le (by positivity [hx.1])
  have hi : i < N := (Nat.floor_lt (by positivity [hx.1])).mpr
    ((mul_lt_mul_of_pos_left hx.2 (Nat.cast_pos.mpr hN)).trans_eq (mul_one _))
  exact (word_envelope G row l j i hi lo (Nat.lt_floor_add_one _).le).trans
    (single_le_sum (fun j _ => envelope_nonneg N G hG l _ j) (mem_range.mpr hi))

private theorem small_cells (l : List Bool) :
    ∑ j ∈ range (2^l.length), cellEnvelope 1024 smallGate l j ≤ 3072*momentCost l := by
  simp only [cellEnvelope]
  rw [sum_comm]
  have one (i : ℕ) (hi : i ∈ range 1024) : wordTotal 1024 smallGate l i ≤ 3*momentCost l := by
    have h := (checked_stage (stage_le l) i (mem_range.mp hi)).2.1
    have hr : (smallEntry (runStage l+1) i:ℝ) ≤ 240000000 := by exact_mod_cast h
    refine (small_total l (mem_range.mp hi)).trans ?_
    have nn : 0 ≤ momentCost l := by unfold momentCost; positivity
    nlinarith only [mul_le_mul_of_nonneg_left hr nn]
  exact (sum_le_sum one).trans_eq (by simp; ring)

private theorem square_cells {n : ℕ} (l : List Bool) (hl : l.length = n) :
    ∑ j ∈ range (2^l.length), cellEnvelope (n+1) (squareGate (n+1)) l j ≤
      ((n+1:ℕ):ℝ)*Real.exp 4*(2:ℝ)^l.count true := by
  let N := n+1
  have hn : 0 < N := Nat.succ_pos _
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have ex : (1+4/(N:ℝ))^n ≤ Real.exp 4 := calc
    _ ≤ (Real.exp (4/(N:ℝ)))^n := pow_le_pow_left₀ (by positivity)
      (by linarith only [Real.add_one_le_exp (4/(N:ℝ))]) _
    _ = Real.exp (n*(4/(N:ℝ))) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
      rw [← mul_div_assoc,div_le_iff₀ np]; dsimp [N]; push_cast; linarith)
  have one (i : ℕ) (hi : i ∈ range N) : wordTotal N (squareGate N) l i ≤ Real.exp 4*2^l.count true := by
    refine (square_total hn l (mem_range.mp hi)).trans ?_
    rw [hl]; exact mul_le_mul_of_nonneg_right ex (by positivity)
  simp only [cellEnvelope]
  rw [sum_comm]
  exact (sum_le_sum one).trans_eq (by simp [N,mul_assoc])

private theorem residue_row {M r D : ℕ} (hr : 0 < r) (hm : M ≤ 2*r) (hd : D.Coprime r)
    (v z : ZMod r) : ((range M).filter (fun k : ℕ => v + D*k = z)).card ≤ 2 := by
  refine (card_le_card_of_injOn (fun k => k/r) (t := range 2) ?_ ?_).trans_eq (card_range 2)
  · intro k hk
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr ((mem_range.mp (mem_filter.mp hk).1).trans_le hm))
  · intro a ha b hb he
    dsimp at he
    have eqn := add_left_cancel ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have eqmod := (ZMod.natCast_eq_natCast_iff' a b r).mp (((ZMod.isUnit_iff_coprime D r).mpr hd).mul_left_cancel eqn)
    exact (Nat.mod_add_div a r).symm.trans (by rw [eqmod, he, Nat.mod_add_div])

private theorem cut_line {m M r D v : ℕ} (hr : 0 < r) (hm : M ≤ 2*r) (hd : D.Coprime r)
    (hgrid : ∀ k < M, v+D*k < 2^m) :
    ∑ k ∈ range M, cutCoeff m r (v+D*k:ℕ) ≤ 4 := by
  let F (z : ZMod r) (k : ℕ) := if (v:ZMod r)+D*k = z then (1:ℝ) else 0
  have bound (z) : ∑ k ∈ range M, F z k ≤ 2 := by
    unfold F
    rw [← sum_filter]
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      (show ((((range M).filter (fun k : ℕ => (v:ZMod r)+D*k=z)).card:ℕ):ℝ) ≤ 2 by exact_mod_cast residue_row hr hm hd (v:ZMod r) z)
  calc
    _ ≤ ∑ k ∈ range M, (F 0 k + F (2^m:ℕ) k) := by
      apply sum_le_sum
      intro k hk
      have hq := hgrid k (mem_range.mp hk)
      let d := v+D*k
      have hval : ((d:ZMod (2^m))).val = d := ZMod.val_natCast_of_lt hq
      have div₁ : r ∣ d ↔ (v:ZMod r)+D*k = 0 := by simp only [← Nat.cast_mul, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, d]
      have div₂ : r ∣ 2^m-d ↔ (v:ZMod r)+D*k = (2^m:ℕ) := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq.le, sub_eq_zero, eq_comm]
        simp only [Nat.cast_add, Nat.cast_mul]
      change cutCoeff m r (d:ℕ) ≤ _
      rw [cutCoeff]
      split
      · dsimp [F]; positivity
      · simp only [shorFourierCoeff, hval, F, ← div₁, ← div₂]
        apply add_le_add
        · split <;> first | exact le_rfl | exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le (2^m) d)
        · split <;> first | exact le_rfl | exact (div_le_one (by positivity)).mpr (by exact_mod_cast hq.le)
    _ ≤ _ := by rw [sum_add_distrib]; linarith [bound 0, bound (2^m:ℕ)]

private theorem value_append (u v : List Bool) (x : ℝ) : wordValue false (u++v) x =
    wordValue false u x * wordValue false v (x/2^u.length) := by
  induction u generalizing x with
  | nil => simp [wordValue]
  | cons b u ih =>
    simp only [List.cons_append,wordValue,ih,List.length_cons,pow_succ']
    rw [div_div,mul_assoc]

private theorem value_period (l : List Bool) (j : ℕ) (x : ℝ) :
    wordValue false l (x+2^l.length*j) = wordValue false l x := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    let a := 2^l.length*j
    have cast : (a:ℝ) = (2:ℝ)^l.length*j := by simp [a]
    have per : digit (b == false) (x+2*a) = digit (b == false) x := by
      unfold digit
      rw [show Real.pi*(x+2*a)/2 = Real.pi*x/2+a*Real.pi by ring,Real.cos_add_nat_mul_pi,abs_mul,abs_pow]; norm_num
    rw [List.length_cons,pow_succ',mul_assoc,wordValue,wordValue,← cast,per,show (x+2*(a:ℝ))/2=x/2+2^l.length*j by rw [← cast]; ring,ih]

private theorem value_mask (m : ℕ) (F : Finset ℕ) (d : ℕ) :
    wordValue false (maskWord F m) d = freqCosProd m F d := by
  rw [word_value_prod,freqCosProd]
  simp only [decide_eq_false_iff_not,← prod_filter]
  congr 1; ext i; simp

private theorem factor_word {n : ℕ} (F : Finset ℕ) (u v : List Bool)
    (he : maskWord F (2*n)=u++v) (hu : u.length=n) (i j : ℕ) :
    freqCosProd (2*n) F (i+j*2^n) = wordValue false u i *wordValue false v (j+i/2^n) := by
  rw [← value_mask,he,value_append,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm (j:ℝ),← hu,value_period]
  congr 2; field_simp; ring

private theorem matrix_cauchy {M : ℕ} (w f : ℕ × ℕ → ℝ) (a b : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (row : ∀ i < M, ∑ j ∈ range M, w (i,j) ≤ 4)
    (col : ∀ j < M, ∑ i ∈ range M, w (i,j) ≤ 4)
    (hf : ∀ i < M, ∀ j < M, f (i,j)^2 ≤ a i*b j) :
    (∑ i ∈ range M, ∑ j ∈ range M, w (i,j)*f (i,j))^2 ≤
      16*((∑ i ∈ range M, a i)*(∑ j ∈ range M, b j)) := by
  let T := range M ×ˢ range M
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul T
    (fun ij _ => mul_nonneg (hw ij) (ha ij.1)) (fun ij _ => mul_nonneg (hw ij) (hb ij.2))
    (r := fun ij => w ij*f ij) (fun ij hij => by
      obtain ⟨i,j⟩ := ij
      have hxy := mem_product.mp hij
      have h₀ := mul_le_mul_of_nonneg_left (hf i (mem_range.mp hxy.1) j (mem_range.mp hxy.2)) (sq_nonneg (w (i,j)))
      rw [mul_pow]; linarith only [h₀])
  simp only [T,sum_product] at h
  have ha' : (∑ i ∈ range M, ∑ j ∈ range M, w (i,j)*a i) ≤ 4*∑ i ∈ range M, a i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row i (mem_range.mp hi)) (ha i)
  have hb' : (∑ i ∈ range M, ∑ j ∈ range M, w (i,j)*b j) ≤ 4*∑ j ∈ range M, b j := by
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun j hj => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (col j (mem_range.mp hj)) (hb j)
  exact (h.trans (mul_le_mul ha' hb' (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw _) (hb _))
    (by positivity [sum_nonneg (fun i (_ : i ∈ range M) => ha i)]))).trans_eq (by ring)

private theorem shared_square {n k r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) (hk : k ≤ 2*n)
    (s C g h : ℝ) (hC : 0 ≤ C) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (E : List Bool → ℕ → ℝ) (hnn : ∀ l j, 0 ≤ E l j)
    (cell : ∀ l, l.length=n → ∀ j : ℕ, ∀ x ∈ Set.Ico (0:ℝ) 1, wordValue false l (j+x)^(2*s) ≤ E l j)
    (total : ∀ l, l.length=n → ∑ j ∈ range (2^n), E l j ≤ C*g^l.count false*h^l.count true) :
    worstMaskMoment (2*n) k r s ^2 ≤ 16*C^2*g^(2*n-k)*h^k := by
  let m := 2*n
  let M := 2^n
  let masks := (range m).powersetCard k
  have hmasks : masks.Nonempty := powersetCard_nonempty.mpr (by simpa [m] using hk)
  obtain ⟨F,hF,eq⟩ := exists_mem_eq_sup' hmasks (fun F => ∑ d ∈ (range (2^m)).erase 0,
    ‖shorCharFunc (generator r) (2^m) d‖*(freqCosProd m F d)^s)
  rw [worstMaskMoment,dite_eq_left hmasks,eq]
  have hF' := mem_powersetCard.mp hF
  let z := maskWord F m
  let u := z.take n
  let v := z.drop n
  have zlen : z.length = 2*n := mask_length ..
  have hu : u.length=n := by simp [u,zlen]; omega
  have hv : v.length=n := by simp [v,zlen]; omega
  have hz : maskWord F m=u++v := (List.take_append_drop ..).symm
  have qc : u.count true+v.count true=k := by
    rw [← List.count_append,← hz,mask_count,filter_mem_eq_inter,inter_eq_right.mpr hF'.1,hF'.2]
  have count (l : List Bool) := (show l.length=l.count false + l.count true by
    induction l with | nil => simp | cons b l ih => cases b <;> simp_all <;> omega)
  have fc : u.count false+v.count false=m-k := by have := count u; have := count v; dsimp [m]; omega
  have grid : M*M=2^m := by dsimp [m,M]; rw [← pow_add]; congr 1; omega
  have bound (i j : ℕ) (hi : i < M) (hj : j < M) : i+j*M < 2^m := by
    rw [← grid]; calc
      _ < M+j*M := by omega
      _ = (j+1)*M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  let w (ij : ℕ × ℕ) := cutCoeff m r (ij.1+ij.2*M:ℕ)
  let f (ij : ℕ × ℕ) := (freqCosProd m F (ij.1+ij.2*M))^s
  have hwr := mem_filter.mp hr
  have rr := (mem_Ioc.mp hwr.1).1
  have rp := (Nat.two_pow_pos _).trans rr
  have hd : M.Coprime r := (Nat.coprime_two_left.mpr hwr.2).pow_left _
  have half : M ≤ 2*r := by
    have he : M = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
    omega
  have row (i : ℕ) (hi : i < M) : ∑ j ∈ range M, w (i,j) ≤ 4 := by
    simpa only [w,Nat.mul_comm M] using cut_line (v := i) rp half hd (fun j hj => by simpa only [Nat.mul_comm M] using bound i j hi hj)
  have col (j : ℕ) (hj : j < M) : ∑ i ∈ range M, w (i,j) ≤ 4 := by
    simpa only [w,one_mul,Nat.add_comm (j*M)] using cut_line (D := 1) (v := j*M) rp half (Nat.coprime_one_left _)
      (fun i hi => by simpa only [one_mul,Nat.add_comm (j*M)] using bound i j hi hj)
  have point (i : ℕ) (hi : i < M) (j : ℕ) (_ : j < M) : f (i,j)^2 ≤ E u i*E v j := by
    have hi' : ((i:ℝ)/(2:ℝ)^n) ∈ Set.Ico 0 1 := ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hi)⟩
    have a := cell u hu i 0 ⟨le_rfl,zero_lt_one⟩
    simp only [add_zero] at a
    have b := cell v hv j _ hi'
    have h0 := value_nonneg u i
    have h1 := value_nonneg v (j+i/2^n)
    change ((freqCosProd (2*n) F (i+j*2^n))^s)^2 ≤ _
    simp only [factor_word F u v hz hu,Real.mul_rpow h0 h1,mul_pow,
      ← Real.rpow_mul_natCast h0,← Real.rpow_mul_natCast h1,Nat.cast_ofNat,mul_comm s (2:ℝ)]
    exact mul_le_mul a b (Real.rpow_nonneg h1 _) (hnn ..)
  have mat := matrix_cauchy w f (E u) (E v) (fun _ => cut_nonneg ..) (hnn u) (hnn v) row col point
  let D (d : ℕ) := cutCoeff m r (d:ℕ)*(freqCosProd m F d)^s
  have off (d : ℕ) (hd' : d ∈ (range (2^m)).erase 0) :
      ‖shorCharFunc (generator r) (2^m) d‖*(freqCosProd m F d)^s = D d := by
    have lt := mem_range.mp (mem_erase.mp hd').2
    have val : ((d:ZMod (2^m))).val=d := ZMod.val_natCast_of_lt lt
    have nz : (d:ZMod (2^m)) ≠ 0 := by intro e; have := congrArg ZMod.val e; simp [val,(mem_erase.mp hd').1] at this
    have h := char_eq m r (d:ZMod (2^m))
    rw [val] at h
    simp only [D,cutCoeff,ite_eq_right nz,← h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg ..)]
  have de : D 0=0 := by simp [D,cutCoeff]
  have sumEq : (∑ d ∈ (range (2^m)).erase 0, D d) = ∑ i ∈ range M, ∑ j ∈ range M, w (i,j)*f (i,j) := by
    have h := sum_erase_add (range (2^m)) D (mem_range.mpr (Nat.two_pow_pos _) : 0 ∈ range (2^m))
    rw [de,add_zero] at h
    exact h.trans ((congrArg (fun a => ∑ d ∈ range a, D d) grid.symm).trans (sum_blocks M M D))
  rw [sum_congr rfl off,sumEq]
  refine (mat.trans (mul_le_mul_of_nonneg_left (mul_le_mul (total u hu) (total v hv)
    (sum_nonneg fun j _ => hnn v j) (by positivity)) (by norm_num : (0:ℝ) ≤ 16))).trans_eq ?_
  change _ = 16*C^2*g^(m-k)*h^k
  rw [← fc,← qc,pow_add,pow_add]; ring

/-! ## Exponential decay after averaging over orders -/

open Filter Topology

private theorem divisor_power (H m : ℕ) :
    (maxDivisorCount (2^m))^H ≤ ((m+1)^((2^H)*H)) * 2^m := by
  let T := 2^H
  have applyBound (d : ℕ) (hd : d ∈ Ico 1 (2^m)) :
      d.divisors.card^H ≤ (m+1)^(T*H)*2^m := by
    have dp := (mem_Ico.mp hd).1
    have lt := (mem_Ico.mp hd).2
    let e := d.factorization
    let P := d.primeFactors
    have localBound (p : ℕ) (hp : p ∈ P) : (e p+1)^H ≤ (if p<T then (m+1)^H else 1)*p^(e p) := by
      have pp := Nat.prime_of_mem_primeFactors hp
      have hh : 2^(e p) ≤ d := (Nat.pow_le_pow_left pp.two_le _).trans (Nat.le_of_dvd dp (Nat.ordProj_dvd d p))
      by_cases small : p<T
      · rw [ite_eq_left small]
        have ee := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hh.trans lt.le)
        exact (Nat.pow_le_pow_left (by omega) H).trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos _))
      · rw [ite_eq_right small,one_mul]
        have he : e p+1 ≤ 2^(e p) := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
        refine (Nat.pow_le_pow_left he H).trans ?_
        rw [← pow_mul,mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (not_lt.mp small) _
    rw [Nat.card_divisors (by omega : d ≠ 0),← prod_pow]
    refine (prod_le_prod localBound).trans ?_
    rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization (by omega : d ≠ 0)]
    apply Nat.mul_le_mul _ lt.le
    rw [← prod_filter,prod_const]
    have count := card_le_card (show P.filter (· < T) ⊆ range T from
      fun j hj => mem_range.mpr (mem_filter.mp hj).2)
    rw [card_range] at count
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by simpa [Nat.mul_comm H] using Nat.mul_le_mul_left H count)
  by_cases hn : (Ico 1 (2^m)).Nonempty
  · obtain ⟨d,hd,he⟩ := exists_mem_eq_sup (s := Ico 1 (2^m)) hn (fun i => i.divisors.card)
    rw [maxDivisorCount,he]; exact applyBound d hd
  · rw [maxDivisorCount,not_nonempty_iff_eq_empty.mp hn,sup_empty]
    cases H <;> simp [Nat.one_le_two_pow]

private theorem log_scale {A : ℝ} (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Real.log (A*((m:ℝ)+1)) ≤ ε*m := by
  have tend : Tendsto (fun m : ℕ => Real.log ((m:ℝ)+1)/((m:ℝ)+1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨k,hk⟩ := exists_nat_ge (4*max (Real.log A) 0/ε)
  filter_upwards [eventually_ge_atTop (max 1 k),tend.eventually (gt_mem_nhds (by linarith : 0 < ε/4))] with m hm h
  have mp : (1:ℝ) ≤ m := by exact_mod_cast le_trans (le_max_left ..) hm
  have ak : 4*Real.log A ≤ ε*m := by
    have hh := (div_le_iff₀ hε).mp (hk.trans (show (k:ℝ) ≤ m by exact_mod_cast le_trans (le_max_right ..) hm))
    linarith only [hh,le_max_left (Real.log A) 0]
  rw [Real.log_mul hA.ne' (by positivity)]
  have small := (div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)).mp h
  nlinarith only [small,ak,mul_le_mul_of_nonneg_left mp hε.le,hε]

private theorem divisor_budget (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (maxDivisorCount (2^m):ℝ) ≤ Real.exp (ε*m) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*Real.log 2/ε)
  have kp : 0 < k := by
    by_contra hh
    have e : k=0 := by omega
    rw [e,Nat.cast_zero] at hk
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    exact (not_lt_of_ge (by positivity)) hk
  let T := 2^k
  have tpos : (0:ℝ) < T := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  filter_upwards [log_scale (A := 1) (by norm_num) (ε/(2*T)) (by positivity)] with m small
  simp only [one_mul] at small
  by_cases hz : maxDivisorCount (2^m)=0
  · rw [hz,Nat.cast_zero]; exact (Real.exp_pos _).le
  have dp : (0:ℝ) < maxDivisorCount (2^m) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hc : (maxDivisorCount (2^m):ℝ)^k ≤ ((m:ℝ)+1)^(T*k)*2^m := by exact_mod_cast divisor_power k m
  have h := Real.log_le_log (pow_pos dp _) hc
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_mul] at h
  apply (Real.log_le_iff_le_exp dp).mp
  have price := mul_le_mul_of_nonneg_left small (mul_nonneg tpos.le (Nat.cast_nonneg k))
  have ke := (div_lt_iff₀ hε).mp hk
  have right := mul_le_mul_of_nonneg_right ke.le (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have tne := tpos.ne'
  field_simp [tne] at price
  apply le_of_mul_le_mul_left (a := (k:ℝ)) _ (Nat.cast_pos.mpr kp)
  nlinarith only [h,price,right]

private theorem small_shared {n k r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) (hk : k ≤ 2*n) :
    worstMaskMoment (2*n) k r (5/8) ^2 ≤ 16*3072^2*(507/500)^(2*n-k)*(13/4)^k := by
  let E := cellEnvelope 1024 smallGate
  refine shared_square hn hr hk _ _ _ _ (by norm_num) (by norm_num) (by norm_num) E ?_ ?_ ?_
  · intro l j
    exact sum_nonneg fun i _ => envelope_nonneg _ _ (fun _ => by dsimp [smallGate]; positivity) l j i
  · intro l _ j x hx
    rw [show 2*(5/8:ℝ)=5/4 by norm_num]
    exact cell_dominates (by decide) _ (fun _ => by dsimp [smallGate]; positivity)
      (sampled_rows (by norm_num) (by decide) _ (fun _ hi => small_gate_edge hi)) l hx
  · intro l hl
    rw [← hl]; simpa only [E,momentCost,mul_assoc] using small_cells l

private theorem square_shared {n k r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) (hk : k ≤ 2*n) :
    worstMaskMoment (2*n) k r 1 ^2 ≤ 16*(((n+1:ℕ):ℝ)*Real.exp 4)^2*(1:ℝ)^(2*n-k)*2^k := by
  let N := n+1
  let G := squareGate N
  let E := cellEnvelope N G
  have pN : 0 < N := Nat.succ_pos _
  refine shared_square hn hr hk _ _ _ _ (by positivity) zero_le_one (by norm_num) E ?_ ?_ ?_
  · intro l j
    exact sum_nonneg fun i _ => envelope_nonneg _ _ (fun _ => sq_nonneg _) l j i
  · intro l _ j x hx
    have gate (i : ℕ) (_ : i < N) : Real.cos (Real.pi*((i:ℝ)/N)/2)^(2*1:ℝ) ≤ G i := by
      norm_num [G,squareGate]
    exact cell_dominates pN G (fun _ => sq_nonneg _) (sampled_rows (by norm_num) pN G gate) l hx
  · intro l hl
    simpa only [E,G,N,hl,one_pow,mul_one] using square_cells l hl

private theorem diagonal_le {m k r : ℕ} {F : Finset ℕ} (hF : F ∈ (range m).powersetCard k) :
    ∑ d ∈ (range (2^m)).erase 0, ‖shorCharFunc (generator r) (2^m) d‖^2*(freqCosProd m F d)^2 ≤
      worstMaskMoment m k r 2 := by
  refine (le_trans ?_ (mask_moment_le r 2 hF))
  apply sum_le_sum
  intro d hd
  rw [Real.rpow_two]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := norm_shorCharFunc_le_one (generator r) (by positivity : 0 < 2^m)
    (mem_range.mp (mem_erase.mp hd).2).le
  nlinarith only [mul_nonneg (norm_nonneg (shorCharFunc (generator r) (2^m) d)) (sub_nonneg.mpr h)]

private theorem worst_moment_nonneg (m k r : ℕ) (s : ℝ) : 0 ≤ worstMaskMoment m k r s := by
  rw [worstMaskMoment]; split
  · rename_i hh
    refine le_trans ?_ (le_sup' _ hh.choose_spec)
    exact sum_nonneg fun d _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (prod_nonneg fun _ _ => abs_nonneg _) _)
  · exact le_rfl

private theorem pow_exp_form {x : ℝ} (hx : 0 < x) (k : ℕ) : x^k=Real.exp (k*Real.log x) := by
  rw [← Real.log_pow,Real.exp_log (pow_pos hx _)]

private theorem shared_decay {s b t θ ρ τ lam g h P : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hθ : 0 < θ) (hθ' : θ < 1) (hb : b=s*θ+t*(1-θ))
    (hρ : ρ ≤ 1) (hτ : τ ∈ Set.Ioc 0 1) (hlam : 0 < lam) (hg : 0 < g) (hgh : g ≤ h) (hP : 0 < P)
    (small : ∀ {n k r : ℕ}, 2 ≤ n → r ∈ oddOrders n → k ≤ 2*n →
      worstMaskMoment (2*n) k r s ^2 ≤ 16*(P*((n:ℝ)+1))^2*g^(2*n-k)*h^k)
    (large : ∀ {m k : ℕ}, k ≤ m → (∑ d ∈ range (2^m), maxFreqCosProd m k d^t) ≤
      300*(τ⁻¹^k)^t*lam^m)
    (rate : θ*((1-ρ)*Real.log g+ρ*Real.log h)/2 +
      (1-θ)*(Real.log lam-ρ*t*Real.log τ-Real.log 2/2) < 0) :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, (k:ℝ) ≤ ρ*(2*n) →
      (∑ r ∈ oddOrders n, worstMaskMoment (2*n) k r b) / (oddOrders n).card ≤ Real.exp (-c*(2*n)) := by
  let α := ((1-ρ)*Real.log g+ρ*Real.log h)/2
  let β := Real.log lam-ρ*t*Real.log τ-Real.log 2/2
  let c := -(θ*α+(1-θ)*β)/2
  have cp : 0 < c := by dsimp [c,α,β]; linarith only [rate]
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp (log_scale (A := 4*P) (by positivity) c cp)
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp (log_scale (A := 2400) (by norm_num) (c/2) (by positivity))
  obtain ⟨N₃,h₃⟩ := eventually_atTop.mp (divisor_budget (c/2) (by positivity))
  refine ⟨c,cp,max 2 (max N₁ (max N₂ N₃)),?_⟩
  intro n hn k hk
  let m := 2*n
  let R := oddOrders n
  let M : ℝ := m
  have nn : 2 ≤ n := by omega
  have mm : M=2*(n:ℝ) := by simp [M,m]
  have km : k ≤ m := by
    exact_mod_cast hk.trans (mul_le_of_le_one_left (by positivity) hρ)
  rw [← mm] at hk
  have window : (R.card:ℝ) * 4 = (2:ℝ)^n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le nn
    dsimp [R]; rw [Nat.add_comm,window_card,Nat.cast_pow,Nat.cast_ofNat,pow_add]; norm_num
  have rp : 0 < (R.card:ℝ) := by nlinarith only [window,pow_pos (by norm_num : (0:ℝ)<2) n]
  have budget : 4*(P*((n:ℝ)+1)) ≤ Real.exp (c*M) := by
    have hlog := h₁ n (by omega)
    have he := (Real.log_le_iff_le_exp (by positivity)).mp hlog
    rw [← mul_assoc]
    exact he.trans (Real.exp_le_exp.mpr (by rw [mm]; nlinarith only [mul_nonneg cp.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]))
  have first (r : ℕ) (hr : r ∈ R) : worstMaskMoment m k r s ≤ Real.exp ((c+α)*M) := by
    have bc := small nn hr km
    have sumlog : ((m-k:ℕ):ℝ)*Real.log g+k*Real.log h ≤ 2*(α*M) := by
      rw [Nat.cast_sub km]
      have gain := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (Real.log_le_log hg hgh))
      dsimp only [α,M] at gain ⊢; linarith only [gain]
    have ex := Real.exp_le_exp.mpr sumlog
    rw [Real.exp_add,← pow_exp_form hg,← pow_exp_form (hg.trans_le hgh)] at ex
    apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (Real.exp_pos _).le
    change worstMaskMoment (2*n) k r s ^2 ≤ _
    refine bc.trans ?_
    rw [show (c+α)*M=c*M+α*M by ring,Real.exp_add,mul_pow (Real.exp _) (Real.exp _),← Real.exp_nat_mul,← Real.exp_nat_mul]
    push_cast
    have eb := pow_le_pow_left₀ (by positivity) budget 2
    rw [← Real.exp_nat_mul] at eb
    push_cast at eb
    calc
      _ = (4*(P*((n:ℝ)+1)))^2*(g^(m-k)*h^k) := by dsimp [m]; ring
      _ ≤ _ := mul_le_mul eb ex (mul_nonneg (pow_nonneg hg.le _) (pow_nonneg (hg.le.trans hgh) _)) (Real.exp_pos _).le
  let D : ℝ := maxDivisorCount (2^m)
  have pref : 2400*D ≤ Real.exp (c*M) := by
    have dd := h₃ m (by dsimp [m]; omega)
    have hlog := h₂ m (by dsimp [m]; omega)
    have hh := (Real.log_le_iff_le_exp (by positivity)).mp hlog
    have le : (2400:ℝ) ≤ 2400*((m:ℝ)+1) := by linarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have prod := mul_le_mul (le.trans hh) dd (Nat.cast_nonneg _) (Real.exp_pos _).le
    rw [← Real.exp_add] at prod
    convert prod using 2; dsimp [M]; ring
  have second : 2*D*(∑ d ∈ (range (2^m)).erase 0, maxFreqCosProd m k d^t) ≤ R.card*Real.exp ((c+β)*M) := by
    have ne : ((range m).powersetCard k).Nonempty := powersetCard_nonempty.mpr (by simpa using km)
    have nn' (d : ℕ) : 0 ≤ maxFreqCosProd m k d := by
      rw [maxFreqCosProd,dite_eq_left ne]
      exact (prod_nonneg (fun _ _ => abs_nonneg _) : 0 ≤ freqCosProd m ne.choose d).trans
        (le_sup' (fun F => freqCosProd m F d) ne.choose_spec)
    have all := (sum_le_sum_of_subset_of_nonneg (erase_subset (a := 0) (range (2^m)))
      (fun d _ _ => Real.rpow_nonneg (nn' d) t)).trans (large km)
    have te : (τ⁻¹^k)^t = Real.exp (-(k:ℝ)*t*Real.log τ) := by
      rw [pow_exp_form (inv_pos.mpr hτ.1),← Real.exp_mul,Real.log_inv]
      congr 1; ring
    have gz := mul_le_mul_of_nonneg_right hk (mul_nonneg ht (neg_nonneg.mpr (Real.log_nonpos hτ.1.le hτ.2)))
    have logbound : -(k:ℝ)*t*Real.log τ+M*Real.log lam ≤ β*M+n*Real.log 2 := by
      dsimp [β]; rw [mm] at gz ⊢; linarith only [gz]
    have lb := Real.exp_le_exp.mpr logbound
    rw [Real.exp_add,Real.exp_add,← te,← pow_exp_form hlam,← pow_exp_form (by norm_num : (0:ℝ)<2)] at lb
    have bd := mul_le_mul pref lb (mul_nonneg (Real.rpow_nonneg (pow_nonneg (inv_nonneg.mpr hτ.1.le) _) _) (pow_nonneg hlam.le _))
      (Real.exp_pos _).le
    rw [← window] at bd
    have le := mul_le_mul_of_nonneg_left all (by dsimp [D]; positivity : 0 ≤ 2*D)
    rw [add_mul,Real.exp_add]
    nlinarith only [le,bd]
  have sumFirst : (∑ r ∈ R, worstMaskMoment m k r s) ≤ R.card*Real.exp ((c+α)*M) :=
    (sum_le_sum first).trans_eq (by simp)
  have pos (r : ℕ) := worst_moment_nonneg m k r s
  have tn : 0 ≤ 2*D*∑ d ∈ (range (2^m)).erase 0, maxFreqCosProd m k d^t := by
    have ne : ((range m).powersetCard k).Nonempty := powersetCard_nonempty.mpr (by simpa using km)
    refine mul_nonneg (by dsimp [D]; positivity) (sum_nonneg fun d _ => Real.rpow_nonneg ?_ _)
    rw [maxFreqCosProd,dite_eq_left ne]
    refine le_trans ?_ (le_sup' _ ne.choose_spec)
    exact prod_nonneg fun _ _ => abs_nonneg _
  have interp := worstMaskMoment_interpolation km R hs ht hθ hθ'
  rw [← hb] at interp
  have maj := interp.trans (mul_le_mul (Real.rpow_le_rpow (sum_nonneg fun r _ => pos r) sumFirst hθ.le)
    (Real.rpow_le_rpow tn second (sub_nonneg.mpr hθ'.le))
    (Real.rpow_nonneg tn _) (Real.rpow_nonneg (mul_nonneg rp.le (Real.exp_pos _).le) _))
  rw [Real.mul_rpow rp.le (Real.exp_pos _).le,Real.mul_rpow rp.le (Real.exp_pos _).le,
    ← Real.exp_mul,← Real.exp_mul,mul_mul_mul_comm,← Real.rpow_add rp,← Real.exp_add] at maj
  rw [show θ+(1-θ)=1 by ring,Real.rpow_one] at maj
  apply (div_le_iff₀ rp).mpr
  convert maj using 1
  rw [mul_comm (R.card:ℝ)]
  congr 2
  rw [← mm]
  dsimp [c]; ring

/-- Largest physical marginal chi-square over all masks of the prescribed size at a fixed order. -/
noncomputable def worstMaskChiSq (m k r : ℕ) : ℝ :=
  sSup ((fun F => marginalChiSq m (shorOrderLaw m r) F) '' (↑((range m).powersetCard k) : Set (Finset ℕ)))

/-- Largest transcript chi-square over all distinct-query depth-`k` trees at a fixed order. -/
noncomputable def worstTreeChiSq (m k r : ℕ) : ℝ :=
  sSup ((fun T : AdaptiveTree m k => T.leafChiSq (shorOrderLaw m r)) '' {T | T.IsDistinct})

/-- Largest physical Fourier diagonal over all masks of size `k` at a fixed order.
The folded coefficient includes both signed lifts and their triangular weights. -/
noncomputable def worstPhysicalDiagonal (m k r : ℕ) : ℝ :=
  sSup ((fun F => ∑ d ∈ (range (2^m)).erase 0,
    shorFourierCoeff m r (d:ℕ)^2*(freqCosProd m F d)^2) '' (↑((range m).powersetCard k) : Set (Finset ℕ)))

/-- Below density 331/4000 the odd-window means of both per-order suprema decay
exponentially in the grid width. The mask or adaptive tree can depend on the order. -/
theorem simultaneous_worst_mask_and_tree_331_over_4000 :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, 4000*k ≤ 331*(2*n) →
      (∑ r ∈ oddOrders n, worstMaskChiSq (2*n) k r)/(oddOrders n).card ≤ Real.exp (-c*(2*n)) ∧
      (∑ r ∈ oddOrders n, worstTreeChiSq (2*n) k r)/(oddOrders n).card ≤ Real.exp (-c*(2*n)) := by
  obtain ⟨c,hc,n₀,H⟩ := shared_decay (s := 5/8) (b := 1) (t := 12/11) (θ := 8/41) (ρ := 331/4000)
    (τ := 133/1000) (lam := 116306995/100000000) (g := 507/500) (h := 13/4) (P := 3072)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n k r hn hr hk
      refine (small_shared hn hr hk).trans ?_
      gcongr
      linarith only [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    (fun hk => (simultaneous_clipped_transfer_bounds hk).1) (by linarith only [first_rate])
  refine ⟨c,hc,n₀,?_⟩
  intro n hn k hk
  have den : 0 ≤ ((oddOrders n).card:ℝ) := Nat.cast_nonneg _
  have rat : (k:ℝ) ≤ 331/4000*(2*n) := by
    have h : (4000:ℝ)*k ≤ 331*(2*n) := by exact_mod_cast hk
    linarith
  have bound := H n hn k rat
  have both (r : ℕ) := worst_mask_and_tree_le_return_moment (2*n) k r
  constructor
  · refine (div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) den).trans bound
    exact Real.sSup_le (by rintro _ ⟨F,hF,rfl⟩; exact (both r).1 F hF) (worst_moment_nonneg ..)
  · refine (div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) den).trans bound
    exact Real.sSup_le (by rintro _ ⟨T,hT,rfl⟩; exact (both r).2 T hT) (worst_moment_nonneg ..)

/-- Below density 533/4000 the odd-window mean of the per-order maximum of the
physical diagonal decays exponentially in the grid width. -/
theorem simultaneous_diagonal_533_over_4000 :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, 4000*k ≤ 533*(2*n) →
      (∑ r ∈ oddOrders n, worstPhysicalDiagonal (2*n) k r)/(oddOrders n).card ≤ Real.exp (-c*(2*n)) := by
  obtain ⟨c,hc,n₀,H⟩ := shared_decay (s := 1) (b := 2) (t := 14/5) (θ := 4/9) (ρ := 533/4000)
    (τ := 159/250) (lam := 115113067/100000000) (g := 1) (h := 2) (P := Real.exp 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (Real.exp_pos _)
    (by intro n k r hn hr hk; simpa only [Nat.cast_add,Nat.cast_one,mul_comm (Real.exp 4)] using square_shared hn hr hk)
    (fun hk => (simultaneous_clipped_transfer_bounds hk).2) (by rw [Real.log_one]; linarith only [second_rate])
  refine ⟨c,hc,n₀,?_⟩
  intro n hn k hk
  let m := 2*n
  have rat : (k:ℝ) ≤ 533/4000*(2*n) := by
    have h : (4000:ℝ)*k ≤ 533*(2*n) := by exact_mod_cast hk
    linarith
  refine (div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) (Nat.cast_nonneg _)).trans (H n hn k rat)
  apply Real.sSup_le _ (worst_moment_nonneg ..)
  rintro _ ⟨F,hF,rfl⟩
  refine (le_trans ?_ (diagonal_le hF))
  apply sum_le_sum
  intro d hd
  have val := ZMod.val_natCast_of_lt (mem_range.mp (mem_erase.mp hd).2)
  have eq := char_eq m r (d:ZMod (2^m))
  rw [val] at eq
  change shorFourierCoeff m r (d:ℕ)^2*(freqCosProd m F d)^2 ≤ ‖shorCharFunc (generator r) (2^m) d‖^2*(freqCosProd m F d)^2
  simp only [← eq,Complex.norm_real,Real.norm_eq_abs,sq_abs,le_refl]

/-- At density 487/1000 every normalized complex labelled recovery obeys the diagonal
or Young-product obstruction for `1/p + 1/q = 3/2`. Extended nonnegative reals give
the diagonal its infinite value when recovery vanishes at a positive input amplitude. -/
theorem preconditioned_young_ceiling_487_over_1000 :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      let m := 1000*t
      let F := mechanicalMask 487 1000 t
      let A := fun d : ZMod (2^m) => freqCosProd m F d.val
      let B := fun d : ZMod (2^m) => freqCosProd m (range m \ F) d.val
      ∀ {κ : Type*} [Fintype κ] (shift : κ → ZMod (2^m)) (Λ : κ → ℝ) (H : κ → ℂ),
        RecoveryBudget Λ H → ∑ i, Λ i = 1 → ∀ p ∈ Set.Icc (1:ℝ) 2, ∀ q : ℝ, 1/p+1/q=3/2 →
        let D := fun d => ENNReal.ofReal (A d)/ENNReal.ofReal ‖labelledSymbol shift H d‖
        let E := fun d => B d*‖labelledSymbol shift (fun i => Λ i) d‖
        ENNReal.ofReal ((2:ℝ)^((m:ℝ)/2)) < ∑ d, D d^2 ∨
          ENNReal.ofReal ((2:ℝ)^((1+1/10000:ℝ)*m)) ≤ (∑ d, D d^p)^(2/p)*ENNReal.ofReal (gridNorm (1/q) E) := by
  obtain ⟨t₀,step⟩ := preconditioned_young_ceiling_487_reciprocal_grid
  refine ⟨t₀,?_⟩
  intro t ht
  let m := 1000*t
  let F := mechanicalMask 487 1000 t
  let A (d : ZMod (2^m)) := freqCosProd m F d.val
  let B (d : ZMod (2^m)) := freqCosProd m (range m \ F) d.val
  dsimp only
  intro κ _ shift Λ H budget mass p hp q hq
  let h (d) := ‖labelledSymbol shift H d‖
  let D (d) := ENNReal.ofReal (A d)/ENNReal.ofReal (h d)
  let E (d) := B d*‖labelledSymbol shift (fun i => Λ i) d‖
  change ENNReal.ofReal ((2:ℝ)^((m:ℝ)/2)) < ∑ d, D d^2 ∨
    ENNReal.ofReal ((2:ℝ)^((1+1/10000:ℝ)*m)) ≤ (∑ d, D d^p)^(2/p)*ENNReal.ofReal (gridNorm (1/q) E)
  by_cases good : ∀ d, 0 < A d → 0 < h d
  · have pp : 0 < p := zero_lt_one.trans_le hp.1
    have hu : (2/p) ∈ Set.Icc (1:ℝ) 2 := ⟨(one_le_div pp).mpr hp.2,
      (div_le_iff₀ pp).mpr (by linarith only [hp.1])⟩
    have ve : 1/q=(3-2/p)/2 := by linear_combination hq
    have hv : (1/q) ∈ Set.Icc (2-2/p) 1 := by rw [ve]; constructor <;> linarith only [hu.1,hu.2]
    have pr : 2/(2/p)=p := by field_simp
    have a0 (d) : 0 ≤ A d := prod_nonneg fun _ _ => abs_nonneg _
    have d0 (d) : 0 ≤ A d/h d := div_nonneg (a0 d) (norm_nonneg _)
    have eq (d) : D d = ENNReal.ofReal (A d/h d) := by
      rcases (a0 d).eq_or_lt with he|he
      · simp [D,← he]
      · exact (ENNReal.ofReal_div_of_pos (good d he)).symm
    have out := step t ht shift Λ H budget mass good (2/p) hu (1/q) hv
    change (2:ℝ)^((m:ℝ)/2) < ∑ d, (A d/h d)^2 ∨
      (2:ℝ)^((1+1/10000:ℝ)*m) ≤ (∑ d, (A d/h d)^(2/(2/p)))^(2/p)*gridNorm (1/q) E at out
    rcases out with diag|young
    · left
      simp_rw [eq,← ENNReal.ofReal_pow (d0 _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr diag
    · right
      simp_rw [eq,ENNReal.ofReal_rpow_of_nonneg (d0 _) pp.le]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => Real.rpow_nonneg (d0 d) _)]
      have nn := sum_nonneg (s := univ) (fun d _ => Real.rpow_nonneg (d0 d) p)
      rw [ENNReal.ofReal_rpow_of_nonneg nn (by positivity),← ENNReal.ofReal_mul (Real.rpow_nonneg nn _)]
      rw [pr] at young
      exact ENNReal.ofReal_le_ofReal young
  · left
    push Not at good
    obtain ⟨d,ha,hh⟩ := good
    have he : h d = 0 := le_antisymm hh (norm_nonneg _)
    have inf : D d=⊤ := by
      dsimp only [D]; rw [he,ENNReal.ofReal_zero,ENNReal.div_zero (ENNReal.ofReal_pos.mpr ha).ne']
    rw [ENNReal.sum_eq_top.mpr ⟨d,mem_univ d,by rw [inf,ENNReal.top_pow (by decide : (2:ℕ)≠0)]⟩]
    exact ENNReal.ofReal_lt_top

#print axioms complex_twoRecovery_shared_budget_bound
#print axioms oddWindow_halfDensity_mean_tv_ge_seven_over_288
#print axioms shorOrderLaw_diag_sum_formula
#print axioms shorOrderLaw_diag_sum_error
#print axioms dithered_chiSq_eq_diagonal
#print axioms dithered_subgroup_eq_diagonal
#print axioms dithered_half_density_mean_chiSq
#print axioms paired_free_branch_entropy_lower
#print axioms mixedRadix_l2_to_l8_tensor_bound
#print axioms two_digit_eighth_moment_bound
#print axioms four_digit_eighth_moment_bound
#print axioms worst_mask_and_tree_le_return_moment
#print axioms worstMaskMoment_interpolation
#print axioms recovery_energy_four_le_atom
#print axioms mechanical_487_translate_eighth_bound
#print axioms mechanical_487_recovery_atom
#print axioms preconditioned_young_ceiling_487_reciprocal_grid
#print axioms preconditioned_young_ceiling_487_over_1000
#print axioms shared_mask_interpolation_rates
#print axioms simultaneous_clipped_transfer_bounds
#print axioms simultaneous_worst_mask_and_tree_331_over_4000
#print axioms simultaneous_diagonal_533_over_4000

end ShorResearch.SimultaneousAndSharpCeiling
