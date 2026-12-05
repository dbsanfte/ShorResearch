import ShorResearch.SimultaneousAndSharpCeiling
import ShorResearch.WalshL43AndOddWeight

/-!
# Paired masks and block codes for scattered readout

Masks specify queried bits. The free amplitude is the cosine product on the complementary
positions. The inverse doubling traversal reads the stored word from the high bit down.

At the Mersenne order the repeated five-bit pattern gives an exponential gap between
zero shift and the dither mean. On the full odd window, two five-bit certificates
give simultaneous decay through density one sixth for the diagonal and eleven over
125 for adaptive trees. Both expectations average the per-order maximum.
-/

namespace ShorResearch.BlockCodeSimultaneousAndDitherGap

open Finset SingleWalshReadout ReadoutPhaseTransition PreconditionedCeiling
  SimultaneousAndSharpCeiling ScatteredReadout

open private blocks word_runs block_counts free_four mask_moment sum_grid wordValue digit spectral_energy
  overlap_zero orthogonal from ShorResearch.PreconditionedCeiling
open private maskWord mask_length mask_count sum_marginal_mul chi_eq wave tri wave_sub shor_signed cylinder_wave
  returnCoeff bitAverage avg_sum_phase marginal_cylinder window_mem norm_bitAverage from
  ShorResearch.ReadoutPhaseTransition
open private branchWeight information wordInformation free_entropy information_step branch_weight_sum
  weighted_interpolation value_mask matrix_cauchy cut_line factor_word window_order value_nonneg value_append
  value_period worst_moment_nonneg node grid_cos_bounds envelope word_envelope sampled_rows testRange
  test_range_sound divisor_budget pow_exp_form diagonal_le from ShorResearch.SimultaneousAndSharpCeiling
open private law_mass law_nonneg coeff grid_sum cutCoeff cut_nonneg cut_le_one coeff_nonneg sum_blocks generator
  generator_order coeff_column char_eq char_sum window_card from ShorResearch.SingleWalshReadout
open private fejer_lower single_peak lift lift_split lift_digit signDigit from
  ShorResearch.UniformWalshAndHybridBasis
open private cell_mem_bound cyclic_tone from ShorResearch.WalshL43AndOddWeight
open private residueChar residueChar_nat residueChar_conj normSq_sum from ShorResearch.WhiteBoxAlgebraBarriers

/-- The queried positions of the repeated five-bit half-register. -/
def repeatedMask (t : ℕ) : Finset ℕ :=
  (range (5*t)).filter fun j => j % 5 = 2 ∨ j % 5 = 4

/-- Copy a set of bit positions into both halves of a register. -/
def pairedMask (n : ℕ) (F : Finset ℕ) : Finset ℕ := F ∪ F.image (· + n)

private theorem repeated_mechanical (t : ℕ) : repeatedMask t = mechanicalMask 2 5 t := by
  ext j
  simp only [repeatedMask, mechanicalMask, mem_filter, mem_range]
  have h := Nat.mod_lt j (by decide : 0 < 5)
  interval_cases e : j % 5 <;> omega

/-- The two copies occupy disjoint halves and each has two queried bits per period. -/
theorem repeated_mask_card (t : ℕ) :
    (repeatedMask t).card = 2*t ∧ (pairedMask (5*t) (repeatedMask t)).card = 4*t := by
  have h := (repeated_mechanical t) ▸ mechanicalMask_card (a := 2) (b := 5) (by decide) (by decide) t
  refine ⟨h, ?_⟩
  have hd : Disjoint (repeatedMask t) ((repeatedMask t).image (· + 5*t)) := by
    rw [Finset.disjoint_left]
    intro j hj h'
    obtain ⟨i, _, rfl⟩ := mem_image.mp h'
    have := mem_range.mp (mem_filter.mp hj).1
    omega
  rw [pairedMask, card_union_of_disjoint hd, card_image_of_injective _ (add_left_injective _), h]
  omega

/-- The one-free and two-free runs contribute factors of three halves and eleven eighths. -/
theorem repeated_00101_fourth_moment (t : ℕ) :
    ∑ d : ZMod (2^(5*t)), (freqCosProd (5*t) (repeatedMask t) d.val)^4 =
      (2:ℝ)^(2*t) * (33/64)^t := by
  have hF : repeatedMask t ⊆ range (5*t) := filter_subset ..
  obtain ⟨l, hl⟩ := word_runs (a := 2) (b := 5) (by decide) (by decide) (by decide) (by decide) t
  rw [← repeated_mechanical] at hl
  obtain ⟨hq, hc, hm⟩ := block_counts l
  rw [← hl, mask_count, filter_mem_eq_inter, inter_eq_right.mpr hF, (repeated_mask_card t).1] at hq
  rw [← hl, mask_length] at hm
  have he := mask_moment false _ _ 4 hF
  simp only [Bool.false_eq_true, ite_false] at he
  rw [sum_grid _ (fun i => freqCosProd (5*t) (repeatedMask t) i^4), ← he, hl, free_four,
    show l.count false = t by omega, show l.count true = t by omega, pow_mul, ← mul_pow, ← mul_pow]
  norm_num

/-- A cosine-weighted free transition halves the conditional sine-square moment. -/
theorem second_free_branch_sin_sq_avg (x : ℝ) :
    Real.cos (Real.pi*x/2)^2 * Real.sin (Real.pi*(x/2))^2 +
    Real.sin (Real.pi*x/2)^2 * Real.sin (Real.pi*((x+1)/2))^2 =
    Real.sin (Real.pi*x)^2/2 := by
  rw [show Real.pi*((x+1)/2) = Real.pi*x/2+Real.pi/2 by ring, Real.sin_add_pi_div_two,
    show Real.pi*(x/2) = Real.pi*x/2 by ring,
    show Real.sin (Real.pi*x) = 2*Real.sin (Real.pi*x/2)*Real.cos (Real.pi*x/2) by
      rw [← Real.sin_two_mul]; congr 1; ring]
  ring

private theorem free_step {l : List Bool} {f : ℝ → ℝ} (hf : ∀ x, f x ≤ wordInformation l x)
    (x : ℝ) :
    branchWeight false x*f (x/2) + branchWeight false (x+1)*f ((x+1)/2) +
      Real.log 2*Real.sin (Real.pi*x)^2 ≤ wordInformation (false::l) x := by
  rw [information_step]
  simp only [Bool.false_eq_true, ite_false, div_one]
  rw [add_assoc ( _ + _)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hf _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (hf _) (sq_nonneg _))) (free_entropy x)

private theorem information_quarter (l : List Bool) (x : ℝ) :
    (blocks l).length * Real.log 2/4 ≤ wordInformation (blocks l) x := by
  induction l generalizing x with
  | nil => simp [blocks, wordInformation, wordValue, information]
  | cons b l ih =>
    let L := (blocks l).length * Real.log 2/4
    let s (y : ℝ) := Real.sin (Real.pi*y)^2
    have w (y : ℝ) : branchWeight false y + branchWeight false (y+1) = 1 := branch_weight_sum false y
    have avg (y : ℝ) : branchWeight false y*s (y/2) + branchWeight false (y+1)*s ((y+1)/2)
        = s y/2 := by
      simpa [s, branchWeight, digit, sq_abs, show Real.pi*(y+1)/2=Real.pi*y/2+Real.pi/2 by ring,
        Real.cos_add_pi_div_two] using second_free_branch_sin_sq_avg y
    have one (y : ℝ) : L+Real.log 2*s y ≤ wordInformation (false::blocks l) y := by
      have h := free_step ih y
      change branchWeight false y*L + branchWeight false (y+1)*L + _ ≤ _ at h
      rwa [← add_mul, w, one_mul] at h
    have two (y : ℝ) : L+3/2*Real.log 2*s y ≤ wordInformation (false::false::blocks l) y := by
      have h := free_step one y
      change _ + _ + Real.log 2*s y ≤ _ at h
      linarith only [h, congrArg (· * L) (w y), congrArg (Real.log 2 * ·) (avg y)]
    have sumS : s (x/2) + s ((x+1)/2) = 1 := by
      simp only [s, show Real.pi*((x+1)/2) = Real.pi*(x/2)+Real.pi/2 by ring,
        Real.sin_add_pi_div_two, Real.sin_sq_add_cos_sq]
    cases b <;> simp only [blocks, List.length_cons, Nat.cast_add_one] <;> rw [information_step] <;>
      simp [branchWeight, digit, information] <;> dsimp [L] at one two <;>
      linarith only [one (x/2), one ((x+1)/2), two (x/2), two ((x+1)/2),
        congrArg (Real.log 2 * ·) sumS]

/-- If every query starts a run of one or two free bits, the expected free-branch information
is at least a quarter bit per register bit. The word is in inverse doubling order. -/
theorem second_free_branch_entropy_m_over_four {m : ℕ} {F : Finset ℕ} (hF : F ⊆ range m)
    (hruns : ∃ l, maskWord F m = blocks l) :
    (m:ℝ)/4 ≤ -2 * ∑ d ∈ range (2^m),
      (freqCosProd m F d^2/(2:ℝ)^F.card) * (Real.log (freqCosProd m F d)/Real.log 2) := by
  obtain ⟨l, hl⟩ := hruns
  have h := information_quarter l 0
  rw [← hl, wordInformation, mask_length, mask_count, filter_mem_eq_inter, inter_eq_right.mpr hF] at h
  simp only [add_zero, value_mask, information, Real.log_pow] at h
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

/-- A lower mechanical word with one or two free bits per query has at least a quarter
bit of free-branch information per register bit. -/
theorem mechanical_free_entropy_m_over_four {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₂ : 2*a ≤ b) (h₃ : b ≤ 3*a) (t : ℕ) :
    let m := b*t
    let F := mechanicalMask a b t
    (m:ℝ)/4 ≤ -2 * ∑ d ∈ range (2^m),
      (freqCosProd m F d^2/(2:ℝ)^F.card) * (Real.log (freqCosProd m F d)/Real.log 2) :=
  second_free_branch_entropy_m_over_four (filter_subset ..) (word_runs hb ha h₂ h₃ t)

/-- The cubic four-thirds moment and every nonempty digit-set spectral test bound collision
mass on opposite sides. The latter holds for an arbitrary nonempty test set. -/
theorem recovery_energy_forces_collision_mass {Q : ℕ} [NeZero Q] (p : ZMod Q → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hm : ∑ z, p z = 1) (V : Finset (ZMod Q)) (hV : V.Nonempty) :
    (∑ z, p z^((4:ℝ)/3))^3 ≤ ∑ z, p z^2 ∧
      ∑ z, p z^2 ≤ ∑ d, spectralWeight V d * ‖lawSymbol p d‖^2 := by
  constructor
  · have h := weighted_interpolation univ (fun _ : ZMod Q => (1:ℝ)) p (by simp) hp
      (s := 2) (t := 1) (θ := 1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [hm] at h
    have hn : 0 ≤ ∑ z, p z^2 := sum_nonneg fun _ _ => sq_nonneg _
    have hc := pow_le_pow_left₀ (sum_nonneg fun z _ => Real.rpow_nonneg (hp z) _) h 3
    rwa [← Real.rpow_mul_natCast hn, show (1/3:ℝ)*(3:ℕ)=1 by norm_num, Real.rpow_one] at hc
  · have e := spectral_energy id (fun z => (p z : ℂ)) V
    simp only [id_eq, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.ofReal_inj] at e
    change _ ≤ ∑ d, spectralWeight V d * ‖labelledSymbol id (fun z => (p z : ℂ)) d‖^2
    rw [e]
    apply sum_le_sum
    intro z _
    have h := single_le_sum (f := fun y => p z*p y*overlap V (z-y))
      (fun y _ => mul_nonneg (mul_nonneg (hp z) (hp y)) (by unfold overlap; positivity)) (mem_univ z)
    simpa [overlap_zero hV, sq] using h

private theorem peak_mass {n : ℕ} (hn : 2 ≤ n) :
    let M := 2^n
    let S := (range (M/4)).image (fun j => M*j+j)
    S ⊆ range (2^(2*n)) ∧ 1/5 ≤ ∑ y ∈ S, shorOrderLaw (2*n) (M-1) y := by
  let M := 2^n
  let Q := 2^(2*n)
  let r := M-1
  have hM : M = 4*2^(n-2) := by
    change 2^n = 2^2 * 2^(n-2)
    rw [← pow_add]; congr 1; omega
  have h4 : 4 ≤ M := by rw [hM]; have := Nat.two_pow_pos (n-2); omega
  have hQ : Q = M*M := by simp [Q,M,two_mul,pow_add]
  have hr : 0 < r := by dsimp [r]; omega
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have qp : 0 < (Q:ℝ) := by dsimp [Q]; positivity
  have mr : (r:ℝ) = M-1 := by exact_mod_cast (Nat.cast_sub (R := ℤ) (by omega : 1 ≤ M))
  have qr : (Q:ℝ) = (M:ℝ)*M := by exact_mod_cast hQ
  have hinj : Function.Injective (fun j : ℕ => M*j+j) := by
    intro i j he
    change M*i+i=M*j+j at he
    rw [← Nat.succ_mul, ← Nat.succ_mul] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) he
  constructor
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hj' : j+1 ≤ M := by have := mem_range.mp hj; change j < M/4 at this; omega
    apply mem_range.mpr
    change M*j+j < Q
    rw [hQ]
    calc
      _ < M*j+M := by omega
      _ = M*(j+1) := (Nat.mul_succ ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hj'
  · change 1/5 ≤ ∑ y ∈ (range (M/4)).image _, shorOrderLaw (2*n) r y
    rw [sum_image hinj.injOn]
    have point (j : ℕ) (hj : j ∈ range (M/4)) :
        (4/5:ℝ) ≤ r * shorOrderLaw (2*n) r (M*j+j) := by
      have hjr : 4*j ≤ r := by have := mem_range.mp hj; dsimp [r]; omega
      have hj' : (4:ℝ)*j ≤ r := by exact_mod_cast hjr
      let x := -(j:ℝ)/r
      have hx : |x| ≤ 1/4 := by
        rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j)) rp.le)]
        rw [neg_div, neg_neg]; apply (div_le_iff₀ rp).mpr; linarith
      have arg : x/Q = ((M*j+j:ℕ):ℝ)/Q-(j:ℝ)/r := by
        dsimp [x]; push_cast; field_simp; rw [mr,qr]; ring
      have h := fejer_lower (Q := Q) (Nat.two_pow_pos _) hx (by norm_num)
      rw [arg] at h
      exact le_trans (by norm_num) (h.trans (single_peak hr j (M*j+j)))
    have h := sum_le_sum point
    simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h
    have count : M/4*4 = M := by rw [hM]; omega
    have count' : ((M/4:ℕ):ℝ)*4 = M := by exact_mod_cast count
    apply le_of_mul_le_mul_left (a := (r:ℝ)) _ rp
    linarith only [h,count',mr]

private theorem peak_bits {n j : ℕ} (hj : j < 2^n) {F : Finset ℕ} (hF : F ⊆ range n) :
    readBits (pairedMask n F) (2^n*j+j) = pairedMask n (readBits F j) := by
  ext i
  by_cases hi : i < n
  · have aux (S : Finset ℕ) : i ∉ S.image (· + n) := by
      intro h; obtain ⟨a,_,e⟩ := mem_image.mp h; omega
    simp [readBits, pairedMask, aux, Nat.testBit_two_pow_mul_add _ hj, hi]
  · have off : i ∉ F := fun h => hi (mem_range.mp (hF h))
    simp only [readBits, pairedMask, mem_filter, mem_union, off, false_or, false_and,
      Nat.testBit_two_pow_mul_add _ hj, ite_eq_right hi, mem_image]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩, h⟩
      exact ⟨a, ⟨ha, by simpa using h⟩, rfl⟩
    · rintro ⟨a,⟨ha,h⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩, by simpa using h⟩

/-- At the Mersenne order, paired readout detects the family of peaks with identical halves. -/
theorem mersenne_zero_shift_chiSq_lower (t : ℕ) (ht : 1 ≤ t) :
    (2:ℝ)^(2*t)/25 ≤ 1 + marginalChiSq (2*(5*t)) (shorOrderLaw (2*(5*t)) (2^(5*t)-1))
      (pairedMask (5*t) (repeatedMask t)) := by
  let n := 5*t
  let M := 2^n
  let F := repeatedMask t
  let G := pairedMask n F
  let S := (range (M/4)).image (fun j => M*j+j)
  let T := F.powerset.image (pairedMask n)
  let p := shorOrderLaw (2*n) (M-1)
  have hF : F ⊆ range n := filter_subset ..
  have hT : T ⊆ G.powerset := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hw) (image_subset_image (mem_powerset.mp hw)))
  obtain ⟨hs, hm⟩ := peak_mass (n := n) (by dsimp [n]; omega)
  have mass : 1/5 ≤ ∑ v ∈ T, marginalProb (2*n) p G v := by
    have hh := sum_marginal_mul (2*n) p G (fun v => if v ∈ T then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, inter_eq_right.mpr hT] at hh
    rw [hh, ← sum_filter]
    refine hm.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => law_nonneg ..))
    intro y hy
    refine mem_filter.mpr ⟨hs hy,?_⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hj' : j < M := by have := mem_range.mp hj; change j < M/4 at this; omega
    rw [show readBits G (M*j+j) = _ from peak_bits hj' hF]
    exact mem_image_of_mem _ (mem_powerset.mpr (filter_subset ..))
  have card : (T.card:ℝ) ≤ (2:ℝ)^(2*t) := by
    exact_mod_cast (card_image_le.trans_eq (card_powerset F)).trans_eq (congrArg (2^·) (repeated_mask_card t).1)
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (marginalProb (2*n) p G)
  simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at cs
  have low := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/5) mass 2).trans cs
  have sub := sum_le_sum_of_subset_of_nonneg hT (fun v _ _ => sq_nonneg (marginalProb (2*n) p G v))
  have hh := low.trans (mul_le_mul card sub (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  change _ ≤ 1 + marginalChiSq (2*n) p G
  rw [chi_eq _ _ (law_mass ..), show G.card = 4*t from (repeated_mask_card t).2,
    show 4*t = 2*t + 2*t by omega, pow_add]
  nlinarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2^(2*t) by positivity)]

open WalshL43AndOddWeight

-- A queried high digit is pinned to zero and renormalized by two.
private theorem word_polynomial (l : List Bool) :
    ∃ g : ℕ → ℂ, ∀ x : ℝ, ‖lift (2^l.length) g x‖ = wordValue false l x := by
  induction l with
  | nil =>
    exact ⟨fun _ => 1, by simp [lift, ReadoutLowerBounds.phase, wordValue]⟩
  | cons b l ih =>
    obtain ⟨g,hg⟩ := ih
    let N := 2^l.length
    let v (j : ℕ) : ℂ := if b then (if j=0 then 2 else 0) else signDigit false j
    let f (y : ℕ) := g (y%N)*v (y/N)
    have pn : 0 < N := Nat.two_pow_pos _
    have split (a : ℕ) (ha : a < N) (j : ℕ) (_ : j < 2) : f (a+j*N) = g a*v j := by
      simp [f, Nat.mod_eq_of_lt ha, Nat.add_mul_div_right _ _ pn, Nat.div_eq_of_lt ha]
    refine ⟨f, fun x => ?_⟩
    have h := lift_split (by decide : 0 < 2) pn split 0 0 x
    simp only [Nat.zero_mul,Nat.cast_zero,zero_add,Nat.cast_ofNat] at h
    rw [List.length_cons,pow_succ', h, norm_mul, hg, wordValue, mul_comm]
    congr 1
    cases b
    · exact lift_digit false x
    · simp [v, lift, ReadoutLowerBounds.phase, digit]

private theorem word_cell_four (l : List Bool) :
    ∃ E : ℕ → ℝ, (∀ i, 0 ≤ E i) ∧
      (∀ (j : ℕ), j < 2^l.length → ∀ x ∈ Set.Icc (0:ℝ) 1, wordValue false l (j+x)^4 ≤ E j) ∧
      ∑ j ∈ range (2^l.length), E j ≤ ((l.length:ℝ)+3)^4 *
        ∑ i ∈ range (2^l.length), wordValue false l i^4 := by
  let n := l.length
  let M := 2^n
  obtain ⟨f,hf⟩ := word_polynomial l
  let g (z : ZMod M) := f z.val
  have liftEq (x : ℝ) : lift M (fun y => g y) x = lift M f x := by
    unfold lift
    congr 1
    exact sum_congr rfl fun y hy => by simp [g,ZMod.val_natCast_of_lt (mem_range.mp hy)]
  have off (j : ZMod M) (x : ℝ) : ‖shiftedFourierCoeff n g j x‖ = wordValue false l (j.val+x) := by
    change ‖lift M _ _‖ = _
    rw [liftEq, hf]
  have on (j : ZMod M) : ‖fourierCoeff n g j‖ = wordValue false l j.val := by
    rw [← hf, ← liftEq]
    congr 1
    unfold fourierCoeff coeff lift
    rw [grid_sum]
    congr 1
    apply sum_congr rfl
    intro y _
    congr 1
    rw [AddChar.map_neg_eq_inv, cyclic_tone]
    unfold ReadoutLowerBounds.phase
    rw [← Complex.exp_neg]
    congr 1
    dsimp [M]
    push_cast
    ring
  let E (j : ℕ) := fourierCellSup n g (j:ℕ)^4
  refine ⟨E, fun _ => by dsimp [E]; positivity, ?_, ?_⟩
  · intro j hj x hx
    have h := cell_mem_bound g (j:ℕ) hx
    rw [off, ZMod.val_natCast_of_lt hj] at h
    exact pow_le_pow_left₀ (value_nonneg ..) h 4
  · have h := walsh_dirichlet_shift_lp_bound n g (p := 4) (by norm_num)
    simp_rw [on, Real.rpow_ofNat] at h
    have nn : 0 ≤ ∑ j : ZMod M, fourierCellSup n g j^4 := sum_nonneg fun _ _ => by positivity
    have nn' : 0 ≤ ∑ j : ZMod M, wordValue false l j.val^4 := sum_nonneg fun _ _ => by positivity
    have H := pow_le_pow_left₀ (Real.rpow_nonneg nn _) h 4
    rw [mul_pow, ← Real.rpow_mul_natCast nn, ← Real.rpow_mul_natCast nn'] at H
    rw [show (1/4:ℝ)*(4:ℕ)=1 by norm_num, Real.rpow_one, Real.rpow_one] at H
    have e : ∑ i : ZMod M, E i.val = ∑ i : ZMod M, fourierCellSup n g i^4 := by simp [E]
    rw [← e, sum_grid M E, sum_grid M (fun i => wordValue false l i ^ 4)] at H
    exact H

private theorem paired_word {n : ℕ} {F : Finset ℕ} (hF : F ⊆ range n) :
    maskWord (pairedMask n F) (2*n) = maskWord F n ++ maskWord F n := by
  let G := pairedMask n F
  have lo (j : ℕ) (hj : j < n) : j ∈ G ↔ j ∈ F := by
    have h : j ∉ F.image (· + n) := by intro e; obtain ⟨i,_,rfl⟩ := mem_image.mp e; omega
    simp [G,pairedMask,h]
  have hi (j : ℕ) : n+j ∈ G ↔ j ∈ F := by
    have h : n+j ∉ F := fun hj => by have := mem_range.mp (hF hj); omega
    simp only [G, pairedMask, mem_union, h, false_or]
    simp [add_comm n j]
  have base (s : ℕ) (hs : s ≤ n) : maskWord G s = maskWord F s := by
    induction s with
    | zero => rfl
    | succ s ih => simp only [maskWord, lo s (by omega), ih (by omega)]
  have step (s : ℕ) : maskWord G (n+s) = maskWord F s ++ maskWord F n := by
    induction s with
    | zero => simpa only [Nat.add_zero,maskWord,List.nil_append] using base n le_rfl
    | succ s ih =>
      change decide (n+s ∈ G) :: maskWord G (n+s) = decide (s ∈ F) :: (maskWord F s ++ maskWord F n)
      simp only [hi, ih]
  simpa only [two_mul] using step n

/-- Every Mersenne order of half-register width at least two belongs to the odd window. -/
theorem mersenne_mem_oddOrders {n : ℕ} (hn : 2 ≤ n) : 2^n-1 ∈ oddOrders n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  have p := Nat.two_pow_pos s
  simp only [oddOrders,mem_filter,mem_Ioc,show 2+s-1=1+s by omega, pow_add, pow_one]
  constructor
  · norm_num; omega
  · exact ⟨2*2^s-1, by norm_num; omega⟩

private theorem paired_diagonal {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) (F : Finset ℕ)
    (hF : F ⊆ range n) :
    ∑ d ∈ (univ : Finset (ZMod (2^(2*n)))).erase 0,
      shorFourierCoeff (2*n) r d^2 * freqCosProd (2*n) (pairedMask n F) d.val^2 ≤
        4*((n:ℝ)+3)^2 * ∑ i ∈ range (2^n), freqCosProd n F i^4 := by
  let m := 2*n
  let M := 2^n
  let l := maskWord F n
  have hl : l.length=n := mask_length ..
  let A (i : ℕ) := wordValue false l i
  let S := ∑ i ∈ range M, A i^4
  obtain ⟨E,hE,cell,total⟩ := word_cell_four l
  rw [hl] at cell total
  have grid : M*M=2^m := by simp [M,m,two_mul,pow_add]
  have bound (i j : ℕ) (hi : i < M) (hj : j < M) : i+j*M < 2^m := by
    rw [← grid]
    calc
      _ < M+j*M := by omega
      _ = (j+1)*M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  let w (ij : ℕ × ℕ) := cutCoeff m r (ij.1+ij.2*M:ℕ)
  let G := pairedMask n F
  let f (ij : ℕ × ℕ) := freqCosProd m G (ij.1+ij.2*M)^2
  have rr := (mem_Ioc.mp (mem_filter.mp hr).1).1
  have rp := (Nat.two_pow_pos _).trans rr
  have hd : M.Coprime r := (Nat.coprime_two_left.mpr (mem_filter.mp hr).2).pow_left _
  have half : M ≤ 2*r := by
    have h : M = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
    omega
  have row (i : ℕ) (hi : i < M) : ∑ j ∈ range M, w (i,j) ≤ 4 := by
    simpa only [w,Nat.mul_comm M] using cut_line (v := i) rp half hd
      (fun j hj => by simpa only [Nat.mul_comm M] using bound i j hi hj)
  have col (j : ℕ) (hj : j < M) : ∑ i ∈ range M, w (i,j) ≤ 4 := by
    simpa only [w,one_mul,Nat.add_comm (j*M)] using cut_line (D := 1) (v := j*M) rp half
      (Nat.coprime_one_left _) (fun i hi => by simpa only [one_mul,Nat.add_comm (j*M)] using bound i j hi hj)
  have point (i : ℕ) (hi : i < M) (j : ℕ) (hj : j < M) : f (i,j)^2 ≤ A i^4 * E j := by
    change (freqCosProd (2*n) G (i+j*2^n)^2)^2 ≤ _
    rw [factor_word G l l (paired_word hF) hl]
    have hx : ((i:ℝ)/2^n) ∈ Set.Icc 0 1 := ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hi.le)⟩
    calc
      _ = A i^4 * wordValue false l (j+i/2^n)^4 := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cell j hj _ hx) (by positivity)
  have mat := matrix_cauchy w f (fun i => A i^4) E (fun _ => cut_nonneg ..) (fun _ => by positivity)
    hE row col point
  let L (d : ZMod (2^m)) := cutCoeff m r d * freqCosProd m G d.val^2
  have dom (d : ZMod (2^m)) (hd' : d ∈ univ.erase 0) :
      shorFourierCoeff m r d^2 * freqCosProd m G d.val^2 ≤ L d := by
    have eq : cutCoeff m r d = shorFourierCoeff m r d := by simp [cutCoeff,(mem_erase.mp hd').1]
    have u := cut_le_one m r d
    rw [eq] at u
    dsimp only [L]
    rw [eq, sq (shorFourierCoeff ..)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left u (coeff_nonneg m r d)
  have split : (∑ d, L d) = ∑ i ∈ range M, ∑ j ∈ range M, w (i,j)*f (i,j) := by
    rw [grid_sum]
    trans ∑ i ∈ range (M*M), L (i:ℕ)
    · exact congrArg (fun N => ∑ i ∈ range N, L (i:ℕ)) grid.symm
    rw [sum_blocks M M]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp only [L,w,f,ZMod.val_natCast_of_lt (bound i j (mem_range.mp hi) (mem_range.mp hj))]
  have h := mat.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left total
    (show 0 ≤ S from sum_nonneg fun _ _ => by positivity)) (by norm_num : (0:ℝ) ≤ 16))
  have sqb : (∑ d, L d)^2 ≤ (4*((n:ℝ)+3)^2*S)^2 := by
    rw [split]; convert h using 1; dsimp only [S,A,M]; ring
  have ss : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have lb : (∑ d, L d) ≤ 4*((n:ℝ)+3)^2*S := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) sqb
  change _ ≤ 4*((n:ℝ)+3)^2 * _
  have e : S = ∑ i ∈ range M, freqCosProd n F i^4 := by simp only [S,A,l,value_mask]
  rw [← e]
  exact (sum_le_sum dom).trans ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    (fun d _ _ => mul_nonneg (cut_nonneg ..) (sq_nonneg _))).trans lb)

private theorem paired_subset {n : ℕ} {F : Finset ℕ} (hf : F ⊆ range n) :
    pairedMask n F ⊆ range (2*n) := by
  apply union_subset (hf.trans (range_mono (by omega)))
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (by have := mem_range.mp (hf hj); omega)

/-- The subgroup-dither mean loses an exponential factor at the paired Mersenne mask. -/
theorem mersenne_paired_mask_subgroup_dither_gap (t : ℕ) (ht : 1 ≤ t) :
    let n := 5*t
    let r := 2^n-1
    let m := 2*n
    let F := pairedMask n (repeatedMask t)
    ((∑ j ∈ range (4*2^n), marginalChiSq m (fun y => shorOrderLaw m r
      ((y : ZMod (2^m)) + j*(2^(m-(n+2)) : ℕ)).val) F) / (4*(2:ℝ)^n)) * (64/33)^t ≤
        100*((n:ℝ)+3)^2 * (1+marginalChiSq m (shorOrderLaw m r) F) := by
  dsimp only
  let n := 5*t
  let F := repeatedMask t
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hr := mersenne_mem_oddOrders hn
  have hf : F ⊆ range n := filter_subset ..
  have hg := paired_subset hf
  rw [dithered_subgroup_eq_diagonal hn hr _ hg]
  have h := paired_diagonal hn hr F hf
  have moment := repeated_00101_fourth_moment t
  rw [sum_grid _ (fun i => freqCosProd (5*t) (repeatedMask t) i^4)] at moment
  rw [moment] at h
  have H := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (64/33)^t by positivity)
  have c : ((33:ℝ)/64)^t * (64/33)^t = 1 := by rw [← mul_pow]; norm_num
  have H' : _ ≤ 4*((n:ℝ)+3)^2*2^(2*t) := H.trans_eq (by simp only [mul_assoc, c, mul_one])
  apply H'.trans
  have hlow := mul_le_mul_of_nonneg_left (mersenne_zero_shift_chiSq_lower t ht)
    (show (0:ℝ) ≤ 100*((n:ℝ)+3)^2 by positivity)
  linarith only [hlow]

/-- Mean marginal chi-square over all additive register translations. -/
noncomputable def ditheredChiSq (m : ℕ) (p : ℕ → ℝ) (F : Finset ℕ) : ℝ :=
  (∑ b : ZMod (2^m), marginalChiSq m (fun y => p ((y:ZMod (2^m))+b).val) F)/(2:ℝ)^m

/-- Full additive dither and subgroup dither share the Mersenne diagonal, giving the same
exponential gap from the unshifted law at queried density two fifths. -/
theorem mersenne_paired_mask_dither_gap (t : ℕ) (ht : 1 ≤ t) :
    let n := 5*t
    let m := 2*n
    let r := 2^n-1
    let F := pairedMask n (repeatedMask t)
    ditheredChiSq m (shorOrderLaw m r) F * (64/33)^t ≤
      100*((n:ℝ)+3)^2 * (1+marginalChiSq m (shorOrderLaw m r) F) := by
  dsimp only
  let n := 5*t
  let m := 2*n
  let r := 2^n-1
  let F := pairedMask n (repeatedMask t)
  let p (y : ZMod (2^m)) := shorOrderLaw m r y.val
  have pm : ∑ y,p y = 1 := (sum_grid _ _).trans (law_mass m r)
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hf : F ⊆ range m := paired_subset (filter_subset ..)
  have full := dithered_chiSq_eq_diagonal p pm F hf
  have coeffEq (d : ZMod (2^m)) : lawSymbol p d = (shorFourierCoeff m r d : ℂ) := char_sum m r d
  simp_rw [coeffEq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at full
  have subgroup := dithered_subgroup_eq_diagonal hn (mersenne_mem_oddOrders hn) F hf
  change ditheredChiSq m _ F = _ at full
  rw [full.trans subgroup.symm]
  exact mersenne_paired_mask_subgroup_dither_gap t ht

open OffDiagonalStructure

private theorem wave_char (m : ℕ) (i : ℤ) :
    wave m i = residueChar (2^m) i := by
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · simp [wave,residueChar_nat,WhiteBoxAlgebraBarriers.addChar]
  · simp [wave,residueChar_nat,WhiteBoxAlgebraBarriers.addChar,AddChar.map_neg_eq_inv,
      ← Complex.exp_neg,neg_div]

private theorem char_pow {N : ℕ} [NeZero N] (z : ZMod N) (y : ℕ) :
    residueChar N z ^ y = residueChar N (z*y) := by
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm]

private theorem subgroup_tone (u v : ℕ) (z : ℤ) (b : ZMod (2^v)) :
    wave (u+v) z ^ (b.val*2^u) = residueChar (2^v) ((z:ZMod (2^v))*b) := by
  rw [← ZMod.natCast_zmod_val b, ← char_pow, ← wave_char]
  simp only [ZMod.natCast_zmod_val,wave, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

private theorem complex_shor_law (m r : ℕ) (hr : 0 < r) (y : ℕ) :
    (shorOrderLaw m r y : ℂ) =
      (∑ h ∈ returnWindow (2^m) r, (tri (2^m) r h : ℂ)*wave m (h*r)^y) / 2^m := by
  have h := shor_signed (generator r) (by simpa only [generator_order] using hr) m y
  rw [generator_order] at h
  change shorOrderLaw m r y = _ at h
  rw [h,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  congr 1
  apply Complex.conj_eq_iff_re.mp
  rw [map_sum]
  have negmem (i : ℤ) (hi : i ∈ returnWindow (2^m) r) : -i ∈ returnWindow (2^m) r := by
    simp only [returnWindow,mem_filter,mem_Ioo,neg_mul,abs_neg] at hi ⊢
    exact ⟨⟨by omega, by omega⟩,hi.2⟩
  refine sum_bij' (fun i _ => -i) (fun i _ => -i) negmem negmem
    (fun i _ => neg_neg i) (fun i _ => neg_neg i) ?_
  intro i _
  simp only [map_mul,Complex.conj_ofReal,map_pow,wave_char,residueChar_conj,neg_mul,Int.cast_neg]
  simp [tri,neg_mul]

/-- Physical chi-square at the indicated subgroup translate. The grid width is the sum of the
stride exponent and the subgroup exponent. -/
noncomputable def subgroupChiSq (u v r : ℕ) (F : Finset ℕ) (b : ZMod (2^v)) : ℝ :=
  marginalChiSq (u+v) (fun y => shorOrderLaw (u+v) r
    ((y:ZMod (2^(u+v)))+(b.val*2^u:ℕ)).val) F

private theorem translated_bin (u v r : ℕ) (hr : 0 < r) (F : Finset ℕ) (hF : F ⊆ range (u+v))
    (b : ZMod (2^v)) {V : Finset ℕ} (hV : V ⊆ F) :
    let m := u+v
    let p (y : ℕ) := shorOrderLaw m r ((y:ZMod (2^m))+(b.val*2^u:ℕ)).val
    ((2^F.card*marginalProb m p F V - 1 : ℝ) : ℂ) =
      ∑ h ∈ returns m r, returnCoeff m r F h * wave m (h*r)^(∑ j ∈ V, 2^j) *
        residueChar (2^v) ((h:ZMod (2^v))*r*b) := by
  let m := u+v
  let p (y : ℕ) := shorOrderLaw m r ((y:ZMod (2^m))+(b.val*2^u:ℕ)).val
  let C := cylinderIndicator m F (fun j => decide (j ∈ V))
  let T (h : ℤ) := residueChar (2^v) ((h:ZMod (2^v))*r*b)
  let W (h : ℤ) := wave m (h*r)
  have tone (h : ℤ) (y : ℕ) : W h^((y:ZMod (2^m))+(b.val*2^u:ℕ)).val = W h^y*T h := by
    have z := subgroup_tone u v (h*r) b
    simp only [Int.cast_mul,Int.cast_natCast] at z
    change _ = W h^y*residueChar _ _
    rw [← z]
    change wave m (h*r)^_ = wave m (h*r)^y*wave m (h*r)^_
    rw [wave_char,char_pow,char_pow,char_pow,ZMod.natCast_zmod_val,mul_add,AddChar.map_add_eq_mul]
  have law (y : ℕ) : (p y : ℂ) = (∑ h ∈ returnWindow (2^m) r,
      (tri (2^m) r h:ℂ)*W h^y*T h)/2^m := by
    dsimp only [p]
    rw [complex_shor_law _ _ hr]
    congr 1
    exact sum_congr rfl fun h _ => by change _ * W h^_ = _; rw [tone,mul_assoc]
  let D (h : ℤ) := returnCoeff m r F h * W h^(∑ j ∈ V, 2^j) * T h
  have mass : (2:ℂ)^F.card * (marginalProb m p F V : ℝ) = ∑ h ∈ returnWindow (2^m) r, D h := by
    rw [marginal_cylinder _ _ hV]
    push_cast
    change (2:ℂ)^F.card * (∑ y ∈ range (2^m), (p y:ℂ)*(C y:ℂ)) = _
    simp_rw [law,div_mul_eq_mul_div,sum_mul,sum_div]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro h _
    have ch := cylinder_wave F hF hV (h*r)
    change (2:ℂ)^F.card*(∑ y ∈ range (2^m), (C y:ℂ)*W h^y)/2^m = _ at ch
    dsimp only [D,returnCoeff]
    rw [mul_assoc (tri .. : ℂ) _ _, ← ch]
    simp only [sum_div, mul_div_assoc, mul_sum, sum_mul]
    exact sum_congr rfl fun y _ => by ring
  have hz : (0:ℤ) ∈ returnWindow (2^m) r := window_mem hr (by simp)
  have dz : D 0 = 1 := by norm_num [D,W,T,returnCoeff,tri,wave,bitAverage]
  change ((2^F.card*marginalProb m p F V - 1:ℝ):ℂ) = ∑ h ∈ (returnWindow (2^m) r).erase 0, D h
  push_cast
  rw [mass, ← add_sum_erase _ _ hz, dz]
  ring

/-- Signed differences of two return indices range from minus twice the cutoff to twice the cutoff. -/
def differenceWindow (m r : ℕ) : Finset ℤ :=
  let T : ℤ := ((2^m-1)/r : ℕ)
  Icc (-(2*T)) (2*T)

/-- The queried-set Fourier symbol times the autocorrelation of the complex return amplitudes. -/
noncomputable def ditherAutocorrelation (m r : ℕ) (F : Finset ℕ) (j : ℤ) : ℂ :=
  bitAverage F (wave m (j*r)) * ∑ ab ∈ ((returns m r ×ˢ returns m r).filter
    (fun ab => ab.1-ab.2=j)), returnCoeff m r F ab.1 * starRingEnd ℂ (returnCoeff m r F ab.2)

/-- Mean squared deviation from the uniform mean on a finite cyclic subgroup. -/
noncomputable def subgroupVariance {K : ℕ} [NeZero K] (X : ZMod K → ℝ) : ℝ :=
  (∑ b, (X b - (∑ a, X a)/K)^2) / K

private theorem diff_mem {m r : ℕ} (hr : 0 < r) {x y : ℤ} (hx : x ∈ returns m r)
    (hy : y ∈ returns m r) : x-y ∈ differenceWindow m r := by
  have lim (i : ℤ) (hi : i ∈ returns m r) : |i| ≤ (((2^m-1)/r:ℕ):ℤ) := by
    have h := (mem_filter.mp (mem_erase.mp hi).2).2
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg r), ← Int.natCast_natAbs] at h
    have h' : i.natAbs*r < 2^m := by exact_mod_cast h
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.le_div_iff_mul_le hr).mpr (show i.natAbs*r ≤ 2^m-1 by omega)
  have a := abs_le.mp (lim x hx)
  have b := abs_le.mp (lim y hy)
  exact mem_Icc.mpr (by constructor <;> omega)

private theorem chi_expansion (u v r : ℕ) (hr : 0 < r) (F : Finset ℕ) (hF : F ⊆ range (u+v))
    (b : ZMod (2^v)) :
    (subgroupChiSq u v r F b : ℂ) = ∑ j ∈ differenceWindow (u+v) r,
      ditherAutocorrelation (u+v) r F j * residueChar (2^v) ((j:ZMod (2^v))*r*b) := by
  let m := u+v
  let H := returns m r
  let p (y : ℕ) := shorOrderLaw m r ((y:ZMod (2^m))+(b.val*2^u:ℕ)).val
  let T (h : ℤ) := residueChar (2^v) ((h:ZMod (2^v))*r*b)
  let W (h : ℤ) := wave m (h*r)
  let D := returnCoeff m r F
  let Y (V : Finset ℕ) := 2^F.card*marginalProb m p F V - 1
  let y (V : Finset ℕ) := ∑ j ∈ V, 2^j
  have term (i j : ℤ) : W i * starRingEnd ℂ (W j) = W (i-j) := by
    dsimp only [W]; rw [sub_mul,wave_sub]
  have tone (i j : ℤ) : T i * starRingEnd ℂ (T j) = T (i-j) := by
    simp only [T,residueChar_conj,← AddChar.map_add_eq_mul]
    congr 1; push_cast; ring
  have row (V : Finset ℕ) (hV : V ∈ F.powerset) :
      ((Y V:ℂ)^2) = ∑ ij ∈ H ×ˢ H, (D ij.1 * starRingEnd ℂ (D ij.2) * T (ij.1-ij.2)) *
        W (ij.1-ij.2)^(y V) := by
    have st := translated_bin u v r hr F hF b (mem_powerset.mp hV)
    change (Y V:ℂ) = ∑ i ∈ H, D i*W i^(y V)*T i at st
    rw [show (Y V:ℂ)^2 = (Y V:ℂ)*starRingEnd ℂ (Y V:ℂ) by simp [sq],st,map_sum,sum_mul,sum_product]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul,map_mul,map_pow, ← term, ← tone,mul_pow]
    ring
  have norm : (2:ℂ)^F.card * (subgroupChiSq u v r F b : ℂ) = ∑ V ∈ F.powerset, (Y V:ℂ)^2 := by
    have realNorm : (2:ℝ)^F.card * marginalChiSq m p F = ∑ V ∈ F.powerset, Y V^2 := by
      simp only [marginalChiSq,mul_sum]
      refine sum_congr rfl fun V _ => ?_
      dsimp only [Y]
      rw [inv_pow]
      field_simp
    exact_mod_cast realNorm
  rw [sum_congr rfl row,sum_comm] at norm
  change _ = ∑ ij ∈ H ×ˢ H, ∑ V ∈ F.powerset, _ * W (ij.1-ij.2)^(∑ j ∈ V, 2^j) at norm
  simp_rw [← mul_sum, avg_sum_phase] at norm
  apply mul_left_cancel₀ (a := (2:ℂ)^F.card) (pow_ne_zero _ (by norm_num))
  rw [norm, mul_sum]
  let ss := H ×ˢ H
  let diff (ij : ℤ × ℤ) := ij.1-ij.2
  have hm (ij : ℤ × ℤ) (hij : ij ∈ ss) := diff_mem hr (mem_product.mp hij).1 (mem_product.mp hij).2
  rw [← sum_fiberwise_of_maps_to (g := diff) hm]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [ditherAutocorrelation]
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl
  intro ij hij
  have eq := (mem_filter.mp hij).2
  change ij.1-ij.2=j at eq
  rw [eq]; dsimp only [W,T,D]; ring

private theorem variance_of_series {K : ℕ} [NeZero K] (X : ZMod K → ℝ) (G : ZMod K → ℂ)
    {r : ZMod K} (hr : IsUnit r)
    (he : ∀ b, (X b:ℂ) = ∑ s, G s*residueChar K (b*(r*s))) :
    subgroupVariance X = ∑ s ∈ univ.erase 0, ‖G s‖^2 := by
  let J : Finset (ZMod K) := univ.erase 0
  have kp : (K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have avg : (((∑ a, X a)/K:ℝ):ℂ) = G 0 := by
    push_cast
    simp_rw [he]
    rw [sum_comm]
    simp_rw [← mul_sum, orthogonal]
    simp [hr.mul_right_eq_zero, kp]
  have centered (b : ZMod K) : ((X b - (∑ a, X a)/K:ℝ):ℂ) = ∑ s ∈ J, G s*residueChar K (b*(r*s)) := by
    rw [Complex.ofReal_sub, he, avg, ← add_sum_erase _ _ (mem_univ (0:ZMod K))]
    simp [J]
  have point (b : ZMod K) :
      (((X b-(∑ a,X a)/K)^2:ℝ):ℂ) =
        ∑ s ∈ J, ∑ t ∈ J, (G s*starRingEnd ℂ (G t))*residueChar K (b*(r*(s-t))) := by
    rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, centered, normSq_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    rw [mul_sub,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,map_mul (starRingEnd ℂ),residueChar_conj]
    ring
  apply Complex.ofReal_injective
  unfold subgroupVariance
  push_cast only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp_rw [point]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ) (t := J), ← mul_sum, orthogonal,
    hr.mul_right_eq_zero, sub_eq_zero, mul_ite, mul_zero]
  change _ / (K:ℂ) = ∑ i ∈ J, ((‖G i‖^2:ℝ):ℂ)
  simp [sum_ite_eq, ← sum_mul, kp, Complex.sq_norm,Complex.mul_conj]

/-- On the subgroup of size four times the order scale, the variance is the squared norm of
each nonconstant aliased autocorrelation coefficient, summed over subgroup frequencies. -/
theorem dither_variance_exact_formula {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (F : Finset ℕ) (hF : F ⊆ range (2*n)) :
    subgroupVariance (subgroupChiSq (n-2) (n+2) r F) =
      ∑ s ∈ (univ : Finset (ZMod (2^(n+2)))).erase 0,
        ‖∑ j ∈ (differenceWindow (2*n) r).filter (fun (j : ℤ) => (j:ZMod (2^(n+2)))=s),
          ditherAutocorrelation (2*n) r F j‖^2 := by
  let K := 2^(n+2)
  have hu : IsUnit (r:ZMod K) := (ZMod.isUnit_iff_coprime ..).mpr
    ((window_order hr).2.coprime_two_right.pow_right _)
  apply variance_of_series _ _ hu
  intro b
  have hm : n-2+(n+2) = 2*n := by omega
  have he := chi_expansion (n-2) (n+2) r (by have := (window_order hr).1; omega) F (hm ▸ hF) b
  rw [he,hm]
  conv_lhs => rw [← sum_fiberwise (differenceWindow (2*n) r) (fun j : ℤ => (j:ZMod K))]
  apply sum_congr rfl
  intro s _
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]
  congr 2
  ring

private theorem autocorrelation_le (m r : ℕ) (F : Finset ℕ) (j : ℤ) (hF : F ⊆ range m) :
    ‖ditherAutocorrelation m r F j‖ ≤
      freqCosProd m (range m \ F) (j*r:ℤ).natAbs * ∑ h ∈ returns m r, ‖returnCoeff m r F h‖^2 := by
  let H := returns m r
  let R := (H ×ˢ H).filter (fun ab => ab.1-ab.2=j)
  let D := returnCoeff m r F
  have proj (f : ℤ × ℤ → ℤ) (hf : Set.InjOn f R) (hmem : ∀ z ∈ R, f z ∈ H) :
      ∑ z ∈ R, ‖D (f z)‖^2 ≤ ∑ h ∈ H, ‖D h‖^2 := by
    rw [← sum_image (f := fun h => ‖D h‖^2) hf]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem) fun _ _ _ => sq_nonneg _
  have p₁ := proj Prod.fst (by
    intro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    have e := (mem_filter.mp hab).2
    have f := (mem_filter.mp hcd).2
    simp only at e f h; congr 1; omega) (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
  have p₂ := proj Prod.snd (by
    intro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    have e := (mem_filter.mp hab).2
    have f := (mem_filter.mp hcd).2
    simp only at e f h; congr 1; omega) (fun _ h => (mem_product.mp (mem_filter.mp h).1).2)
  have cs := (sum_mul_sq_le_sq_mul_sq R (fun z => ‖D z.1‖) (fun z => ‖D z.2‖)).trans
    (mul_le_mul p₁ p₂ (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← sq] at cs
  have ampl := norm_bitAverage (m := m) (range m \ F) (j*r)
  rw [Finset.sdiff_sdiff_eq_self hF] at ampl
  rw [ditherAutocorrelation,norm_mul,ampl]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => abs_nonneg _)
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sum_nonneg fun _ _ => sq_nonneg _) cs

private theorem at_most_two {K T : ℕ} [NeZero K] (h : 4*T < 2*K) (s : ZMod K) :
    ((Icc (-(2*(T:ℤ))) (2*T)).filter fun (j : ℤ) => (j:ZMod K)=s).card ≤ 2 := by
  let f (j : ℤ) := (j+2*T)/(K:ℤ)
  have kp : (0:ℤ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have span : 4*(T:ℤ) < 2*K := by exact_mod_cast h
  refine (card_le_card_of_injOn f (t := Ico 0 2) ?_ ?_).trans (show (Ico (0:ℤ) 2).card ≤ 2 by decide)
  · intro j hj
    obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hj).1
    exact mem_Ico.mpr ⟨Int.ediv_nonneg (by omega) kp.le, Int.ediv_lt_of_lt_mul kp (by omega)⟩
  · intro a ha b hb hab
    have eq := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have e : (((a+2*T:ℤ):ZMod K)) = ((b+2*T:ℤ):ZMod K) := by push_cast; rw [eq]
    have md := (ZMod.intCast_eq_intCast_iff' ..).mp e
    have aa := Int.emod_add_ediv_mul (a+2*T) K
    rw [md,show (a+2*T)/(K:ℤ)=(b+2*T)/K from hab, Int.emod_add_ediv_mul] at aa
    omega

/-- Each nonconstant subgroup frequency receives at most two differences. Cauchy–Schwarz
bounds their autocorrelations by the squared return energy times the queried spectrum. -/
theorem dither_variance_le_two_mu_sq {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (F : Finset ℕ) (hF : F ⊆ range (2*n)) :
    let m := 2*n
    let μ := ∑ h ∈ returns m r, ‖returnCoeff m r F h‖^2
    subgroupVariance (subgroupChiSq (n-2) (n+2) r F) ≤
      2*μ^2 * ∑ j ∈ (differenceWindow m r).erase 0, freqCosProd m (range m \ F) (j*r:ℤ).natAbs^2 := by
  let m := 2*n
  let K := 2^(n+2)
  let M := 2^n
  let T := (2^m-1)/r
  let μ := ∑ h ∈ returns m r, ‖returnCoeff m r F h‖^2
  let B (j : ℤ) := freqCosProd m (range m \ F) (j*r:ℤ).natAbs
  let J := differenceWindow m r
  let A (s : ZMod K) := J.filter fun (j : ℤ) => (j:ZMod K)=s
  have rr := (mem_Ioc.mp (mem_filter.mp hr).1).1
  have hp := (Nat.two_pow_pos _).trans rr
  have H : M ≤ 2*r := by
    have h : M = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
    omega
  have hq : 2^m=M*M := by simp [M,m,two_mul,pow_add]
  have hT : T < 2*M := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [hq]
    have a := Nat.mul_le_mul_left M H
    have p : 0 < M*M := by dsimp [M]; positivity
    rw [show 2*M*r=M*(2*r) by ring]
    omega
  have hk : K = 4*M := by simp [K,M,pow_add,mul_comm]
  have row (s : ZMod K) :
      ‖∑ j ∈ A s, ditherAutocorrelation m r F j‖^2 ≤ 2*μ^2 * ∑ j ∈ A s, B j^2 := by
    let G := ditherAutocorrelation m r F
    have c : ((A s).card:ℝ) ≤ 2 := by exact_mod_cast at_most_two (T := T) (by omega) s
    have cs := sum_mul_sq_le_sq_mul_sq (A s) (fun _ => (1:ℝ)) (fun j => ‖G j‖)
    simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at cs
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (A s) G) 2).trans (cs.trans ?_)
    have terms : ∑ j ∈ A s, ‖G j‖^2 ≤ μ^2 * ∑ j ∈ A s, B j^2 := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (autocorrelation_le m r F j hF) 2).trans_eq
        (by dsimp [B,μ]; ring)
    exact (mul_le_mul c terms (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [dither_variance_exact_formula hn hr F hF]
  refine (sum_le_sum fun s _ => row s).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have f (s : ZMod K) (hs : s ∈ univ.erase 0) :
      A s = (J.erase 0).filter (fun (j : ℤ) => (j:ZMod K)=s) := by
    ext j; simp only [A,mem_filter,mem_erase,and_congr_left_iff]
    intro hj
    have nz : j ≠ 0 := by rintro rfl; exact (mem_erase.mp hs).1 (by simpa using hj.symm)
    simp [nz]
  rw [sum_congr rfl (fun s hs => congrArg (fun U => ∑ j ∈ U, B j^2) (f s hs))]
  exact (sum_le_sum_of_subset_of_nonneg (erase_subset 0 univ) (fun _ _ _ => sum_nonneg
    (fun _ _ => sq_nonneg _))).trans_eq (sum_fiberwise _ (fun j : ℤ => (j:ZMod K)) _)

/-- A block row with a common branch law and a positive finite-state potential. A state covers
the parent coordinates on which its row bounds hold. The energy includes the query penalty
and inverse probability factor, so the local inequality also applies at zeros of the amplitude. -/
structure WeightedBlockCode (ℓ : ℕ) (b θ δ Λ : ℝ) (ι : Type*) where
  /-- Coordinates covered by a state. -/
  cell : ι → Set ℝ
  /-- Every initial offset lies in a covered cell. -/
  covers : ∀ x ∈ Set.Ico (0:ℝ) 1, ∃ i, x ∈ cell i
  /-- State after the indicated block of inverse branches. -/
  nextState : ι → ℕ → ι
  /-- The child coordinate belongs to the designated state. -/
  nextMem : ∀ i j, j < 2^ℓ → ∀ x ∈ cell i, (j+x)/2^ℓ ∈ cell (nextState i j)
  /-- Mask-independent branch probabilities. -/
  prob : ι → ℕ → ℝ
  /-- Unused probability mass may be discarded. -/
  mass : ∀ i, ∑ j ∈ range (2^ℓ), prob i j ≤ 1
  /-- All branch probabilities are nonnegative. -/
  probNonneg : ∀ i j, 0 ≤ prob i j
  /-- Energy charged to a child of a given mask row. -/
  energy : List Bool → ι → ℕ → ℝ
  /-- Child energies are nonnegative. -/
  energyNonneg : ∀ l i j, 0 ≤ energy l i j
  /-- A local certificate bounds the penalized amplitude throughout the parent cell. -/
  childBound : ∀ l, l.length=ℓ → ∀ i (j : ℕ), j < 2^ℓ → ∀ x ∈ cell i,
    δ^l.count true * wordValue false l (j+x)^b ≤ (energy l i j)^(θ/2) * (prob i j)^(1-θ)
  /-- Positive potential on the states. -/
  potential : ι → ℝ
  /-- The potential is normalized to have lower bound one. -/
  potentialOne : ∀ i, 1 ≤ potential i
  /-- The same potential certifies every mask row. -/
  row : ∀ l, l.length=ℓ → ∀ i, ∑ j ∈ range (2^ℓ), energy l i j * potential (nextState i j) ≤ Λ*potential i

/-- Build a simultaneous code from the weighted row inequality with
`γ = 2(1-θ)/θ`. The amplitude upper bound must hold for every coordinate in its parent
cell. The positive potential can be rescaled to have minimum one. -/
noncomputable def WeightedBlockCode.ofRow {ℓ : ℕ} {b θ c Λ : ℝ} {ι : Type*} [Finite ι]
    (hb : 0 ≤ b) (ht : 0 < θ) (hc : 0 < c)
    (cell : ι → Set ℝ) (cover : ∀ x ∈ Set.Ico (0:ℝ) 1, ∃ i, x ∈ cell i)
    (next : ι → ℕ → ι) (step : ∀ i (j : ℕ), j < 2^ℓ → ∀ x ∈ cell i, (j+x)/2^ℓ ∈ cell (next i j))
    (p : ι → ℕ → ℝ) (pp : ∀ i j, 0 < p i j) (pm : ∀ i, ∑ j ∈ range (2^ℓ), p i j = 1)
    (A : List Bool → ι → ℕ → ℝ) (An : ∀ l i j, 0 ≤ A l i j)
    (amp : ∀ l, l.length=ℓ → ∀ i (j : ℕ), j < 2^ℓ → ∀ x ∈ cell i, wordValue false l (j+x) ≤ A l i j)
    (V : ι → ℝ) (hV : ∀ i, 0 < V i)
    (rows : ∀ l, l.length=ℓ → ∀ i, ∑ j ∈ range (2^ℓ),
      (c^l.count true * (A l i j)^(2*b/θ) * (p i j)^(-(2*(1-θ)/θ))) * V (next i j) ≤ Λ*V i) :
    WeightedBlockCode ℓ b θ (c^(θ/2)) Λ ι := by
  let := Fintype.ofFinite ι
  let S := 1+∑ i, (V i)⁻¹
  have hS : 0 ≤ S := add_nonneg zero_le_one (sum_nonneg fun j _ => (inv_pos.mpr (hV j)).le)
  exact {
    cell := cell
    covers := cover
    nextState := next
    nextMem := step
    prob := p
    probNonneg i j := (pp i j).le
    mass i := (pm i).le
    potential i := V i * S
    potentialOne i := by
      have term : (V i)⁻¹ ≤ S := (single_le_sum (s := univ) (fun j _ => (inv_pos.mpr (hV j)).le) (mem_univ i)).trans
        (by dsimp [S]; linarith)
      simpa [(hV i).ne'] using mul_le_mul_of_nonneg_left term (hV i).le
    energy l i j := c^l.count true * (A l i j)^(2*b/θ) * (p i j)^(-(2*(1-θ)/θ))
    energyNonneg l i j := by positivity [An l i j,pp i j]
    row l hl i := by
      simpa only [mul_assoc, sum_mul] using mul_le_mul_of_nonneg_right (rows l hl i) hS
    childBound l hl i j hj x hx := by
      have n := An l i j
      have h := Real.rpow_le_rpow (value_nonneg ..) (amp l hl i j hj x hx) hb
      rw [Real.mul_rpow (mul_nonneg (pow_nonneg hc.le _) (Real.rpow_nonneg n _)) (Real.rpow_nonneg (pp i j).le _),
        Real.mul_rpow (pow_nonneg hc.le _) (Real.rpow_nonneg n _), ← Real.rpow_mul n, ← Real.rpow_mul (pp i j).le,
        mul_assoc _ _ ((p i j)^(1-θ)), ← Real.rpow_add (pp i j), show -(2*(1-θ)/θ)*(θ/2)+(1-θ)=0 by field_simp; ring,
        Real.rpow_zero,mul_one,show 2*b/θ*(θ/2)=b by field_simp, ← Real.rpow_natCast_mul hc.le,
        mul_comm ((l.count true):ℝ),Real.rpow_mul_natCast hc.le]
      exact mul_le_mul_of_nonneg_left h (pow_nonneg (Real.rpow_nonneg hc.le _) _)
  }

private def codePath {ι : Type*} (D : ℕ) (next : ι → ℕ → ι) :
    List (ι → ℕ → ℝ) → ι → ℕ → ℝ
  | [], _, _ => 1
  | f :: fs, i, d => f i (d%D) * codePath D next fs (next i (d%D)) (d/D)

private theorem path_nonneg {ι : Type*} {D : ℕ} {next : ι → ℕ → ι}
    (fs : List (ι → ℕ → ℝ)) (hf : ∀ f ∈ fs, ∀ i j, 0 ≤ f i j) (i d) :
    0 ≤ codePath D next fs i d := by
  induction fs generalizing i d with
  | nil => exact zero_le_one
  | cons f fs ih => exact mul_nonneg (hf f (by simp) ..) (ih (fun g hg => hf g (by simp [hg])) ..)

private theorem path_total {ι : Type*} {D : ℕ} (hD : 0 < D) {next : ι → ℕ → ι}
    (fs : List (ι → ℕ → ℝ)) (V : ι → ℝ) (hV : ∀ i, 1 ≤ V i) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hf : ∀ f ∈ fs, ∀ i j, 0 ≤ f i j)
    (hr : ∀ f ∈ fs, ∀ i, ∑ j ∈ range D, f i j * V (next i j) ≤ Λ*V i) (i) :
    ∑ d ∈ range (D^fs.length), codePath D next fs i d ≤ Λ^fs.length * V i := by
  induction fs generalizing i with
  | nil => simpa [codePath] using hV i
  | cons f fs ih =>
    rw [List.length_cons,pow_succ,pow_succ,sum_blocks]
    calc
      _ = ∑ j ∈ range D, f i j * ∑ k ∈ range (D^fs.length), codePath D next fs (next i j) k := by
        refine sum_congr rfl fun j hj => ?_
        simp [codePath, Nat.mod_eq_of_lt (mem_range.mp hj),
          Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (mem_range.mp hj), mul_sum]
      _ ≤ ∑ j ∈ range D, f i j * (Λ^fs.length * V (next i j)) := by
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (ih (fun g hg => hf g (by simp [hg])) (fun g hg => hr g (by simp [hg])) _) (hf f (by simp) ..)
      _ ≤ _ := by
        simp_rw [mul_left_comm (f i _) (Λ^fs.length), ← mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hr f (by simp) i) (pow_nonneg hΛ _)

private theorem pad_blocks {ℓ : ℕ} (q : ℕ) (l : List Bool) (hl : l.length = ℓ*q) :
    ∃ L : List (List Bool), L.length=q ∧ L.flatten=l ∧ ∀ a ∈ L, a.length=ℓ := by
  induction q generalizing l with
  | zero => exact ⟨[],rfl,by simpa using (List.length_eq_zero_iff.mp (by simpa using hl)).symm,by simp⟩
  | succ q ih =>
    obtain ⟨L,len,fl,mem⟩ := ih (l.drop ℓ) (by simp [hl,Nat.mul_succ])
    refine ⟨l.take ℓ :: L,by simp [len],by simp [fl],?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · simp [hl,Nat.mul_succ]
    · exact mem a h

private theorem path_sound {ℓ : ℕ} {b θ δ Λ : ℝ} {ι : Type*}
    (C : WeightedBlockCode ℓ b θ δ Λ ι) (hδ : 0 ≤ δ) (L : List (List Bool))
    (hl : ∀ a ∈ L, a.length=ℓ) (i : ι) (d : ℕ) {x : ℝ} (hx : x ∈ C.cell i) :
    δ^L.flatten.count true * wordValue false L.flatten (d+x)^b ≤
      (codePath (2^ℓ) C.nextState (L.map C.energy) i d)^(θ/2) *
      (codePath (2^ℓ) C.nextState (List.replicate L.length C.prob) i d)^(1-θ) := by
  let D := 2^ℓ
  have hp : 0 < D := Nat.two_pow_pos _
  induction L generalizing i d x with
  | nil => simp [wordValue,codePath]
  | cons a L ih =>
    have ha := hl a (by simp)
    have tail (u) (hu : u ∈ L) := hl u (by simp [hu])
    let j := d%D
    let k := d/D
    let y := ((j:ℝ)+x)/D
    have hj : j < D := Nat.mod_lt d hp
    have hy : y ∈ C.cell (C.nextState i j) := by simpa [y,D] using C.nextMem i j hj x hx
    have key : (d:ℝ)+x = (j+x)+(2:ℝ)^a.length*k := by
      have nat : j+D*k=d := Nat.mod_add_div d D
      have realEq : (j:ℝ)+(2:ℝ)^ℓ*k=d := by exact_mod_cast nat
      rw [ha]; linarith
    have div : ((d:ℝ)+x)/2^a.length = k+y := by
      rw [key]; dsimp only [y,D]; push_cast; rw [ha]; field_simp; ring
    have left := C.childBound a ha i j hj x hx
    have right := ih tail (C.nextState i j) k hy
    have both := mul_le_mul left right (mul_nonneg (pow_nonneg hδ _) (Real.rpow_nonneg (value_nonneg ..) _))
      (mul_nonneg (Real.rpow_nonneg (C.energyNonneg ..) _) (Real.rpow_nonneg (C.probNonneg ..) _))
    simp only [List.flatten_cons,List.count_append,pow_add,value_append,div,List.map_cons,
      List.length_cons,List.replicate_succ,codePath]
    rw [key, value_period,Real.mul_rpow (value_nonneg ..) (value_nonneg ..)]
    have e := path_nonneg (D := D) (next := C.nextState) (L.map C.energy)
      (by rintro _ hu; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hu; exact C.energyNonneg u) (C.nextState i j) k
    have p := path_nonneg (D := D) (next := C.nextState) (List.replicate L.length C.prob)
      (by intro f hf; rw [(List.eq_of_mem_replicate hf)]; exact C.probNonneg) (C.nextState i j) k
    rw [Real.mul_rpow (C.energyNonneg ..) e,Real.mul_rpow (C.probNonneg ..) p]
    convert both using 1 <;> ring

private theorem queried_tail (k : ℕ) (x : ℝ) : wordValue false (List.replicate k true) x = 1 := by
  induction k generalizing x <;> simp [List.replicate_succ,wordValue,digit, *]

private theorem half_code {ℓ : ℕ} {b θ δ Λ : ℝ} {ι : Type*} [Fintype ι]
    (C : WeightedBlockCode ℓ b θ δ Λ ι) (hδ : 0 ≤ δ) (hΛ : 0 ≤ Λ) (hθ : 0 < θ) (hu : θ < 1)
    {n q pad : ℕ} (hn : n+pad=ℓ*q) :
    ∃ P : ℕ → ℝ, (∀ j, 0 ≤ P j) ∧ (∑ j ∈ range (2^n), P j ≤ Fintype.card ι) ∧
      ∀ l : List Bool, l.length=n → ∃ E : ℕ → ℝ, (∀ j, 0 ≤ E j) ∧
        (∑ j ∈ range (2^n), E j ≤ Λ^q * ∑ i, C.potential i) ∧
        ∀ (j : ℕ) x, x ∈ Set.Ico (0:ℝ) 1 →
          δ^(l.count true+pad) * wordValue false l (j+x)^b ≤ (E j)^(θ/2)*(P j)^(1-θ) := by
  let D := 2^ℓ
  have hD : 0 < D := Nat.two_pow_pos _
  have size : 2^n ≤ D^q := by rw [← pow_mul, ← hn]; exact Nat.pow_le_pow_right (by decide) (by omega)
  let ps := List.replicate q C.prob
  let p := codePath D C.nextState ps
  have pn (i j) : 0 ≤ p i j := path_nonneg ps
    (fun _ h => List.eq_of_mem_replicate h ▸ C.probNonneg) i j
  have pt (i) : ∑ j ∈ range (2^n), p i j ≤ 1 := by
    have z := path_total hD (next := C.nextState) ps (fun _ => (1:ℝ)) (by simp) zero_le_one
      (fun _ h => List.eq_of_mem_replicate h ▸ C.probNonneg) (by
        intro f hf i; rw [List.eq_of_mem_replicate hf]; simpa using C.mass i) i
    simp only [ps,List.length_replicate,one_pow,mul_one] at z
    exact (sum_le_sum_of_subset_of_nonneg (range_mono size) (fun j _ _ => pn i j)).trans z
  refine ⟨fun j => ∑ i, p i j,fun j => sum_nonneg fun i _ => pn i j, ?_,?_⟩
  · rw [sum_comm]; simpa using sum_le_sum (s := univ) (fun i _ => pt i)
  intro l hl
  obtain ⟨L,len,fl,hL⟩ := pad_blocks (ℓ := ℓ) q (l++List.replicate pad true) (by simp [hl,hn])
  let fs := L.map C.energy
  let e := codePath D C.nextState fs
  have pos (f) (hf : f ∈ fs) : ∀ i j, 0 ≤ f i j := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    exact C.energyNonneg u
  have en (i j) : 0 ≤ e i j := path_nonneg fs pos i j
  refine ⟨fun j => ∑ i, e i j, fun j => sum_nonneg fun i _ => en i j, ?_, ?_⟩
  · rw [sum_comm,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have z := path_total hD (next := C.nextState) fs C.potential C.potentialOne hΛ pos (by
      intro f hf; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf; exact C.row a (hL a ha)) i
    rw [show fs.length=q by simp [fs,len]] at z
    exact (sum_le_sum_of_subset_of_nonneg (range_mono size) (fun j _ _ => en i j)).trans z
  · intro j x hx
    obtain ⟨i,hi⟩ := C.covers x hx
    have h := path_sound C hδ L hL i j hi
    simp only [fl,List.count_append,List.count_replicate_self,value_append,queried_tail,mul_one,len] at h
    refine h.trans (mul_le_mul (Real.rpow_le_rpow (en i j) (single_le_sum (fun s _ => en s j) (mem_univ i)) (by positivity))
      (Real.rpow_le_rpow (pn i j) (single_le_sum (fun s _ => pn s j) (mem_univ i)) (by linarith))
      (Real.rpow_nonneg (pn i j) _) (by positivity [sum_nonneg (fun s (_ : s ∈ univ) => en s j)]))

private theorem geometric_sum {α : Type*} (S : Finset α) {θ : ℝ} (ht : 0 < θ) (hu : θ < 1)
    (f g : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (hg : ∀ x ∈ S, 0 ≤ g x) :
    ∑ x ∈ S, f x^θ*g x^(1-θ) ≤ (∑ x ∈ S, f x)^θ*(∑ x ∈ S,g x)^(1-θ) := by
  have hc : Real.HolderConjugate (1/θ) (1/(1-θ)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨(lt_div_iff₀ ht).mpr (by linarith),by field_simp; ring⟩
  have z := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := fun i => f i^θ) (g := fun i => g i^(1-θ)) hc
    (fun i hi => Real.rpow_nonneg (hf i hi) _) (fun i hi => Real.rpow_nonneg (hg i hi) _)
  have a (i) (hi : i ∈ S) : (f i^θ)^(1/θ)=f i := by
    rw [← Real.rpow_mul (hf i hi),mul_one_div_cancel ht.ne',Real.rpow_one]
  have c (i) (hi : i ∈ S) : (g i^(1-θ))^(1/(1-θ))=g i := by
    rw [← Real.rpow_mul (hg i hi),mul_one_div_cancel (sub_pos.mpr hu).ne',Real.rpow_one]
  simpa only [sum_congr rfl a,sum_congr rfl c,one_div_div,div_one] using z

private theorem grid_moment {m k : ℕ} (hk : k ≤ m) (r : ℕ) (b : ℝ) :
    ∃ F ∈ (range m).powersetCard k, worstMaskMoment m k r b =
      ∑ d ∈ range (2^m), cutCoeff m r (d:ℕ)*freqCosProd m F d^b := by
  have hm : ((range m).powersetCard k).Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  rw [worstMaskMoment,dite_eq_left hm]
  obtain ⟨F,hF,he⟩ := exists_mem_eq_sup' hm (fun F => ∑ d ∈ (range (2^m)).erase 0,
    ‖shorCharFunc (generator r) (2^m) d‖*freqCosProd m F d^b)
  refine ⟨F,hF,he.trans ?_⟩
  let g (i : ℕ) := cutCoeff m r (i:ℕ)*freqCosProd m F i^b
  have zero : g 0 = 0 := by simp [g,cutCoeff]
  rw [← add_sum_erase (range (2^m)) g (mem_range.mpr (Nat.two_pow_pos _)),zero,zero_add]
  apply sum_congr rfl
  intro d hd
  have h := mem_erase.mp hd
  have val := ZMod.val_natCast_of_lt (mem_range.mp h.2)
  have nz : (d:ZMod (2^m)) ≠ 0 := fun e => h.1 (by simpa [val] using congrArg ZMod.val e)
  have e := char_eq m r (d:ZMod (2^m))
  rw [val] at e
  simp only [g,cutCoeff,ite_eq_right nz,← e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg ..)]

private theorem code_row_cols {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) :
    let M := 2^n
    let w (i j : ℕ) := cutCoeff (2*n) r (i+j*M:ℕ)
    (∀ i < M, ∑ j ∈ range M, w i j ≤ 4) ∧ (∀ j < M, ∑ i ∈ range M, w i j ≤ 4) := by
  let M := 2^n
  have grid : M*M=2^(2*n) := by simp [M,two_mul,pow_add]
  have bound (i j : ℕ) (hi : i < M) (hj : j < M) : i+j*M < 2^(2*n) := by
    rw [← grid]
    calc
      _ < M+j*M := by omega
      _ = (j+1)*M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  have rr := (mem_Ioc.mp (mem_filter.mp hr).1).1
  have rp := (Nat.two_pow_pos _).trans rr
  have half : M ≤ 2*r := by
    have h : M=2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
    omega
  have hd : M.Coprime r := (Nat.coprime_two_left.mpr (mem_filter.mp hr).2).pow_left _
  constructor
  · intro i hi
    simpa only [Nat.mul_comm M] using cut_line (v := i) rp half hd
      (fun j hj => by simpa only [Nat.mul_comm M] using bound i j hi hj)
  · intro j hj
    simpa only [one_mul,Nat.add_comm (j*M)] using cut_line (D := 1) (v := j*M) rp half
      (Nat.coprime_one_left _) (fun i hi => by simpa only [one_mul,Nat.add_comm (j*M)] using bound i j hi hj)

/-- Simultaneous block-code estimate on the odd window. Padding either half to a block boundary
costs at most one block of extra queries. The maximum in the return moment is taken separately
at each order. With penalty `c`, the parameter `δ` is `c^(θ/2)`. -/
theorem weightedBlockCode_padded_bound {ℓ : ℕ} {b θ δ Λ : ℝ} {ι : Type*} [Fintype ι]
    (C : WeightedBlockCode ℓ b θ δ Λ ι) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (ht : 0 < θ) (hu : θ < 1)
    {n k q pad : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2*n) (hp : n+pad=ℓ*q) :
    let R := oddOrders n
    δ^(k+2*pad) * ((∑ r ∈ R, worstMaskMoment (2*n) k r b) / R.card) ≤
      (4*(Λ^q * ∑ i, C.potential i))^θ *
        (2*(maxDivisorCount (2^(2*n)):ℝ)*(Fintype.card ι:ℝ)^2 / R.card)^(1-θ) := by
  let m := 2*n
  let M := 2^n
  let R := oddOrders n
  let I := range M ×ˢ range M
  let cnt : ℝ := R.card
  have cp : 0 < cnt := by
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨_, mersenne_mem_oddOrders hn⟩
  have grid : 2^m = M*M := by simp [m,M,two_mul,pow_add]
  obtain ⟨P,pn,pt,model⟩ := half_code C hδ.le hΛ ht hu hp
  choose F hF eq using fun r => grid_moment hk r b
  let u (r : ℕ) := (maskWord (F r) m).take n
  let v (r : ℕ) := (maskWord (F r) m).drop n
  have len (r) : (u r).length = n := by simp [u,mask_length,m]; omega
  have len' (r) : (v r).length = n := by simp [v,mask_length,m]; omega
  choose A an atot abound using fun r => model (u r) (len r)
  choose B bn btot bbound using fun r => model (v r) (len' r)
  let w (r : ℕ) (z : ℕ × ℕ) := cutCoeff m r (z.1+z.2*M:ℕ)
  let amp (r : ℕ) (z : ℕ × ℕ) := freqCosProd m (F r) (z.1+z.2*M)
  let e (r : ℕ) (z : ℕ × ℕ) := Real.sqrt (A r z.1*B r z.2)
  let p (z : ℕ × ℕ) := P z.1*P z.2
  let U := Λ^q * ∑ i, C.potential i
  have Un : 0 ≤ U := mul_nonneg (pow_nonneg hΛ _) (sum_nonneg fun i _ => zero_le_one.trans (C.potentialOne i))
  have wn (r z) : 0 ≤ w r z := cut_nonneg ..
  have en (r z) : 0 ≤ e r z := Real.sqrt_nonneg _
  have pn' (z) : 0 ≤ p z := mul_nonneg (pn _) (pn _)
  have moment (r) : worstMaskMoment m k r b = ∑ z ∈ I, w r z*amp r z^b := by
    rw [eq, sum_product]
    exact (congrArg (fun N => ∑ d ∈ range N, cutCoeff m r (d:ℕ)*freqCosProd m (F r) d^b) grid).trans
      (sum_blocks M M _)
  have small (r) (hr : r ∈ R) : ∑ z ∈ I, w r z*e r z ≤ 4*U := by
    obtain ⟨row,col⟩ := code_row_cols hn hr
    have h := matrix_cauchy (w r) (e r) (A r) (B r) (wn r) (an r) (bn r) row col
      (fun i _ j _ => (Real.sq_sqrt (mul_nonneg (an r i) (bn r j))).le)
    rw [sum_product]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul (atot r) (btot r)
      (sum_nonneg fun _ _ => bn r _) Un) (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_)
    change 16*(U*U)=(4*U)^2
    ring
  have big : ∑ r ∈ R, ∑ z ∈ I, w r z*p z ≤
      2*(maxDivisorCount (2^m):ℝ)*(Fintype.card ι:ℝ)^2 := by
    rw [sum_comm]
    simp_rw [← sum_mul]
    have col (z : ℕ × ℕ) : ∑ r ∈ R, w r z ≤ 2*(maxDivisorCount (2^m):ℝ) := by
      let d : ZMod (2^m) := (z.1+z.2*M:ℕ)
      change ∑ r ∈ R, cutCoeff m r d ≤ _
      by_cases hz : d=0
      · simp [hz,cutCoeff]
      · simpa only [cutCoeff,ite_eq_right hz] using coeff_column R hz
    refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (col z) (pn' z)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [I,sum_product,p,← mul_sum,← sum_mul,sq]
    exact mul_le_mul pt pt (sum_nonneg fun _ _ => pn _) (Nat.cast_nonneg _)
  have localBound (r) (z : ℕ × ℕ) (hz : z ∈ I) :
      δ^(k+2*pad)*amp r z^b ≤ e r z^θ * p z^(1-θ) := by
    let i := z.1
    let j := z.2
    let x := (i:ℝ)/(2:ℝ)^n
    have ix : x ∈ Set.Ico (0:ℝ) 1 := ⟨by dsimp [x]; positivity,
      (div_lt_one (by positivity)).mpr (by exact_mod_cast mem_range.mp (mem_product.mp hz).1)⟩
    have mask : maskWord (F r) m = u r ++ v r := (List.take_append_drop ..).symm
    have count : (u r).count true + (v r).count true = k := by
      rw [← List.count_append,← mask,mask_count,filter_mem_eq_inter,
        inter_eq_right.mpr (mem_powersetCard.mp (hF r)).1,(mem_powersetCard.mp (hF r)).2]
    have a := abound r i 0 ⟨le_rfl,zero_lt_one⟩
    rw [add_zero] at a
    have h := mul_le_mul a (bbound r j x ix)
      (mul_nonneg (pow_nonneg hδ.le _) (Real.rpow_nonneg (value_nonneg ..) _))
      (mul_nonneg (Real.rpow_nonneg (an ..) _) (Real.rpow_nonneg (pn _) _))
    rw [mul_mul_mul_comm _ (P i^(1-θ)), ← Real.mul_rpow (an r i) (bn r j),
      ← Real.mul_rpow (pn i) (pn j)] at h
    rw [mul_mul_mul_comm _ (wordValue .. ^ b), ← pow_add, ← Real.mul_rpow (value_nonneg ..) (value_nonneg ..)] at h
    rw [show (u r).count true+pad+((v r).count true+pad)=k+2*pad by omega] at h
    dsimp only [amp,e,p]
    rw [factor_word (F r) _ _ mask (len r), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (mul_nonneg (an ..) (bn ..)),show (1/2:ℝ)*θ=θ/2 by ring]
    exact h
  let f (a : ℕ × (ℕ × ℕ)) := w a.1 a.2 * e a.1 a.2
  let g (a : ℕ × (ℕ × ℕ)) := w a.1 a.2 * p a.2
  have fn (a) : 0 ≤ f a := mul_nonneg (wn ..) (en ..)
  have gn (a) : 0 ≤ g a := mul_nonneg (wn ..) (pn' _)
  have interp := geometric_sum (R ×ˢ I) ht hu f g (fun a _ => fn a) (fun a _ => gn a)
  have major (a : ℕ × (ℕ × ℕ)) (ha : a ∈ R ×ˢ I) :
      δ^(k+2*pad)*(w a.1 a.2*amp a.1 a.2^b) ≤ f a^θ*g a^(1-θ) := by
    rw [show δ^(k+2*pad)*(w a.1 a.2*amp a.1 a.2^b)=w a.1 a.2*(δ^(k+2*pad)*amp a.1 a.2^b) by ring]
    refine (mul_le_mul_of_nonneg_left (localBound _ _ (mem_product.mp ha).2) (wn ..)).trans_eq ?_
    dsimp only [f,g]
    rw [Real.mul_rpow (wn ..) (en ..),Real.mul_rpow (wn ..) (pn' _),mul_mul_mul_comm,
      ← Real.rpow_add_of_nonneg (wn ..) ht.le (sub_nonneg.mpr hu.le),add_sub_cancel,Real.rpow_one]
  have sf : ∑ a ∈ R ×ˢ I, f a ≤ cnt*(4*U) := by
    rw [sum_product]
    simpa only [sum_const,nsmul_eq_mul,cnt] using sum_le_sum small
  have sg : ∑ a ∈ R ×ˢ I, g a ≤ _ := (sum_product ..).le.trans big
  have H := (sum_le_sum major).trans (interp.trans (mul_le_mul
    (Real.rpow_le_rpow (sum_nonneg fun a _ => fn a) sf ht.le)
    (Real.rpow_le_rpow (sum_nonneg fun a _ => gn a) sg (sub_nonneg.mpr hu.le))
    (Real.rpow_nonneg (sum_nonneg fun a _ => gn a) _) (Real.rpow_nonneg (mul_nonneg cp.le (by positivity)) _)))
  rw [← mul_sum,sum_product] at H
  simp_rw [← moment] at H
  change δ^(k+2*pad)*(_/cnt) ≤ (4*U)^θ*(_/cnt)^(1-θ)
  rw [← mul_div_assoc, div_le_iff₀ cp,Real.div_rpow (by positivity) cp.le]
  refine H.trans_eq ?_
  rw [Real.mul_rpow cp.le (by positivity),Real.rpow_sub cp,Real.rpow_one]
  field_simp
  dsimp only [m]; congr 2; ring

/-- The odd-window mean obeys the exponential block-code bound for every register length.
The constant depends only on the block code, its potential, and its parameters. -/
theorem weightedBlockCode_simultaneous_bound {ℓ : ℕ} {b θ c Λ : ℝ} {ι : Type*} [Finite ι]
    (C : WeightedBlockCode ℓ b θ (c^(θ/2)) Λ ι) (hℓ : 0 < ℓ)
    (hc : 0 < c) (hc' : c ≤ 1) (hl : 0 < Λ) (ht : 0 < θ) (hu : θ < 1) :
    ∃ K > 0, ∀ n ≥ 2, ∀ k ≤ 2*n,
      (∑ r ∈ oddOrders n, worstMaskMoment (2*n) k r b)/(oddOrders n).card ≤
        K * (maxDivisorCount (2^(2*n)):ℝ)^(1-θ) * c^(-θ*k/2) *
          Λ^(θ*(2*n)/(2*ℓ)) * (2:ℝ)^(-(1-θ)*(2*n)/2) := by
  let := Fintype.ofFinite ι
  obtain ⟨i,_⟩ := C.covers 0 ⟨le_rfl,zero_lt_one⟩
  let : Nonempty ι := ⟨i⟩
  let A := 4*∑ i, C.potential i
  let B := 8*(Fintype.card ι:ℝ)^2
  let δ := c^(θ/2)
  have ap : 0 < A := mul_pos (by norm_num) (sum_pos (fun i _ => zero_lt_one.trans_le (C.potentialOne i)) univ_nonempty)
  have bp : 0 < B := by dsimp [B]; positivity
  have dp : 0 < δ := Real.rpow_pos_of_pos hc _
  have dlog : Real.log δ ≤ 0 := Real.log_nonpos dp.le (Real.rpow_le_one hc.le hc' (by positivity))
  let L := θ*(Real.log A+|Real.log Λ|) + (1-θ)*Real.log B - 2*ℓ*Real.log δ
  refine ⟨Real.exp L,Real.exp_pos _,?_⟩
  intro n hn k hk
  let D : ℝ := maxDivisorCount (2^(2*n))
  have one : 1 ∈ Ico 1 (2^(2*n)) := mem_Ico.mpr ⟨le_rfl, Nat.one_lt_two_pow (by omega)⟩
  have Dp : 0 < D := by
    have u := Finset.le_sup (f := fun d : ℕ => d.divisors.card) one
    apply Nat.cast_pos.mpr
    simpa [maxDivisorCount] using u
  let q := n/ℓ+1
  let pad := ℓ-n%ℓ
  have pℓ := Nat.mod_lt n hℓ
  have eq : n+pad=ℓ*q := by
    have e := Nat.mod_add_div n ℓ
    dsimp [pad,q]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have H := weightedBlockCode_padded_bound C dp hl.le ht hu hn hk eq
  have cnt : ((oddOrders n).card:ℝ) = (2:ℝ)^n/4 := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hn
    rw [show n=s+2 by omega,window_card,Nat.cast_pow,Nat.cast_ofNat,pow_add]; ring
  have H' : δ^(k+2*pad)*((∑ r ∈ oddOrders n, worstMaskMoment (2*n) k r b)/(oddOrders n).card)
      ≤ (A*Λ^q)^θ * (B*D/2^n)^(1-θ) := by
    refine H.trans_eq ?_
    rw [cnt,div_div_eq_mul_div]
    dsimp [A,B,D]
    congr 2 <;> ring
  have sl : 0 < (ℓ:ℝ) := by exact_mod_cast hℓ
  have sq : (q:ℝ) = n/ℓ + pad/ℓ := by
    have e : (n:ℝ)+pad=ℓ*q := by exact_mod_cast eq
    field_simp
    linarith
  have pd : (pad:ℝ) ≤ ℓ := by exact_mod_cast Nat.sub_le ℓ (n%ℓ)
  have pe : 0 ≤ (pad:ℝ)/ℓ := by positivity
  have pu : (pad:ℝ)/ℓ ≤ 1 := (div_le_one sl).mpr pd
  have err : ((pad:ℝ)/ℓ)*Real.log Λ ≤ |Real.log Λ| := by
    grw [le_abs_self (Real.log Λ),pu]
    rw [one_mul]
  have eb := mul_le_mul_of_nonneg_left err ht.le
  have db := mul_le_mul_of_nonpos_right pd dlog
  apply le_of_mul_le_mul_left (a := δ^(k+2*pad)) _ (pow_pos dp _)
  apply H'.trans
  change _ ≤ δ^(k+2*pad)*(Real.exp L * D^_ * _ * _ * _)
  rw [Real.rpow_def_of_pos (mul_pos ap (pow_pos hl _)),Real.rpow_def_of_pos (by positivity : 0 < B*D/2^n),
    Real.log_mul ap.ne' (pow_ne_zero _ hl.ne'),Real.log_pow,Real.log_div (by positivity) (by positivity),
    Real.log_mul bp.ne' Dp.ne',Real.log_pow, pow_exp_form dp, Real.rpow_def_of_pos Dp,
    Real.rpow_def_of_pos hc,Real.rpow_def_of_pos hl,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [← Real.exp_add,Real.exp_le_exp]
  rw [sq]
  dsimp only [L,δ] at *
  rw [Real.log_rpow hc] at *
  push_cast
  rw [show θ*(2*n)/(2*ℓ) = θ*((n:ℝ)/ℓ) by ring]
  linarith only [eb,db]

-- The diagonal and tree each use three tables of 32-bit fields. The first bounds the
-- powered cosine on 512 cells. Reflection supplies the other half of the potential
-- and of the 16 interpolation intervals from 256 values and nine knots of 32 weights.
private def witnessWord : ℕ → ℕ
  | 0 => 0x10000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000200000002000000020000000200000002000000030000000300000003000000040000000400000004000000050000000500000006000000060000000700000008000000090000000a0000000a0000000c0000000d0000000e0000000f00000011000000120000001400000016000000180000001a0000001c0000001f0000002200000025000000280000002b0000002f00000033000000370000003c00000041000000460000004b00000051000000570000005e000000650000006d000000750000007e00000087000000910000009b000000a6000000b2000000bf000000cc000000da000000e8000000f8000001090000011a0000012c00000140000001540000016a0000018100000199000001b2000001cc000001e8000002060000022500000245000002670000028b000002b0000002d8000003010000032c0000035900000389000003ba000003ee000004250000045d00000498000004d6000005170000055a000005a1000005ea0000063700000686000006da000007300000078a000007e80000084a000008af0000091900000987000009f900000a7000000aeb00000b6b00000bef00000c7900000d0800000d9c00000e3600000ed500000f7a00001025000010d70000118e0000124c00001310000013dc000014ae000015870000166800001750000018400000193800001a3800001b4000001c5100001d6b00001e8d00001fb9000020ee0000222c00002375000024c7000026240000278b000028fd00002a7a00002c0200002d9600002f35000030e0000032970000345b0000362b00003809000039f300003bec00003df100004005000042270000445800004697000048e600004b4400004db10000502f000052bc0000555b0000580a00005aca00005d9b0000607e000063730000667b0000699500006cc10000700100007355000076bc00007a3700007dc70000816b00008524000088f200008cd6000090d0000094e10000990700009d450000a1990000a6050000aa890000af250000b3d90000b8a60000bd8c0000c28b0000c7a30000ccd60000d2220000d78a0000dd0b0000e2a80000e8610000ee350000f4250000fa31000100590001069f00010d010001138100011a1f000120da000127b400012eac000135c300013cf90001444e00014bc30001535800015b0c000162e100016ad6000172ec00017b230001837b00018bf40001949000019d4d0001a62c0001af2d0001b8510001c1970001cb000001d48c0001de3c0001e80e0001f2050001fc1e0002065c000210be00021b43000225ed000230bc00023bae000246c60002520100025d62000268e8000274920002806100028c560002986f0002a4ae0002b1120002bd9b0002ca490002d71d0002e4160002f1340002fe7700030bdf0003196d00032720000334f7000342f40003511600035f5d00036dc800037c5800038b0d000399e60003a8e30003b8040003c74a0003d6b30003e6400003f5f1000405c5000415bc000425d50004361200044671000456f2000467950004785a0004894100049a480004ab700004bcb90004ce220004dfab0004f1530005031b00051501000527060005392900054b6a00055dc800057042000582d90005958d0005a85b0005bb450005ce4a0005e1680005f4a1000607f200061b5c00062ede0006427800065629000669f000067dce000691c10006a5c80006b9e40006ce130006e2560006f6aa00070b1100071f8800073411000748a800075d4f00077205000786c800079b990007b0760007c55e0007da520007ef4f000804570008196700082e7f0008439e000858c400086df000088320000898550008ad8d0008c2c80008d8040008ed4200090280000917bd00092cf8000942320009576800096c9a000981c7000996ef0009ac100009c12a0009d63b0009eb44000a0042000a1536000a2a1d000a3ef9000a53c6000a6885000a7d35000a91d5000aa664000abae1000acf4b000ae3a1000af7e2000b0c0e000b2024000b3422000b4808000b5bd5000b6f88000b8320000b969d000ba9fc000bbd3e000bd062000be366000bf64a000c090d000c1bae000c2e2c000c4086000c52bc000c64cc000c76b6000c8879000c9a14000cab86000cbcce000ccdec000cdede000cefa4000d003d000d10a9000d20e5000d30f3000d40d0000d507c000d5ff6000d6f3e000d7e53000d8d33000d9bdf000daa55000db895000dc69e000dd470000de209000def68000dfc8f000e097b000e162b000e22a0000e2ed9000e3ad5000e4693000e5213000e5d55000e6857000e7319000e7d9b000e87db000e91da000e9b97000ea512000eae49000eb73d000ebfed000ec859000ed07f000ed861000edffc000ee752000eee61000ef529000efbaa000f01e3000f07d4000f0d7d000f12de000f17f6000f1cc5000f214a000f2586000f2978000f2d20000f307e000f3392000f365b000f38da000f3b0d000f3cf6000f3e94000f3fe6000f40ee000f41aa000f421b000f4240
  | 1 => 0x342f000034326000343a80003441400034502000345aa00034702000347e00003491300034a1100034c2300034dd300034fd40003514700035429000356bc000357780003597f00035cb900035fca00036295000364b40003691300036bff00036e910003710000037608000378a900037e1a000380eb000386bb000389c100038c410003900e0003973800039bb50003a2e10003a7290003af380003b4710003b9a90003be4a0003c7150003cd780003d5240003da350003e3d50003eac60003ee750003f4910003fe02000405b700040e26000413df00041edb0004268c00042c890004328600043e17000445d80004502b0004567d000462bd000469f600046f90000479c80004860d0004926700049d370004a5d00004b50f0004befb0004c9170004d2010004e1e50004ec570004fb4d0005049d0005154300051fd10005284c00053330000542ec0005503900055e06000567dd000579960005856b0005903700059a3a0005ac5d0005b91c0005c8e10005d31d0005e5be0005f3350005fac900060ca400061eac000630e300063efe00064c0d000662080006704b00067f8500068cca0006a31f0006b1370006c71d0006d4a30006eb760006f9170007068f000715c500072b1200073d5c00074fdf00075d8b000774d4000783b2000793630007a1070007b8670007c8ed0007dd800007eb34000802b5000815380008261b00083c4100084e2900086456000873b90008842e00089e370008b0ca0008c1da0008d2050008ec290008fdba0009167600092699000940c3000950da0009603800097271000989e000099f770009b35e0009c30d0009dcab0009ec740009fe85000a0dda000a2700000a391a000a4f30000a5e43000a7706000a8b5f000aa371000ababb000ac2c5000ad922000ae891000af921000b131d000b25b1000b3667000b4679000b5fc5000b7009000b88a0000b9852000bb0fb000bc071000bce98000bde75000bf53d000c0831000c1b53000c29c1000c40ab000c509d000c5ebf000c6c6b000c824d000c94fb000ca512000cb6ea000cc88a000ce776000cfec5000d118b000d1108000d2385000d2d13000d3bde000d4ee2000d5e4f000d6a22000d7698000d89c5000d971b000da86e000db41a000dc610000dd155000ddae7000de794000df653000e04dc000e0fe4000e199d000e28b4000e3751000e3bab000e4816000e5606000e63d6000e6a10000e7d0c000e8655000e9c4d000eaa25000eb244000eaeac000eb6b4000eb5d4000ebf39000ec86a000ed165000ed233000eda59000ee247000ee9fe000eecf9000ef3f7000efabc000f0148000f022a000f07dc000f0d54000f1292000f14e3000f1962000f1da7000f21b1000f22af000f25db000f28cc000f2b80000f2e12000f34f6000f3b73000f4240
  | 2 => 0x4997c5000bf13a0004813000068b2e0004053900011f4e000178100005aa78000490f20000c4e8000065630001007700013a210000ae2000018f570008f0400008f04000018f570000ae2000013a2100010077000065630000c4e8000490f20005aa780001781000011f4e0004053900068b2e00048130000bf13a004997c50037c4e3000c84580003aef30007b4dd00030e5a0001419500014c950006ee03000371b30000d0a00000555500013a3e0000f9ca0000ca9c00016bfe000b22c60006cbda0001a50b000090250001779d0000c7150000741f0000b2bd0005bd8400046407000198fc0000f763000507950005484300054e38000af2bc005bfa000028a9df000c92870002f1cd000899d600023e70000159f800011f2c0008017f000280080000d4040000464a00016d250000bfec0000e27a000143b5000d1a2a0004f90e0001a97e000074ae0001a9b80000954a00007fd700009e710006d33e000347530001aaa80000d0740005f78600041e69000600900009ca84006c8bdc001d3d79000c31b300025b7e00092a3b0001a1d70001684e0000f7d20008ce420001cab90000d04000003a0700019533000091ff0000f4e300011f83000eaa57000396c800019f4800005e9a0001ccd200006edf0000884500008c660007b9b700026a840001ae350000b0020006c28b00032db0000691460008be5d0079d88d0015439f000b8e160001ef7900096e05000134a300016f6c0000dae0000954f500014cf00000c80c0000312b0001b270000070c30001031e00010526000fccac00029eb800018c0f00004eab0001e201000053a100008e4100007f5500086b8e0001cd420001a832000098830007673200027d77000707f40007fbda00839fed000fefa6000ad0cf0001a85c000978d40000ebeb000172d60000c9370009a2da0000f9460000be0700002b7f0001c71f00005a1b00010f3d0000f6b8001090c60001f8aa00017530000044410001ec840000414b00009304000078360008ef20000162cc00019da0000089f50007ec920002049c00077232000794d5008a5bda000c7145000a132300017e8a00095f220000bca9000175510000c2390009c6cb0000c29a0000b4050000288a0001d5db00004b5000011b530000f49600110aff00018baa00015e1600003e570001ef8f00003556000097930000773500094db800011c9b0001923900008371000859d30001b5d40007deba00078d9a008eafe3000a2a980009626600016bf8000931b000009ec5000179070000c5b10009cbab00009f2b0000aaeb000027ed0001e0740000423d000128d20000ff9500114b3d000144b50001488a00003c1b0001ed8300002dd900009cba00007cb000098ef50000ef38000187d10000844d0008b24800018669000857a60007ee7c00911c8e0008bf890008d3ac00016eab0008f8cc00008cef00017f2e0000d3c70009b770000089300000a3030000299a0001e7d000003d5f000136ee000118a300115abc000118a3000136ee00003d5f0001e7d00000299a0000a303000089300009b7700000d3c700017f2e00008cef0008f8cc00016eab0008d3ac0008bf890091ec1d
  | 3 => 0x1000000010000000100000001000000010000000100000002000000030000000400000006000000080000000a0000000d00000011000000150000001b0000002100000028000000300000003a00000044000000500000005e0000006c0000007d0000008f000000a3000000b9000000d2000000ec0000010800000127000001490000016d00000193000001bd000001ea000002190000024c00000282000002bc000002f90000033a0000037f000003c70000041400000465000004bb0000051400000573000005d60000063e000006ac0000071e0000079500000813000008950000091e000009ac00000a4000000adb00000b7b00000c2200000cd000000d8500000e4000000f0200000fcc0000109c00001175000012540000133c0000142b00001523000016220000172a0000183a0000195300001a7500001ba000001cd300001e1000001f57000020a60000220000002363000024d000002647000027c80000295400002aea00002c8b00002e3700002fed000031af0000337c00003554000037370000392700003b2200003d2900003f3c0000415c00004387000045bf0000480400004a5600004cb400004f1f000051980000541e000056b10000595200005c0000005ebd000061870000645f0000674600006a3a00006d3e0000704f000073700000769f000079dd00007d2a00008087000083f20000876d00008af800008e920000923c000095f5000099bf00009d990000a1830000a57d0000a9870000ada20000b1cd0000b60a0000ba560000beb40000c3230000c7a30000cc330000d0d50000d5890000da4e0000df240000e40c0000e9050000ee100000f32d0000f85c0000fd9d000102f00001085500010dcc00011355000118f100011e9f0001246000012a32000130180001361000013c1b000142380001486800014eab0001550100015b6a000161e60001687400016f16000175cb00017c920001836d00018a5c0001915d0001987100019f990001a6d40001ae220001b5840001bcf90001c4810001cc1d0001d3cc0001db8e0001e3630001eb4c0001f3490001fb590002037c00020bb2000213fc00021c59000224ca00022d4d000235e400023e8f0002474d0002501d00025901000261f900026b030002742100027d510002869500028fec000299560002a2d20002ac620002b6040002bfb90002c9810002d35c0002dd490002e7490002f15b0002fb7f000305b70003100000031a5c000324c900032f49000339db0003447f00034f35000359fc000364d500036fc000037abc000385ca000390e900039c190003a75b0003b2ad0003be100003c9840003d5090003e09f0003ec440003f7fb000403c100040f9800041b7f000427750004337b00043f9100044bb7000457ec000464300004708300047ce500048956000495d60004a2640004af010004bbac0004c8650004d52c0004e2010004eee30004fbd3000508d0000515da000522f20005301600053d4700054a84000557ce000565240005728600057ff300058d6d00059af10005a8810005b61c0005c3c20005d1730005df2e0005ecf40005fac30006089d000616800006246d000632630006406300064e6b00065c7c00066a96000678b8000686e2000695130006a34d0006b18e0006bfd70006ce260006dc7d0006ead90006f93d000707a6000716160007248b00073306000741860007500b00075e9500076d2300077bb600078a4d000798e80007a7870007b6290007c4ce0007d3770007e2220007f0cf0007ff7f00080e3000081ce400082b9900083a4f00084906000857be0008667700087530000883e9000892a20008a15a0008b0120008bec80008cd7e0008dc320008eae40008f99400090842000916ee000925970009343d000942e00009517f0009601a00096eb200097d4500098bd400099a5d0009a8e20009b7620009c5dc0009d4500009e2be0009f1260009ff88000a0de2000a1c35000a2a81000a38c6000a4702000a5536000a6362000a7186000a7fa0000a8db1000a9bb9000aa9b7000ab7ab000ac595000ad375000ae14a000aef14000afcd2000b0a85000b182d000b25c8000b3357000b40da000b4e50000b5bb9000b6915000b7663000b83a3000b90d5000b9dfa000bab0f000bb816000bc50e000bd1f6000bded0000beb99000bf852000c04fb000c1194000c1e1c000c2a93000c36f9000c434d000c4f90000c5bc1000c67df000c73ec000c7fe5000c8bcc000c97a0000ca360000caf0d000cbaa7000cc62c000cd19d000cdcf9000ce841000cf374000cfe92000d099b000d148e000d1f6b000d2a33000d34e4000d3f7f000d4a03000d5470000d5ec7000d6906000d732e000d7d3e000d8736000d9117000d9adf000da48f000dae26000db7a5000dc10a000dca56000dd389000ddca3000de5a2000dee88000df754000e0006000e089d000e1119000e197b000e21c2000e29ee000e31fe000e39f3000e41cd000e498b000e512c000e58b2000e601c000e6769000e6e9a000e75ae000e7ca6000e8380000e8a3d000e90de000e9761000e9dc6000ea40e000eaa38000eb044000eb632000ebc03000ec1b5000ec748000eccbd000ed214000ed74c000edc65000ee160000ee63b000eeaf8000eef95000ef413000ef871000efcb1000f00d0000f04d0000f08b1000f0c71000f1012000f1393000f16f4000f1a35000f1d55000f2056000f2336000f25f6000f2895000f2b15000f2d73000f2fb1000f31cf000f33cc000f35a8000f3764000f38ff000f3a79000f3bd2000f3d0b000f3e23000f3f1a000f3ff0000f40a5000f4139000f41ac000f41ff000f4230000f4241
  | 4 => 0xf4226000f4240000f4211000f4206000f410e000f40aa000f3f8d000f3f02000f3ce7000f3c05000f39fd000f38f4000f35a0000f343d000f314b000f2fc3000f2b34000f2955000f2574000f2371000f1da2000f1b46000f1685000f1404000f0d36000f0a5f000f04b9000f01be000ef97b000ef62a000eefab000eec37000ee392000ee052000ed974000ed609000ecc61000ec8b6000ec0ff000ebd2c000eb32f000eaf1b000ea695000ea25a000e9749000e92cf000e897b000e84d8000e798a000e74ac000e6a95000e6590000e590f000e53cd000e48fa000e4394000e36e6000e3148000e25b8000e1ff5000e1218000e0c1f000dffe9000df9d1000decc6000de6d4000dda7c000dd4a0000dc64a000dc03f000db348000dad1b000d9efd000d98a2000d8aff000d8483000d7559000d6eb3000d6077000d59ab000d4af6000d4406000d3538000d2e26000d1e2b000d16f1000d079c000d0044000cf075000ce8f8000cd929000cd18f000cc0d3000cb914000ca8c9000ca0f1000c921d000c89e3000c79b6000c723b000c6180000c59e6000c494e000c419c000c3132000c2965000c1865000c107e000bff5e000bf75c000be5f3000bddde000bcd3e000bc50d000bb34e000bab0a000b9966000b9107000b7efe000b7691000b6577000b5cf5000b4aa8000b4215000b3014000b2773000b158d000b0c54000afd7e000af357000ae4ed000adab6000acd92000ac353000ab538000aaaeb000a9eac000a9451000a867a000a7c19000a6f86000a6522000a577b000a4d13000a4162000a36f1000a2990000a1f19000a1316000a089f0009fb950009f11a0009e5dd0009db650009cea10009c4280009b8a70009ae2e0009a1fc000999d3000993dc00098a860009813b000977fc0009705e0009672900095dff000954df00094e600009454500093c340009332e00092b9c000922a0000919aa000910bf00090a9e000901b70008f8da0008f0060008e8730008dfa70008d6e40008ce280008c77f0008bec60008b6170008ad6e0008a5e900089d47000894af00088c1e00088cc800088a1d000889b40008871a0008881900088589000885190008829a000883ae00088154000880bd00087ee400087f2100087d3000087c4800087a8c00087aea0008797d0008780d000876950008766b00087450000873be000871b5000872860008708d00086fef00086e0a00086e6300086c8a00086bee00086a2900086c0000086c6b00086dde00086e4e0008707a000870e800087244000872b70008750800087574000876a500087717000878c90008793900087a5000087ac500087c7700087ce600087dd200087e4600087f7c00087fed000880c10008813800088253000882c500088369000883e000088495000885090008859600088611
  | 5 => 0x43254b000e7426000723b3000489aa00034dd20002a2c5000253270004998900041e600001aa6d00017ae6000167f1000162760001788100020eff000846490008464900020eff0001788100016276000167f100017ae60001aa6d00041e6000049989000253270002a2c500034dd2000489aa000723b3000e74260043254b0037d1eb000d631d0006c51800046b4d000335b300028e2a00024855000558d80003815b00019d5700017211000165e500015e1c0001752100021ca10009cf410006ecc50001f2c100016e9c000160ce00016422000175620001a8b10004dab80003f81c0002492d00029ddb00035951000496d100073f1d000f0942004f5c30002cd336000bcd3b00061e8f000511f40003156500025bd4000224d6000640810002f3df00017e260001589d00019f58000154f0000161b300021702000b8b670005afc80001c614000155570001974d00015c0200015e67000194a20005c13f000363cd000224c0000279e20003fee50004974a00070038000ee441005ba5860022b9530009eae500054578000600c90002bca70002126a0001ed8c0007532000026add00015098000131b30001f22b000133d600013fd40001fb89000d7d800004853700018ad600012ee80001e7da00013a9b000138e9000171130006d60c0002d0610001ea3d00023b670004ebd300043e3100066f9d000e11680068b735001978e10007d16a000442340007211600023e510001b4790001a2a8000892d10001e1a4000115d20000fe30000258dc0001013400010f800001c5d6000fa739000368cb000142470000fc0200024da5000106c5000105bf00013d8500081ce90002387100019a6c0001e2d4000614b500039f0700058ac1000c7a6500769396001063c40008d4e50003038800084985000198e40001f6c700013ade0009cb2500014e5800013a970000b9300002c6960000bb3300011b570001683b0011931600024b5900012cd20000b8080002bc170000bebc000130860000f22f00096575000190150001d97c0001655d00075af60002af080006d13a0009b181007f7b24000ad2f00009c6ee0002222b0009336e00011d1f00023c060000dd58000abc4f0000ce2c000165b50000855e0003236500008241000132e20000f1d200130c0b00014a42000134ee000080d800031b53000086b200015f450000ac87000a717f0000fa2f000223700001071f00087f6a0001f41f000839d60007a4710083f824000a7c180009cee50002299c0009593b00011d23000250480000c83d000ac6950000a1b400017498000089b900033f79000084be00013b72000105cf0012c3f20001310600013ada0000853700033b44000089100001716400009e5d000aa0c80000c6d300024322000114aa0008fbfc00020be30008ff2c0008cd8b0081734600099ba900096d7b00021a67000931f7000118b700024bfb0000c319000ab54800009c7d0001749600008952000340f1000084ea00013bf8000119230012c4530001192300013bf8000084ea000340f1000089520001749600009c7d000ab5480000c31900024bfb000118b7000931f700021a6700096d7b00099ba900816bbd
  | _ => 0

private def slot (f i : ℕ) := (witnessWord f >>> (32*i)) % 2^32
private abbrev scale : ℕ := 1000000
private abbrev probScale : ℕ := 16777216
private def base : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def offset (tree : Bool) := if tree then 3 else 0
private def gate (tree : Bool) := slot (offset tree)
private def pot (tree : Bool) (i : ℕ) := slot (offset tree+1) (min i (511-i))
private def penalty (tree : Bool) : ℕ := if tree then 30000 else 62500
private def rate (tree : Bool) : ℕ := if tree then 2840000 else 3170000

private def interpolatedProb (tree : Bool) (i j : ℕ) :=
  let k := (2*i+1)/64
  let t := (2*i+1)%64
  let knot := slot (offset tree+2)
  ((64-t)*knot (32*k+j) + t*knot (32*(k+1)+j))/64

private def probNum (tree : Bool) (i j : ℕ) :=
  max 1 (if i < 256 then interpolatedProb tree i j else interpolatedProb tree (511-i) (31-j))

-- Three rounded Newton steps propose an upper square root. Only the last quotient
-- inequality is needed for soundness, independently of the two initial refinements.
private def rootGuess (N : ℕ) :=
  let a := 1 <<< (N.log2/2+1)
  let b := (a+N/a)/2
  max 1 ((b+N/b)/2)

private def rootUpper (N : ℕ) := min (1+(rootGuess N+N/rootGuess N)/2) (2^114)

private theorem root_upper {N : ℕ} (hn : N < (2^114)^2) : N < (rootUpper N)^2 := by
  let u := rootGuess N
  let w := N/u
  let k := 1+(u+w)/2
  have hu : 0 < u := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..)
  have lt : N < (w+1)*u := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
  have le : u+w+1 ≤ k+k := by dsimp only [k]; omega
  have H := Nat.mul_le_mul_right u le
  have A : (N:ℤ) < (w+1)*u := by exact_mod_cast lt
  have B : ((u:ℤ)+w+1)*u ≤ (k+k)*u := by exact_mod_cast H
  have C : (N:ℤ) < (k:ℤ)^2 := by nlinarith only [A,B,sq_nonneg ((k:ℤ)-u)]
  change N < (min k (2^114))^2
  rcases le_total k (2^114) with h|h
  · rw [min_eq_left h]; exact_mod_cast C
  · rwa [min_eq_right h]

private def charge (tree : Bool) (h : ℕ) : ℕ :=
  if tree then rootUpper (scale^2*probScale^3/h^3) else 1+scale*probScale^2/h^2

private def nextBit (i j : ℕ) := (i+(j%2)*512)/2
private def bitGate (tree : Bool) (i j : ℕ) := gate tree (if j%2=0 then i else 511-i)

private def numerator (tree : Bool) : List Bool → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | b::l, i, j => (if b then penalty tree else bitGate tree i j) *
      numerator tree l (nextBit i j) (j/2)

private def maskDigits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, s => decide (2^n ≤ s) :: maskDigits n (s % 2^n)

private def packed (tree : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n+1, i, j => (bitGate tree i j + penalty tree * base^(2^n)) *
      packed tree n (nextBit i j) (j/2)

private def totalNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => totalNat f n + f n

private def leafFactor (tree : Bool) (i j : ℕ) :=
  pot tree ((j*512+i)/32) * charge tree (probNum tree i j)

-- At each binary split the low fields retain the cosine weights and the high fields
-- charge the query penalty. Combining the two subtrees visits each child only once.
private def packedBranches (tree : Bool) (origin : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, j, _ => leafFactor tree origin j
  | n+1, i, j, stride =>
    let skip := penalty tree <<< (384*2^n)
    (gate tree i+skip) * packedBranches tree origin n (i/2) j (2*stride) +
      (gate tree (511-i)+skip) * packedBranches tree origin n ((i+512)/2) (j+stride) (2*stride)

private def packedRow (tree : Bool) (i : ℕ) := packedBranches tree i 5 i 0 1

private def fieldAt (v s : ℕ) := (v >>> (384*s)) % base

private def rowTest (tree : Bool) (i : ℕ) : Bool :=
  let v := packedRow tree i
  let threshold := rate tree * pot tree i * scale^5
  Nat.ble 1 (pot tree i) && Nat.ble (totalNat (probNum tree i) 32) probScale &&
    testRange (fun s => Nat.ble (fieldAt v s) threshold) 0 32

private def testCells (tree : Bool) (chunk : ℕ) :=
  testRange (rowTest tree) (16*chunk) 16

private theorem total_nat_eq (f : ℕ → ℕ) (n : ℕ) : totalNat f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [totalNat]
  | succ n ih => rw [totalNat,ih,sum_range_succ]

private theorem mask_index (l : List Bool) : ∃ s < 2^l.length, maskDigits l.length s=l := by
  induction l with
  | nil => exact ⟨0,by decide,rfl⟩
  | cons b l ih =>
    obtain ⟨s,hs,he⟩ := ih
    cases b
    · refine ⟨s,by simpa only [List.length_cons,pow_succ] using (show s < 2^l.length*2 by omega),?_⟩
      simp [maskDigits,Nat.not_le.mpr hs,Nat.mod_eq_of_lt hs,he]
    · refine ⟨s+2^l.length,by simp only [List.length_cons,pow_succ]; omega,?_⟩
      simp [maskDigits,Nat.mod_eq_of_lt hs,he]

private theorem packed_expansion (tree : Bool) (n i j : ℕ) :
    packed tree n i j = ∑ s ∈ range (2^n), base^s * numerator tree (maskDigits n s) i j := by
  induction n generalizing i j with
  | zero => simp [packed,maskDigits,numerator]
  | succ n ih =>
    let D := 2^n
    have lo (s : ℕ) (hs : s ∈ range D) :
        maskDigits (n+1) s = false::maskDigits n s := by
      simp [maskDigits,Nat.not_le.mpr (mem_range.mp hs),Nat.mod_eq_of_lt (mem_range.mp hs),D] at *
    have hi (s : ℕ) (hs : s ∈ range D) :
        maskDigits (n+1) (D+s) = true::maskDigits n s := by
      simp [maskDigits,D,Nat.mod_eq_of_lt (mem_range.mp hs)]
    rw [packed,ih,show 2^(n+1)=D+D by simp [D,pow_succ,Nat.mul_two],sum_range_add,add_mul,mul_sum,mul_sum]
    congr 1
    · exact sum_congr rfl fun s hs => by rw [lo s hs,numerator]; simp only [Bool.false_eq_true,ite_false]; ring
    · exact sum_congr rfl fun s hs => by rw [hi s hs,numerator,pow_add]; simp only [ite_true]; dsimp only [D]; ring

private theorem extract_field (n s : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < base) (hs : s < n) :
    (∑ j ∈ range n, base^j*f j)/base^s % base = f s := by
  induction n generalizing s f with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_zero,one_mul,pow_succ',mul_assoc,← mul_sum]
    cases s with
    | zero => simp [Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ s =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_add_div (by decide : 0 < base),
        Nat.div_eq_of_lt (hf 0 (by omega)),add_zero]
      exact ih s (fun j => f (j+1)) (fun j hj => hf _ (by omega)) (by omega)

private theorem num_cap (tree : Bool) (l : List Bool) (i j : ℕ) :
    numerator tree l i j ≤ (2^32)^l.length := by
  induction l generalizing i j with
  | nil => simp [numerator]
  | cons b l ih =>
    rw [numerator,List.length_cons,pow_succ']
    have step : (if b then penalty tree else bitGate tree i j) ≤ 2^32 := by
      cases b
      · exact (Nat.mod_lt _ (by decide)).le
      · change penalty tree ≤ 2^32
        cases tree <;> decide
    exact Nat.mul_le_mul step (ih ..)

private theorem parity_nat (n : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (2*n), f j = ∑ j ∈ range n, (f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]; ring

private theorem branches_eq (tree : Bool) (origin n i j stride : ℕ) :
    packedBranches tree origin n i j stride =
      ∑ k ∈ range (2^n), leafFactor tree origin (j+k*stride)*packed tree n i k := by
  induction n generalizing i j stride with
  | zero => simp [packedBranches, packed]
  | succ n ih =>
    rw [packedBranches, ih, ih, mul_sum, mul_sum, ← sum_add_distrib, pow_succ',parity_nat]
    apply sum_congr rfl
    intro k _
    have s : penalty tree <<< (384*2^n) = penalty tree * base^(2^n) := by
      exact (Nat.shiftLeft_eq ..).trans (congrArg (penalty tree * ·)
        ((pow_mul 2 384 (2^n)).trans (congrArg (·^(2^n)) (by decide +kernel : 2^384=base))))
    have even : 2*k/2=k := by omega
    have odd : (2*k+1)/2=k := by omega
    have mod₀ : 2*k%2=0 := by omega
    have mod₁ : (2*k+1)%2=1 := by omega
    simp only [packed,s,bitGate,nextBit,even,odd,mod₀,mod₁,ite_true, Nat.zero_mul,Nat.add_zero,
      one_ne_zero,ite_false,Nat.one_mul]
    rw [show j+k*(2*stride)=j+2*k*stride by ring,
      show j+stride+k*(2*stride)=j+(2*k+1)*stride by ring]
    ring

private theorem field_eq_row (tree : Bool) (i : ℕ) (l : List Bool) (hl : l.length=5) :
    ∃ s < 32, fieldAt (packedRow tree i) s =
      ∑ j ∈ range 32, leafFactor tree i j*numerator tree l i j := by
  obtain ⟨s,hs,he⟩ := mask_index l
  rw [hl] at hs he
  let f (a : ℕ) := ∑ j ∈ range 32, leafFactor tree i j*numerator tree (maskDigits 5 a) i j
  have pe : packedRow tree i = ∑ a ∈ range 32, base^a*f a := by
    rw [packedRow,branches_eq]
    simp only [Nat.mul_one,Nat.zero_add]
    simp_rw [packed_expansion, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [show f a = _ from rfl, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have cap (a : ℕ) (_ : a < 32) : f a < base := by
    have c (j : ℕ) : leafFactor tree i j ≤ 2^32 * 2^116 := by
      apply Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 2^32)))
      dsimp only [charge]
      split
      · exact (min_le_right .. : rootUpper _ ≤ 2^114).trans (by decide)
      · exact (Nat.add_le_add_left (Nat.div_le_self ..) 1).trans (by decide)
    have len (n k : ℕ) : (maskDigits n k).length=n := by
      induction n generalizing k <;> simp [maskDigits, *]
    have h (j : ℕ) (_ : j ∈ range 32) := Nat.mul_le_mul (c j) (num_cap tree (maskDigits 5 a) i j)
    have b := sum_le_sum h
    simp only [len,sum_const,card_range,nsmul_eq_mul] at b
    exact b.trans_lt (by decide)
  refine ⟨s,hs,?_⟩
  rw [fieldAt,Nat.shiftRight_eq_div_pow,show 2^(384*s)=base^s from (pow_mul 2 384 s).trans (congrArg (·^s) (by decide +kernel : 2^384=base)),pe,
    extract_field 32 s f cap hs]
  simp only [f,he]

private theorem scalar_row (tree : Bool) {i : ℕ} (hi : rowTest tree i = true) (l : List Bool) (hl : l.length=5) :
    1 ≤ pot tree i ∧ (∑ j ∈ range 32, probNum tree i j) ≤ probScale ∧
      (∑ j ∈ range 32, leafFactor tree i j*numerator tree l i j) ≤ rate tree*pot tree i*scale^5 := by
  simp only [rowTest,Bool.and_eq_true,Nat.ble_eq,total_nat_eq] at hi
  obtain ⟨s,hs,e⟩ := field_eq_row tree i l hl
  have h := test_range_sound hi.2 hs
  simpa only [zero_add,Nat.ble_eq,e] using And.intro hi.1.1 (And.intro hi.1.2 h)

-- Reflection interchanges the inverse branches. Each verified half-grid row therefore
-- certifies its reflected row for every mask at once.
private theorem pot_reflect (tree : Bool) {i : ℕ} (hi : i < 512) : pot tree (511-i) = pot tree i := by
  rw [pot,pot,show 511-(511-i)=i by omega,min_comm]

private theorem prob_reflect (tree : Bool) {i j : ℕ} (hi : i < 512) (hj : j < 32) :
    probNum tree (511-i) (31-j) = probNum tree i j := by
  by_cases h : i < 256
  · simp [probNum,h,show ¬511-i<256 by omega,show 511-(511-i)=i by omega,show 31-(31-j)=j by omega]
  · simp [probNum,h,show 511-i<256 by omega]

private theorem branches_reflect (tree : Bool) {o : ℕ} (ho : o < 512) (n i j stride : ℕ)
    (hi : i < 512) (hj : j < stride) (hs : stride*2^n = 32) :
    packedBranches tree (511-o) n (511-i) (stride-1-j) stride = packedBranches tree o n i j stride := by
  induction n generalizing i j stride with
  | zero =>
    simp only [pow_zero,mul_one] at hs
    subst stride
    simp only [packedBranches,leafFactor,prob_reflect tree ho hj]
    rw [show ((31-j)*512+(511-o))/32=511-(j*512+o)/32 by omega,
      pot_reflect tree (by omega)]
  | succ n ih =>
    have he : 2*stride*2^n = 32 := by simpa only [pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2] using hs
    have lo := ih (i/2) j (2*stride) (by omega) (by omega) he
    have up := ih ((i+512)/2) (j+stride) (2*stride) (by omega) (by omega) he
    rw [packedBranches,packedBranches,show 511-(511-i)=i by omega,
      show (511-i)/2=511-(i+512)/2 by omega,show (511-i+512)/2=511-i/2 by omega,
      show stride-1-j+stride=2*stride-1-j by omega,
      show stride-1-j=2*stride-1-(j+stride) by omega,lo,up,add_comm]

private theorem row_reflect (tree : Bool) {i : ℕ} (hi : i < 512) : rowTest tree (511-i) = rowTest tree i := by
  have cols : totalNat (probNum tree (511-i)) 32 = totalNat (probNum tree i) 32 := by
    rw [total_nat_eq,total_nat_eq,← sum_range_reflect (probNum tree (511-i)) 32]
    exact sum_congr rfl fun j hj => prob_reflect tree hi (mem_range.mp hj)
  have row := branches_reflect tree hi 5 i 0 1 hi (by decide) (by decide)
  simp only [rowTest,packedRow,row,cols,pot_reflect tree hi]

private theorem checked_row (tree : Bool) (i : ℕ) (hi : i < 512) : rowTest tree i = true := by
  have full : testRange (testCells tree) 0 16 = true := by
    cases tree <;> decide +kernel
  have lower (j : ℕ) (hj : j < 256) : rowTest tree j = true := by
    have outer := test_range_sound full (i := j/16) (by omega)
    rw [zero_add] at outer
    have h := test_range_sound outer (Nat.mod_lt j (by decide : 0 < 16))
    simpa only [Nat.div_add_mod] using h
  by_cases h : i < 256
  · exact lower i h
  · rw [← row_reflect tree hi]; exact lower _ (by omega)

private def gateTest (tree : Bool) (i : ℕ) : Bool :=
  if tree then Nat.ble ((node 1 i)^7*scale^2) ((gate tree i)^2 * 100000000^7)
  else Nat.ble ((node 1 i)^8*scale) (gate tree i * 100000000^8)

private theorem gate_rows (tree : Bool) (i : ℕ) (hi : i < 512) : gateTest tree i = true := by
  have h : testRange (fun a => testRange (gateTest tree) (32*a) 32) 0 16 = true := by
    cases tree <;> decide +kernel
  have outer := test_range_sound h (i := i/32) (by omega)
  rw [zero_add] at outer
  have inner := test_range_sound outer (Nat.mod_lt i (by decide : 0 < 32))
  simpa only [Nat.div_add_mod] using inner
private noncomputable def exponent (tree : Bool) : ℝ := if tree then 7/2 else 8
private noncomputable def theta (tree : Bool) : ℝ := if tree then 4/7 else 1/2
private def momentOrder (tree : Bool) : ℝ := if tree then 1 else 2
private noncomputable def unitValue (a : ℕ) : ℝ := a/scale

private theorem power_gate (tree : Bool) (i : ℕ) (hi : i < 512) :
    Real.cos (Real.pi*((i:ℝ)/512)/2)^(exponent tree) ≤ unitValue (gate tree i) := by
  let x := Real.cos (Real.pi*i/1024)
  have hx : 0 ≤ x := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [Real.pi_pos, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) i)],
    by have h : (i:ℝ) ≤ 512 := by exact_mod_cast hi.le
       linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]⟩
  have upper := (grid_cos_bounds i (by omega)).2
  change 100000000*x ≤ _ at upper
  rw [show Real.pi*((i:ℝ)/512)/2=Real.pi*i/1024 by ring]
  change x^exponent tree ≤ _
  have num := gate_rows tree i hi
  cases tree
  · simp only [gateTest,Bool.false_eq_true,ite_false,Nat.ble_eq] at num
    change x^(8:ℝ) ≤ (gate false i:ℝ)/1000000
    rw [Real.rpow_ofNat,le_div_iff₀ (by norm_num)]
    have a := pow_le_pow_left₀ (mul_nonneg (by norm_num) hx) upper 8
    rw [mul_pow] at a
    have h : (node 1 i:ℝ)^8*1000000 ≤ (gate false i:ℝ)*100000000^8 := by
      exact_mod_cast num
    linarith only [a,h]
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by dsimp [unitValue]; positivity)
    rw [← Real.rpow_mul_natCast hx,show exponent true * (2:ℕ) = (7:ℕ) by norm_num [exponent],Real.rpow_natCast]
    change _ ≤ ((gate true i:ℝ)/1000000)^2
    rw [div_pow, le_div_iff₀ (by norm_num)]
    have a := pow_le_pow_left₀ (mul_nonneg (by norm_num) hx) upper 7
    rw [mul_pow] at a
    have h : (node 1 i:ℝ)^7*1000000^2 ≤ (gate true i:ℝ)^2*100000000^7 := by
      exact_mod_cast (Nat.le_of_ble_eq_true num : (node 1 i)^7*scale^2 ≤ (gate true i)^2*100000000^7)
    linarith only [a,h]

private theorem numerator_eq (tree : Bool) (l : List Bool) (i j : ℕ) :
    (numerator tree l i j:ℝ)/(scale:ℝ)^l.length =
      unitValue (penalty tree)^l.count true * envelope 512 (fun h => unitValue (gate tree h)) l j i := by
  induction l generalizing i j with
  | nil => simp [numerator,envelope]
  | cons b l ih =>
    rw [numerator,List.length_cons,pow_succ',Nat.cast_mul,mul_div_mul_comm,ih,envelope]
    cases b
    · by_cases h : j%2=0 <;> simp [bitGate,unitValue,nextBit,h,mul_left_comm]
    · simp [unitValue,nextBit,pow_succ,mul_comm,mul_assoc]

private theorem charge_sound (tree : Bool) {h : ℕ} (hh : 0 < h) :
    1 ≤ (unitValue (charge tree h))^(theta tree/2) * ((h:ℝ)/probScale)^(1-theta tree) := by
  let q := charge tree h
  have qp : 0 ≤ (q:ℝ)/1000000 := by positivity
  have pp : 0 ≤ (h:ℝ)/16777216 := by positivity
  cases tree
  · have H : scale*probScale^2 ≤ q*h^2 := by
      apply le_of_lt
      apply (Nat.div_lt_iff_lt_mul (pow_pos hh 2)).mp
      change _ < (1+_); omega
    have h' : (1000000:ℝ)*16777216^2 ≤ q*h^2 := by exact_mod_cast H
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg (Real.rpow_nonneg qp _) (Real.rpow_nonneg pp _))
    rw [mul_pow, ← Real.rpow_mul_natCast qp, ← Real.rpow_mul_natCast pp,one_pow]
    norm_num [theta,unitValue,probScale] at *
    linarith only [h']
  · have H : scale^2*probScale^3 ≤ q^2*h^3 := by
      apply le_of_lt
      apply (Nat.div_lt_iff_lt_mul (pow_pos hh 3)).mp
      exact root_upper ((Nat.div_le_self ..).trans_lt (by decide : scale^2*probScale^3 < (2^114)^2))
    have h' : (1000000:ℝ)^2*16777216^3 ≤ (q:ℝ)^2*h^3 := by exact_mod_cast H
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (mul_nonneg (Real.rpow_nonneg qp _) (Real.rpow_nonneg pp _))
    rw [mul_pow, ← Real.rpow_mul_natCast qp, ← Real.rpow_mul_natCast pp,one_pow]
    norm_num [theta,unitValue,probScale] at *
    linarith only [h']

private def cellNext (i : Fin 512) (j : ℕ) : Fin 512 :=
  ⟨((j%32)*512+i.val)/32, by have := i.isLt; have := Nat.mod_lt j (by decide : 0 < 32); omega⟩

private noncomputable def fiveCode (tree : Bool) (checks : ∀ i < 512, rowTest tree i = true) :
    WeightedBlockCode 5 (momentOrder tree) (theta tree)
      ((unitValue (penalty tree))^(theta tree/2)) (unitValue (rate tree)) (Fin 512) where
  cell i := {x | (i.val:ℝ) ≤ 512*x ∧ 512*x ≤ i.val+1}
  covers x hx := by
    have lo : 0 ≤ 512*x := by positivity [hx.1]
    have hi : ⌊512*x⌋₊ < 512 := (Nat.floor_lt lo).mpr (by norm_num; linarith only [hx.2])
    exact ⟨⟨_,hi⟩,Nat.floor_le lo,(Nat.lt_floor_add_one _).le⟩
  nextState := cellNext
  nextMem i j hj x hx := by
    obtain ⟨a,b⟩ := hx
    norm_num only [show (2:ℝ)^5=32 by norm_num,Set.mem_ofPred_eq]
    change ((cellNext i j).val:ℝ) ≤ 512*((j+x)/32) ∧ 512*((j+x)/32) ≤ ((cellNext i j).val:ℝ)+1
    change (i.val:ℝ) ≤ 512*x at a
    change 512*x ≤ (i.val:ℝ)+1 at b
    have je : j%32=j := Nat.mod_eq_of_lt hj
    let k := (j*512+i.val)/32
    have lo : (k:ℝ)*32 ≤ j*512+i.val := by exact_mod_cast Nat.div_mul_le_self (j*512+i.val) 32
    have hi : (j:ℝ)*512+i.val+1 ≤ ((k:ℝ)+1)*32 := by
      exact_mod_cast (show j*512+i.val+1 ≤ (k+1)*32 by dsimp [k]; omega)
    simp only [cellNext,je]; change (k:ℝ) ≤ _ ∧ _ ≤ (k:ℝ)+1
    constructor <;> linarith only [lo,hi,a,b]
  prob i j := (probNum tree i j:ℝ)/probScale
  probNonneg _ _ := by positivity
  mass i := by
    rw [← sum_div, div_le_one (by norm_num : 0 < (probScale:ℝ)), ← Nat.cast_sum]
    exact_mod_cast (scalar_row tree (checks _ i.isLt) (List.replicate 5 false) (by simp)).2.1
  energy l i j := ((numerator tree l i j:ℝ)/(scale:ℝ)^l.length) * unitValue (charge tree (probNum tree i j))
  energyNonneg _ _ _ := by dsimp [unitValue]; positivity
  childBound l hl i j _ x hx := by
    let c := unitValue (penalty tree)
    let β := theta tree/2
    let p := (probNum tree i j:ℝ)/probScale
    let q := unitValue (charge tree (probNum tree i j))
    let E := (numerator tree l i j:ℝ)/(scale:ℝ)^l.length
    have cn : 0 ≤ c := by dsimp [c,unitValue]; positivity
    have hn : 0 ≤ β := by cases tree <;> norm_num [β,theta]
    have a : 0 ≤ exponent tree := by cases tree <;> norm_num [exponent]
    have b : exponent tree * β = momentOrder tree := by cases tree <;> norm_num [β,theta,exponent,momentOrder]
    have t := word_envelope _ (sampled_rows a (by decide : 0 < 512) _ (power_gate tree)) l j i i.isLt hx.1 hx.2
    have loc : c^l.count true * wordValue false l (j+x)^(exponent tree) ≤ E := by
      rw [show E = _ from numerator_eq tree l i j]
      exact mul_le_mul_of_nonneg_left t (pow_nonneg cn _)
    have qt : 1 ≤ q^β*p^(1-theta tree) := charge_sound tree (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..))
    have En : 0 ≤ E := by dsimp [E]; positivity
    have qn : 0 ≤ q := by dsimp [q,unitValue]; positivity
    have h := Real.rpow_le_rpow (mul_nonneg (pow_nonneg cn _) (Real.rpow_nonneg (value_nonneg ..) _)) loc hn
    rw [Real.mul_rpow (pow_nonneg cn _) (Real.rpow_nonneg (value_nonneg ..) _),← Real.rpow_mul (value_nonneg ..),b] at h
    change (c^β)^l.count true * wordValue false l (j+x)^(momentOrder tree) ≤ (E*q)^β*p^(1-theta tree)
    rw [Real.mul_rpow En qn,mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_right (Real.rpow_nonneg En _) qt)
    convert h using 2
    rw [← Real.rpow_mul_natCast cn,← Real.rpow_natCast_mul cn,mul_comm]
  potential i := pot tree i
  potentialOne i := by exact_mod_cast (scalar_row tree (checks _ i.isLt) (List.replicate 5 false) (by simp)).1
  row l hl i := by
    have h := (scalar_row tree (checks _ i.isLt) l hl).2.2
    have cast : ∑ j ∈ range 32, ((leafFactor tree i j:ℕ):ℝ)*numerator tree l i j ≤
        (rate tree:ℝ)*pot tree i*(scale:ℝ)^5 := by exact_mod_cast h
    dsimp only [unitValue]
    rw [hl]
    apply (mul_le_mul_iff_of_pos_right (show 0 < (scale:ℝ)^6 by positivity)).mp
    rw [sum_mul]
    convert cast using 1
    · apply sum_congr rfl
      intro j hj
      have hj32 : j < 32 := mem_range.mp hj
      simp [cellNext,leafFactor,Nat.mod_eq_of_lt hj32]
      ring
    · ring

open Filter

private theorem five_decay {b θ w Λ ρ : ℝ} (C : WeightedBlockCode 5 b θ (w^(θ/2)) Λ (Fin 512))
    (hw : 0 < w) (hw' : w ≤ 1) (hl : 0 < Λ) (ht : 0 < θ) (hu : θ < 1) (hρ : ρ ≤ 1)
    (rateNeg : θ*Real.log Λ/5 - (1-θ)*Real.log 2 - 2*ρ*Real.log (w^(θ/2)) < 0) :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, (k:ℝ) ≤ ρ*(2*n) →
      (∑ r ∈ oddOrders n, worstMaskMoment (2*n) k r b)/(oddOrders n).card ≤ Real.exp (-c*(2*n)) := by
  rw [Real.log_rpow hw] at rateNeg
  let c := -(θ*Real.log Λ/5 - (1-θ)*Real.log 2 - 2*ρ*(θ/2*Real.log w))/8
  have hc : 0 < c := by dsimp [c]; linarith only [rateNeg]
  obtain ⟨K,hK,bound⟩ := weightedBlockCode_simultaneous_bound C (by decide) hw hw' hl ht hu
  obtain ⟨N,hN⟩ := exists_nat_ge (Real.log K/c)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (divisor_budget c hc)
  refine ⟨c,hc,max 2 (max N J),?_⟩
  intro n hn k hk
  have two : 2 ≤ n := by omega
  have NN : N ≤ n := by omega
  have Kbound := (div_le_iff₀ hc).mp (hN.trans (by exact_mod_cast NN : (N:ℝ) ≤ n))
  have km : k ≤ 2*n := by exact_mod_cast hk.trans (mul_le_of_le_one_left (by positivity) hρ)
  apply (bound n two k km).trans
  have db : (maxDivisorCount (2^(2*n)):ℝ) ≤ Real.exp (c*(2*n)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hJ (2*n) (by omega)
  grw [db] <;> try exact sub_nonneg.mpr hu.le
  rw [← Real.exp_log hK, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    Real.rpow_def_of_pos hw,Real.rpow_def_of_pos hl,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [← Real.exp_add,Real.exp_le_exp]
  have kb := mul_le_mul_of_nonpos_right hk (Real.log_nonpos hw.le hw')
  have kb' := mul_le_mul_of_nonneg_left kb ht.le
  have cn := mul_nonneg hc.le (Nat.cast_nonneg n)
  have cn' := mul_nonneg cn ht.le
  have ceq : 8*c*n = -(θ*Real.log Λ/5 - (1-θ)*Real.log 2 - 2*ρ*(θ/2*Real.log w))*n := by
    dsimp only [c]; ring
  push_cast
  nlinarith only [kb',cn,cn',ceq,Kbound]

private theorem tree_rate :
    theta true * Real.log (unitValue (rate true))/5 - (1-theta true)*Real.log 2 -
      2*(11/125)*Real.log ((unitValue (penalty true))^(theta true/2)) < 0 := by
  have h : (71:ℝ)^100*100^44 < 25^100*3^44*2^375 := by
    exact_mod_cast (by decide +kernel : (71:ℕ)^100*100^44 < 25^100*3^44*2^375)
  have he := Real.log_lt_log (by positivity) h
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Nat.cast_ofNat] at he
  change 4/7*Real.log (2840000/1000000)/5 - (1-4/7)*Real.log 2 -
    2*(11/125)*Real.log ((30000/1000000:ℝ)^((4/7:ℝ)/2)) < 0
  rw [show (2840000/1000000:ℝ)=71/25 by norm_num,show (30000/1000000:ℝ)=3/100 by norm_num,
    Real.log_rpow (by norm_num),Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num)]
  linarith only [he]

private theorem diagonal_rate :
    theta false * Real.log (unitValue (rate false))/5 - (1-theta false)*Real.log 2 -
      2*(1/6)*Real.log ((unitValue (penalty false))^(theta false/2)) < 0 := by
  have h : (317:ℝ)^3 < 100^3*2^5 := by norm_num
  have he := Real.log_lt_log (by positivity) h
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Nat.cast_ofNat] at he
  change 1/2*Real.log (3170000/1000000)/5 - (1-1/2)*Real.log 2 -
    2*(1/6)*Real.log ((62500/1000000:ℝ)^((1/2:ℝ)/2)) < 0
  rw [show (3170000/1000000:ℝ)=317/100 by norm_num,show (62500/1000000:ℝ)=1/2^4 by norm_num,
    Real.log_rpow (by norm_num),one_div (2^4:ℝ),Real.log_inv,Real.log_pow,Real.log_div (by norm_num) (by norm_num)]
  push_cast
  linarith only [he]

/-- Exponential decay of the odd-window mean of the largest physical Fourier diagonal through
query density one sixth. The maximizing mask may depend on the order. -/
theorem simultaneous_diagonal_beats_one_sixth :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, 6*k ≤ 2*n →
      (∑ r ∈ oddOrders n, worstPhysicalDiagonal (2*n) k r)/(oddOrders n).card ≤ Real.exp (-c*(2*n)) := by
  obtain ⟨c,hc,N,H⟩ := five_decay (fiveCode false (checked_row false))
    (by norm_num [unitValue,penalty]) (by norm_num [unitValue,penalty])
    (by norm_num [unitValue,rate]) (by norm_num [theta]) (by norm_num [theta]) (by norm_num) diagonal_rate
  refine ⟨c,hc,N,?_⟩
  intro n hn k hk
  have rat : (k:ℝ) ≤ 1/6*(2*n) := by
    have h : (6:ℝ)*k ≤ 2*n := by exact_mod_cast hk
    linarith
  refine (div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) (Nat.cast_nonneg _)).trans (H n hn k rat)
  apply Real.sSup_le _ (worst_moment_nonneg ..)
  rintro _ ⟨F,hF,rfl⟩
  refine le_trans ?_ (diagonal_le hF)
  apply sum_le_sum
  intro d hd
  have e := char_eq (2*n) r (d:ZMod (2^(2*n)))
  rw [ZMod.val_natCast_of_lt (mem_range.mp (mem_erase.mp hd).2)] at e
  simp only [← e,Complex.norm_real,Real.norm_eq_abs,sq_abs,le_refl]

/-- Through density eleven over 125, both per-order maxima have exponentially decaying mean.
The adaptive maximum ranges over distinct-query trees of depth `k`. -/
theorem simultaneous_adaptive_tree_beats_eleven_125ths :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, 125*k ≤ 11*(2*n) →
      (∑ r ∈ oddOrders n, worstMaskChiSq (2*n) k r)/(oddOrders n).card ≤ Real.exp (-c*(2*n)) ∧
      (∑ r ∈ oddOrders n, worstTreeChiSq (2*n) k r)/(oddOrders n).card ≤ Real.exp (-c*(2*n)) := by
  obtain ⟨c,hc,N,H⟩ := five_decay (fiveCode true (checked_row true))
    (by norm_num [unitValue,penalty]) (by norm_num [unitValue,penalty])
    (by norm_num [unitValue,rate]) (by norm_num [theta]) (by norm_num [theta]) (by norm_num) tree_rate
  refine ⟨c,hc,N,?_⟩
  intro n hn k hk
  have rat : (k:ℝ) ≤ 11/125*(2*n) := by
    have h : (125:ℝ)*k ≤ 11*(2*n) := by exact_mod_cast hk
    linarith
  have h := H n hn k rat
  have both (r : ℕ) := worst_mask_and_tree_le_return_moment (2*n) k r
  constructor
  · refine (div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) (Nat.cast_nonneg _)).trans h
    exact Real.sSup_le (by rintro _ ⟨F,hF,rfl⟩; exact (both r).1 F hF) (worst_moment_nonneg ..)
  · refine (div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) (Nat.cast_nonneg _)).trans h
    exact Real.sSup_le (by rintro _ ⟨T,hT,rfl⟩; exact (both r).2 T hT) (worst_moment_nonneg ..)

#print axioms repeated_mask_card
#print axioms mersenne_mem_oddOrders
#print axioms mersenne_zero_shift_chiSq_lower
#print axioms repeated_00101_fourth_moment
#print axioms mersenne_paired_mask_dither_gap
#print axioms mersenne_paired_mask_subgroup_dither_gap
#print axioms dither_variance_exact_formula
#print axioms dither_variance_le_two_mu_sq
#print axioms second_free_branch_sin_sq_avg
#print axioms second_free_branch_entropy_m_over_four
#print axioms mechanical_free_entropy_m_over_four
#print axioms recovery_energy_forces_collision_mass
#print axioms weightedBlockCode_padded_bound
#print axioms weightedBlockCode_simultaneous_bound
#print axioms simultaneous_diagonal_beats_one_sixth
#print axioms simultaneous_adaptive_tree_beats_eleven_125ths

end ShorResearch.BlockCodeSimultaneousAndDitherGap
