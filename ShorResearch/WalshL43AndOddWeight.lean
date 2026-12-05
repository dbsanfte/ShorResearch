import ShorResearch.UniformWalshAndHybridBasis

/-!
# Odd Walsh words and fractional Fourier moments for the finite-grid readout

Reflection cancels the signed contribution of an odd word off a dyadic subgroup.
Fourier interpolation and two applications of Cauchy–Schwarz then control the
order-averaged square for arbitrary words. A 65-knot transfer profile bounds
the cyclic Fourier moment from above for every word and from below for
Thue–Morse. The top-bit example gives a separate obstruction to character Cauchy–Schwarz.
-/

namespace ShorResearch.WalshL43AndOddWeight

open Finset ShorResearch.ScatteredReadout ShorResearch.ReadoutPhaseTransition
  ShorResearch.SingleWalshReadout

open ShorResearch.ReadoutLowerBounds (phase)

open private generator generator_order law_nonneg word_abs window_image window_card window_scale
  coeff inversion grid_sum phase_nat cutCoeff cut_nonneg cut_column fourier_zero bias_fourier
  coeff_nonneg sum_blocks word fourier_nat transform kernel phase_neg_nat from ShorResearch.SingleWalshReadout
open private phase_add phase_int from ShorResearch.ReadoutLowerBounds
open private phase_conj fejer_lower dirichlet_neg lift lift_split signDigit word_digit lift_digit
  transfer_bounds from ShorResearch.UniformWalshAndHybridBasis
open private sum_exp_int_div_eq norm_dirichletNorm_le_right norm_dirichletNorm_le_left
  harmonic_sum_le_one_add_log from ShorResearch.ScatteredReadout

/-- The real Walsh character of the bits of the natural number `y` selected by `S`. -/
def walshChar (S : Finset ℕ) (y : ℕ) : ℝ := walshSign S (readBits S y)

/-- Reflection through zero negates an odd-weight word off the dyadic subgroup
determined by any lower bound on its selected bit positions. -/
theorem oddWeight_walsh_reflection {m b y : ℕ} {S : Finset ℕ} (hS : S ⊆ range m)
    (ho : Odd S.card) (hb : ∀ j ∈ S, b ≤ j) (hy : 0 < y) (hym : y < 2^m)
    (hd : ¬ 2^b ∣ y) : walshChar S (2^m-y) = -walshChar S y := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  have bit (j : ℕ) (hj : j ∈ S) : (2^m-(x+1)).testBit j = !(x+1).testBit j := by
    rw [Nat.testBit_two_pow_sub_succ (by omega : x < 2^m)]
    simp only [mem_range.mp (hS hj), decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq,
      Nat.succ_div_of_not_dvd (fun h => hd ((pow_dvd_pow 2 (hb j hj)).trans h))]
  have factor (j : ℕ) (hj : j ∈ S) :
      (if j ∈ readBits S (2^m-(x+1)) then (-1:ℝ) else 1) =
        -1 * (if j ∈ readBits S (x+1) then -1 else 1) := by
    simp only [readBits, mem_filter, hj, true_and, bit j hj]
    cases (x+1).testBit j <;> norm_num
  unfold walshChar walshSign
  rw [prod_congr rfl factor, prod_mul_distrib, prod_const, ho.neg_one_pow, neg_one_mul]

private theorem law_reflect {m r y : ℕ} (hy : y ≤ 2^m) :
    shorOrderLaw m r (2^m-y) = shorOrderLaw m r y := by
  let Q := 2^m
  have hq : (Q:ℝ) ≠ 0 := by dsimp [Q]; positivity
  have term (x : ℕ) : phase (((Q-y:ℕ):ℝ)*x/Q) = starRingEnd ℂ (phase ((y:ℝ)*x/Q)) := by
    rw [phase_conj, Nat.cast_sub hy, show ((Q:ℝ)-y)*x/Q = -((y:ℝ)*x/Q)+((x:ℤ):ℝ) by
      push_cast; field_simp; ring, phase_add, phase_int, mul_one]
  have cv (z x : ℕ) : Complex.exp (2*Real.pi*Complex.I*((z*x:ℕ):ℂ)/(Q:ℂ)) =
      phase ((z:ℝ)*x/Q) := by
    unfold phase
    push_cast
    congr 1
    ring
  unfold shorOrderLaw
  rw [shorProb_eq_sum_fiber_normSq, shorProb_eq_sum_fiber_normSq]
  congr 1
  apply sum_congr rfl
  intro g _
  change ‖∑ x ∈ _, Complex.exp (2*Real.pi*Complex.I*(((Q-y)*x:ℕ):ℂ)/(Q:ℂ))‖^2 = _
  simp_rw [cv, term, ← map_sum, Complex.norm_conj]
  congr 2
  exact sum_congr rfl fun x _ => (cv y x).symm

/-- The contribution off the multiples of `2^b` vanishes in the signed bias. -/
theorem oddWeight_walsh_bias_le_subgroup_mass {m b r : ℕ} {S : Finset ℕ}
    (hS : S ⊆ range m) (ho : Odd S.card) (hb : ∀ j ∈ S, b ≤ j) (hbm : b ≤ m) :
    |walshBias m (shorOrderLaw m r) S| ≤
      ∑ y ∈ (range (2^m)).filter (fun y => 2^b ∣ y), shorOrderLaw m r y := by
  let f (y : ℕ) := shorOrderLaw m r y * walshChar S y
  let T := (range (2^m)).filter (fun y => ¬ 2^b ∣ y)
  have flip (y : ℕ) (hy : y ∈ T) : 2^m-y ∈ T ∧ f (2^m-y) = -f y := by
    obtain ⟨h, hd⟩ := mem_filter.mp hy
    have hlt := mem_range.mp h
    have hp : 0 < y := Nat.pos_of_ne_zero (fun he => hd (he ▸ dvd_zero _))
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), fun hh => hd ?_⟩, ?_⟩
    · simpa only [Nat.sub_sub_self hlt.le] using Nat.dvd_sub (pow_dvd_pow 2 hbm) hh
    · simp only [f, law_reflect hlt.le, oddWeight_walsh_reflection hS ho hb hp hlt hd, mul_neg]
  have hswap : ∑ y ∈ T, f (2^m-y) = ∑ y ∈ T, f y := by
    apply sum_nbij' (fun y => 2^m-y) (fun y => 2^m-y)
      (fun y hy => (flip y hy).1) (fun y hy => (flip y hy).1)
    all_goals first | exact fun y hy => Nat.sub_sub_self (mem_range.mp (mem_filter.mp hy).1).le
                    | exact fun _ _ => rfl
  rw [sum_congr rfl (fun y hy => (flip y hy).2), sum_neg_distrib] at hswap
  have hz : ∑ y ∈ T, f y = 0 := by linarith
  change |∑ y ∈ range (2^m), f y| ≤ _
  rw [← sum_filter_add_sum_filter_not (range (2^m)) (fun y => 2^b ∣ y), hz, add_zero]
  exact (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun y _ => by
    simp only [f, abs_mul, abs_of_nonneg (law_nonneg ..), show |walshChar S y| = 1 from
      word_abs S y, mul_one])

private theorem subgroup_mass {B H r : ℕ} (hB : 0 < B) (hH : 0 < H) (hr : 0 < r)
    (hc : H.Coprime r) :
    ∑ y ∈ (range (B*H)).filter (fun y => B ∣ y), shorProb (generator r) (B*H) y ≤
      1/(B:ℝ) + 1/(r:ℝ) := by
  let Q := B*H
  let C (i j : ℕ) := i ≡ j [MOD H*r]
  have im : (range Q).filter (fun y => B ∣ y) = (range H).image (B * ·) := by
    ext y
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hlt, k, rfl⟩
      exact ⟨k, (Nat.mul_lt_mul_left hB).mp hlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hk hB, dvd_mul_right ..⟩
  have charSum (i j : ℕ) :
      (∑ k ∈ range H, if (generator r)^i = (generator r)^j then
        Complex.exp (2*Real.pi*Complex.I*((((B*k:ℕ):ℤ)*(i-j:ℤ):ℤ):ℂ)/(Q:ℂ)) else 0) =
        if C i j then (H:ℂ) else 0 := by
    have hBc : (B:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    have arg (k : ℕ) : 2*(Real.pi:ℂ)*Complex.I*((((B*k:ℕ):ℤ)*(i-j:ℤ):ℤ):ℂ)/(Q:ℂ) =
        2*Real.pi*Complex.I*(((i-j:ℤ)*(k:ℤ):ℤ):ℂ)/(H:ℂ) := by
      dsimp [Q]
      push_cast
      field_simp [hBc]
    simp_rw [arg]
    rw [sum_ite_irrel, sum_const_zero, sum_exp_int_div_eq hH]
    simp only [C, pow_eq_pow_iff_modEq, generator_order, ← Nat.modEq_and_modEq_iff_modEq_mul hc,
      Nat.modEq_iff_dvd, show ((H:ℤ) ∣ (i:ℤ)-j) ↔ (H:ℤ) ∣ (j:ℤ)-i by rw [← neg_sub (j:ℤ) i, dvd_neg]]
    split_ifs <;> tauto
  have count (i : ℕ) : ((range Q).filter (C i)).card ≤ Q/(H*r)+1 := by
    apply le_trans (card_le_card_of_injOn (fun j => j/(H*r)) (t := range (Q/(H*r)+1)) ?_ ?_)
      (card_range _).le
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hj).1).le))
    · intro a ha b hb he
      have hm : a % (H*r) = b % (H*r) :=
        ((mem_filter.mp ha).2 : i ≡ a [MOD H*r]).symm.trans (mem_filter.mp hb).2
      dsimp at he
      exact (Nat.mod_add_div a (H*r)).symm.trans (by rw [hm, he, Nat.mod_add_div])
  have hsum : ∑ k ∈ range H, shorProb (generator r) Q (B*k) =
      (∑ i ∈ range Q, (((range Q).filter (C i)).card:ℝ)*H)/(Q:ℝ)^2 := by
    unfold shorProb
    rw [← sum_div, ← Complex.re_sum, sum_comm]
    congr 1
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp_rw [charSum]
    rw [← sum_filter]
    simp
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hrr : (0:ℝ) < r := by exact_mod_cast hr
  change ∑ y ∈ (range Q).filter _, shorProb _ Q y ≤ _
  rw [im, sum_image (fun a _ b _ => Nat.eq_of_mul_eq_mul_left hB), hsum]
  have bound (i : ℕ) : (((range Q).filter (C i)).card:ℝ) ≤ (Q:ℝ)/(H*r:ℕ)+1 := by
    exact (Nat.cast_le.mpr (count i)).trans (by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left Nat.cast_div_le 1)
  calc
    _ ≤ (∑ _i ∈ range Q, ((Q:ℝ)/(H*r:ℕ)+1)*H)/(Q:ℝ)^2 := by
      gcongr with i
      exact bound i
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_range, Q, Nat.cast_mul]
      field_simp
      ring

/-- For an order in the odd window the dyadic subgroup has mass at most
the reciprocal of its index plus the reciprocal of the order. -/
theorem oddWeight_walsh_bias_le_two_pow_neg_b_add_inv_r {n b r : ℕ} {S : Finset ℕ}
    (hS : S ⊆ range (2*n)) (ho : Odd S.card) (hb : ∀ j ∈ S, b ≤ j)
    (hbm : b ≤ 2*n) (hr : r ∈ oddOrders n) :
    |walshBias (2*n) (shorOrderLaw (2*n) r) S| ≤ (2:ℝ)^(-(b:ℤ)) + 1/(r:ℝ) := by
  obtain ⟨hw, hodd⟩ := mem_filter.mp hr
  have hrp : 0 < r := (Nat.two_pow_pos _).trans (mem_Ioc.mp hw).1
  have h := subgroup_mass (B := 2^b) (H := 2^(2*n-b)) (by positivity) (by positivity) hrp
    ((Nat.coprime_two_left.mpr hodd).pow_left _)
  rw [← pow_add, Nat.add_sub_of_le hbm] at h
  refine (oddWeight_walsh_bias_le_subgroup_mass hS ho hb hbm).trans ?_
  simpa only [shorOrderLaw, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, one_div] using h

/-- An odd word supported above the quarter-depth cutoff has pointwise
squared bias at most nine times the inverse square root of the grid size. -/
theorem oddWeight_walsh_quarter_msb_pointwise_half {n b r : ℕ} {S : Finset ℕ}
    (hn : 2 ≤ n) (hS : S ⊆ range (2*n)) (ho : Odd S.card)
    (hb : ∀ j ∈ S, b ≤ j) (hq : n ≤ 2*b) (hr : r ∈ oddOrders n) :
    (walshBias (2*n) (shorOrderLaw (2*n) r) S)^2 ≤ 9*(2:ℝ)^(-(2*(n:ℝ))/2) := by
  have hnS : S.Nonempty := card_pos.mp (by obtain ⟨k,hk⟩ := ho; omega)
  obtain ⟨j,hj⟩ := hnS
  have hh := oddWeight_walsh_bias_le_two_pow_neg_b_add_inv_r hS ho hb
    ((hb j hj).trans (mem_range.mp (hS hj)).le) hr
  let t := (2:ℝ)^(-(n:ℝ)/2)
  have hb' : (2:ℝ)^(-(b:ℤ)) ≤ t := by
    rw [← Real.rpow_intCast]
    push_cast
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (n:ℝ) ≤ 2*b := by exact_mod_cast hq
    linarith
  have hr' : 1/(r:ℝ) ≤ t := by
    have hl := (mem_Ioc.mp (mem_filter.mp hr).1).1
    have h : (2:ℝ)^(n-1) ≤ r := by exact_mod_cast hl.le
    refine (one_div_le_one_div_of_le (by positivity) h).trans ?_
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hh.trans (add_le_add hb' hr')) 2
  rw [sq_abs] at hsq
  have ht : t^2 = (2:ℝ)^(-(2*(n:ℝ))/2) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [← ht]
  nlinarith [sq_nonneg t]

private noncomputable def characterWeight (M r j : ℕ) : ℂ :=
  let z := (r:ℝ)*j/(M:ℝ)^2
  (2*max (1-z) 0 : ℝ) * dirichletNorm M (-z)

/-- Character-Parseval Cauchy majorant for the top high bit and constant low
word. The units modulo the dyadic modulus are precisely the odd residues.
In the upper-half order window every positive lift with nonzero weight is below `2*M`. -/
noncomputable def characterCauchyMajorant (M r : ℕ) : ℝ :=
  ∑ x ∈ (range M).filter Odd,
    ‖∑ j ∈ (Ico 1 (2*M)).filter (fun j => j % M = x), characterWeight M r j‖^2

private theorem character_row {M r : ℕ} (hm : 32 ≤ M)
    (hl : M < 2*r) (hu : 8*r < 5*M) : 1/36 ≤ characterCauchyMajorant M r := by
  let t := (r:ℝ)/M
  have hM : (32:ℝ) ≤ M := by exact_mod_cast hm
  have hp : 0 < (M:ℝ) := by linarith
  have ht : 1/2 < t ∧ t < 5/8 := by
    dsimp [t]
    rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor
    · have : (M:ℝ) < 2*r := by exact_mod_cast hl
      linarith
    · have : 8*(r:ℝ) < 5*M := by exact_mod_cast hu
      linarith
  have normW (j : ℕ) : ‖characterWeight M r j‖ =
      2*max (1-t*j/M) 0 * (‖dirichletSum M (t*j/M)‖/M) := by
    rw [characterWeight, show (r:ℝ)*j/(M:ℝ)^2 = t*j/M by dsimp [t]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2*max (1-t*j/M) 0),
      show dirichletNorm M (-(t*j/M)) = dirichletSum M (-(t*j/M))/(M:ℂ) from rfl,
      norm_div, Complex.norm_natCast, dirichlet_neg]
  have first : 1/3 ≤ ‖characterWeight M r 1‖ := by
    have hf := fejer_lower (Q := M) (t := 5/8) (x := t) (by omega)
      (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.2.le) (by norm_num)
    have hd : (1/3:ℝ) ≤ ‖dirichletSum M (t/M)‖/M := by
      nlinarith [div_nonneg (norm_nonneg (dirichletSum M (t/M))) hp.le]
    rw [normW, Nat.cast_one, mul_one]
    have hz : t/M ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith [ht.2])
    exact hd.trans (le_mul_of_one_le_left (by positivity) (by linarith [le_max_left (1-t/M) 0]))
  let z := t*(M+1)/M
  have hz : 1/2 ≤ z ∧ z ≤ 3/4 := by
    dsimp [z]
    rw [le_div_iff₀ hp, div_le_iff₀ hp]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ht.1.le hp.le, ht.1]
    · nlinarith [mul_le_mul_of_nonneg_right ht.2.le hp.le, ht.2]
  have tail : ‖characterWeight M r (1+M)‖ ≤ 4/(M:ℝ) := by
    rw [normW]
    simp only [Nat.cast_add, Nat.cast_one, add_comm (1:ℝ) (M:ℝ)]
    change 2*max (1-z) 0 * (‖dirichletSum M z‖/M) ≤ _
    have h := norm_dirichletNorm_le_right (H := M) (by omega) hz.1 (by linarith [hz.2])
    rw [dirichletNorm, norm_div, Complex.norm_natCast] at h
    have hd : 1/(2*(M:ℝ)*(1-z)) ≤ 2/M := by
      rw [div_le_div_iff₀ (by positivity [show 0 < 1-z by linarith [hz.2]]) hp]
      nlinarith [mul_le_mul_of_nonneg_left hz.2 hp.le]
    exact (mul_le_mul (show 2*max (1-z) 0 ≤ 2 by rw [max_eq_left (by linarith [hz.2])]; linarith [hz.1])
      (h.trans hd) (by positivity) (by norm_num)).trans_eq (by ring)
  have indices : (Ico 1 (2*M)).filter (fun j => j % M = 1) = {1,1+M} := by
    ext j
    simp only [mem_filter, mem_Ico, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨_,hj⟩, he⟩
      have hk : j/M < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hj
      have heq := Nat.mod_add_div j M
      rw [he] at heq
      interval_cases k : j/M <;> simp_all
    · rintro (rfl | rfl) <;> simp [Nat.mod_eq_of_lt (by omega : 1 < M)] <;> omega
  have hx := single_le_sum (s := (range M).filter Odd)
    (f := fun x => ‖∑ j ∈ (Ico 1 (2*M)).filter (fun j => j % M = x), characterWeight M r j‖^2)
    (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨mem_range.mpr (by omega : 1 < M), odd_one⟩)
  rw [indices, sum_pair (by omega : 1 ≠ 1+M)] at hx
  have small : 4/(M:ℝ) ≤ 1/8 := (div_le_iff₀ hp).mpr (by linarith)
  have a := norm_sub_le (characterWeight M r 1 + characterWeight M r (1+M))
    (characterWeight M r (1+M))
  rw [add_sub_cancel_right] at a
  have lower : 1/6 ≤ ‖characterWeight M r 1 + characterWeight M r (1+M)‖ := by
    linarith [tail.trans small]
  exact (show (1/36:ℝ) = (1/6:ℝ)^2 by norm_num).le.trans
    ((pow_le_pow_left₀ (by norm_num) lower 2).trans hx)

/-- For the top-bit word the mean character-Cauchy majorant on the odd
order window is bounded below by an absolute constant. -/
theorem character_cauchy_majorant_lower_1_over_144 {n : ℕ} (hn : 5 ≤ n) :
    1/144 ≤ (1/((oddOrders n).card:ℝ)) *
      ∑ r ∈ oddOrders n, characterCauchyMajorant (2^n) r := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let L := 2^s
  have hL : 0 < L := Nat.two_pow_pos _
  have hM : 2^(s+5) = 32*L := by simp [L, pow_add, mul_comm]
  have hW : oddOrders (s+5) = (range (8*L)).image (fun i => 16*L+2*i+1) := by
    rw [show s+5 = s+3+2 by omega, window_image, show 2^(s+3) = 8*L by simp [L,pow_add,mul_comm]]
    congr 2
    funext i
    ring
  have hinj : Function.Injective (fun i : ℕ => 16*L+2*i+1) := by intro i j h; dsimp at h; omega
  rw [hW, card_image_of_injective _ hinj, card_range, sum_image hinj.injOn, hM]
  have hpartial := sum_le_sum_of_subset_of_nonneg
    (s := range (2*L)) (t := range (8*L)) (f := fun i => characterCauchyMajorant (32*L) (16*L+2*i+1))
    (range_mono (by omega)) (fun i _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have hsum := (sum_le_sum (s := range (2*L)) (fun i hi =>
    character_row (M := 32*L) (r := 16*L+2*i+1) (by omega) (by omega)
      (by have := mem_range.mp hi; omega))).trans hpartial
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hsum ⊢
  rw [one_div (8*(L:ℝ)), inv_mul_eq_div, le_div_iff₀ (by positivity : (0:ℝ) < 8*L)]
  linarith

/-- Cyclic Fourier coefficients with the forward transform divided by the grid size. -/
noncomputable def fourierCoeff (n : ℕ) (g : ZMod (2^n) → ℂ) : ZMod (2^n) → ℂ := coeff g

/-- The normalized Fourier polynomial evaluated at the real frequency `j+x`. -/
noncomputable def shiftedFourierCoeff (n : ℕ) (g : ZMod (2^n) → ℂ) (j : ZMod (2^n))
    (x : ℝ) : ℂ := lift (2^n) (fun y => g y) (j.val+x)

/-- Maximum modulus of the Fourier polynomial on a closed unit frequency cell. -/
noncomputable def fourierCellSup (n : ℕ) (g : ZMod (2^n) → ℂ) (j : ZMod (2^n)) : ℝ :=
  sSup ((fun x => ‖shiftedFourierCoeff n g j x‖) '' Set.Icc 0 1)

private noncomputable def halfTail (i : ℕ) : ℝ := if i = 0 then 1 else 1/(2*i)

private noncomputable def cellEnvelope (M i : ℕ) : ℝ := halfTail i + halfTail (M-1-i)

private theorem tail_pos (i : ℕ) : 0 ≤ halfTail i := by unfold halfTail; split <;> positivity

private theorem cell_envelope_sum (n : ℕ) :
    ∑ i : ZMod (2^n), cellEnvelope (2^n) i.val ≤ n+3 := by
  let M := 2^n
  have hm : 1 ≤ M := Nat.one_le_two_pow
  have harm := harmonic_sum_le_one_add_log M hm
  have hlog : Real.log (M:ℝ) ≤ n := by
    simp only [M, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))])
  have htail : ∑ i ∈ range M, halfTail i ≤ 1+(1+n)/2 := by
    rw [← sum_range_add_sum_Ico halfTail hm]
    have he : ∑ i ∈ Ico 1 M, halfTail i = (∑ i ∈ Ico 1 M, 1/(i:ℝ))/2 := by
      rw [sum_div]
      exact sum_congr rfl fun i hi => by
        rw [halfTail, ite_eq_right (by have := (mem_Ico.mp hi).1; omega)]
        ring
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => 1/(i:ℝ))
      (Ico_subset_Ico_right (by omega : M ≤ M+1) : Ico 1 M ⊆ _) (fun _ _ _ => by positivity)
    simp only [sum_range_one, halfTail, ite_true] at *
    rw [he]
    linarith
  rw [grid_sum]
  change (∑ i ∈ range M, cellEnvelope M (i:ZMod M).val) ≤ _
  rw [sum_congr rfl (fun i hi => congrArg (cellEnvelope M) (ZMod.val_natCast_of_lt (mem_range.mp hi)))]
  simp only [cellEnvelope, sum_add_distrib, sum_range_reflect]
  linarith

private theorem cell_envelope_point {M j : ℕ} (hj : j < M) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ‖dirichletNorm M ((j+x)/M)‖ ≤ cellEnvelope M j := by
  let z := ((j:ℝ)+x)/M
  have hp : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have he : z*M = j+x := div_mul_cancel₀ _ hp.ne'
  change ‖dirichletNorm M z‖ ≤ _
  unfold cellEnvelope
  by_cases hh : z ≤ 1/2
  · refine le_add_of_le_of_nonneg ?_ (tail_pos _)
    by_cases h : j = 0
    · simpa [halfTail,h] using norm_dirichletNorm_le_one (H := M) (by omega) z
    · rw [halfTail, ite_eq_right h]
      have hjp : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero h
      have hz : 0 < z := div_pos (by linarith [hx.1]) hp
      exact (norm_dirichletNorm_le_left (by omega) hz hh).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith [hx.1]))
  · refine le_add_of_nonneg_of_le (tail_pos _) ?_
    by_cases h : M-1-j = 0
    · simpa [halfTail,h] using norm_dirichletNorm_le_one (H := M) (by omega) z
    · have hjm : j+1 ≤ M := by omega
      have hd : ((M-1-j:ℕ):ℝ) = M-1-j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have hjp : 0 < (M:ℝ)-1-j := hd ▸ (by exact_mod_cast Nat.pos_of_ne_zero h)
      have hz : z < 1 := (div_lt_one hp).mpr (by linarith [hx.2])
      rw [halfTail, ite_eq_right h, hd]
      exact (norm_dirichletNorm_le_right (by omega) (le_of_not_ge hh) hz).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith [hx.2]))

open private phase from ShorResearch.SingleWalshReadout in
private theorem cyclic_tone {M : ℕ} [NeZero M] (j : ZMod M) (y : ℕ) :
    phase M (j*y) = ReadoutLowerBounds.phase ((j.val:ℝ)*y/M) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val j, ← Nat.cast_mul, phase_nat]
  unfold ReadoutLowerBounds.phase
  push_cast
  congr 1
  ring

private theorem interpolate {n : ℕ} (g : ZMod (2^n) → ℂ) (j : ZMod (2^n)) (x : ℝ) :
    shiftedFourierCoeff n g j x = ∑ k, fourierCoeff n g k *
      dirichletNorm (2^n) (-(((j-k).val:ℝ)+x)/(2^n:ℕ)) := by
  let M := 2^n
  have ph (d : ZMod M) (y : ℕ) :
      ReadoutLowerBounds.phase (-((d.val:ℝ)+x)*y/M) =
      ReadoutLowerBounds.phase (-((d.val:ℝ)*y/M)) * ReadoutLowerBounds.phase (-x*y/M) := by
    rw [← phase_add]
    congr 1
    ring
  have ks (k : ZMod M) (y : ℕ) :
      ReadoutLowerBounds.phase ((k.val:ℝ)*y/M) * ReadoutLowerBounds.phase (-((j.val:ℝ)+x)*y/M) =
        ReadoutLowerBounds.phase (-(((j-k).val:ℝ)+x)*y/M) := by
    rw [ph, ph, ← mul_assoc]
    congr 1
    have inv (z : ℝ) : ReadoutLowerBounds.phase (-z) = (ReadoutLowerBounds.phase z)⁻¹ := by
      unfold ReadoutLowerBounds.phase
      rw [← Complex.exp_neg]
      congr 1
      push_cast
      ring
    rw [inv, inv, ← cyclic_tone, ← cyclic_tone, ← cyclic_tone,
      ← AddChar.map_neg_eq_inv, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have dk (k : ZMod M) : dirichletNorm M (-(((j-k).val:ℝ)+x)/M) =
      (∑ y ∈ range M, ReadoutLowerBounds.phase (-(((j-k).val:ℝ)+x)*y/M))/(M:ℂ) := by
    unfold dirichletNorm
    congr 1
    apply sum_congr rfl
    intro y _
    unfold ReadoutLowerBounds.phase
    push_cast
    congr 1
    ring
  change (∑ y ∈ range M, g y * ReadoutLowerBounds.phase (-((j.val:ℝ)+x)*y/M))/(M:ℂ) =
    ∑ k, coeff g k * dirichletNorm M (-(((j-k).val:ℝ)+x)/M)
  simp_rw [dk]
  simp_rw [← mul_div_assoc, mul_sum, ← ks, ← mul_assoc]
  rw [← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [← sum_mul]
  congr 1
  simpa only [cyclic_tone] using (inversion g (y:ZMod M)).symm

private theorem interp_bound {n : ℕ} (g : ZMod (2^n) → ℂ) (j : ZMod (2^n)) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    ‖shiftedFourierCoeff n g j x‖ ≤ ∑ i : ZMod (2^n), cellEnvelope (2^n) i.val * ‖fourierCoeff n g (j-i)‖ := by
  rw [interpolate]
  refine (norm_sum_le ..).trans ?_
  rw [← (Equiv.subLeft j).sum_comp (fun i => cellEnvelope (2^n) i.val * ‖fourierCoeff n g (j-i)‖)]
  apply sum_le_sum
  intro k _
  simp only [Equiv.subLeft_apply, sub_sub_cancel, norm_mul]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have neg (M : ℕ) (z : ℝ) : ‖dirichletNorm M (-z)‖ = ‖dirichletNorm M z‖ := by
    change ‖dirichletSum M (-z)/(M:ℂ)‖ = ‖dirichletSum M z/(M:ℂ)‖
    rw [norm_div,norm_div,dirichlet_neg]
  rw [neg_div, neg]
  exact cell_envelope_point (ZMod.val_lt _) hx

private theorem cell_nonneg {n : ℕ} (g : ZMod (2^n) → ℂ) (j : ZMod (2^n)) :
    0 ≤ fourierCellSup n g j := Real.sSup_nonneg (by rintro _ ⟨x,_,rfl⟩; exact norm_nonneg _)

private theorem finite_minkowski {ι κ : Type*} [Fintype κ] (s : Finset ι)
    (f : ι → κ → ℝ) (hf : ∀ i j, 0 ≤ f i j) {p : ℝ} (hp : 1 ≤ p) :
    (∑ j, (∑ i ∈ s, f i j)^p)^(1/p) ≤ ∑ i ∈ s, (∑ j, (f i j)^p)^(1/p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (inv_ne_zero (by linarith : p ≠ 0))]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (Real.Lp_add_le_of_nonneg univ hp (fun j _ => hf i j)
      (fun j _ => sum_nonneg fun k _ => hf k j)).trans (add_le_add_right ih _)

/-- Dirichlet interpolation bounds the ℓᵖ norm of the cellwise suprema, including
independent shifts in each cell, for every real exponent at least one. -/
theorem walsh_dirichlet_shift_lp_bound (n : ℕ) (g : ZMod (2^n) → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    (∑ j, (fourierCellSup n g j)^p)^(1/p) ≤
      ((n:ℝ)+3) * (∑ k, ‖fourierCoeff n g k‖^p)^(1/p) := by
  let E (i : ZMod (2^n)) := cellEnvelope (2^n) i.val
  let A (k : ZMod (2^n)) := ‖fourierCoeff n g k‖
  have he (i) : 0 ≤ E i := add_nonneg (tail_pos _) (tail_pos _)
  have pp : 0 < p := by linarith
  have row (j) : fourierCellSup n g j ≤ ∑ i, E i*A (j-i) := by
    apply csSup_le
    · exact (Set.nonempty_Icc.mpr (by norm_num)).image _
    · rintro _ ⟨x,hx,rfl⟩
      exact interp_bound g j hx
  have scale (i) : (∑ j, (E i*A (j-i))^p)^(1/p) = E i*(∑ j, (A j)^p)^(1/p) := by
    have ha (j) : 0 ≤ A j := norm_nonneg _
    simp_rw [Real.mul_rpow (he i) (ha _)]
    have shift : (∑ j, (A (j-i))^p) = ∑ j, (A j)^p := (Equiv.subRight i).sum_comp (fun j => (A j)^p)
    rw [← mul_sum, shift,
      Real.mul_rpow (Real.rpow_nonneg (he i) _) (sum_nonneg fun _ _ => Real.rpow_nonneg (ha _) _),
      ← Real.rpow_mul (he i), mul_one_div_cancel pp.ne', Real.rpow_one]
  calc
    _ ≤ (∑ j, (∑ i, E i*A (j-i))^p)^(1/p) := Real.rpow_le_rpow
      (sum_nonneg fun j _ => Real.rpow_nonneg (cell_nonneg g j) _) (sum_le_sum fun j _ =>
        Real.rpow_le_rpow (cell_nonneg g j) (row j) pp.le) (by positivity)
    _ ≤ _ := (finite_minkowski univ (fun i j => E i*A (j-i))
      (fun i j => mul_nonneg (he i) (norm_nonneg _)) hp).trans (by
        simp_rw [scale]
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (cell_envelope_sum n) (by dsimp [A]; positivity))

-- Folded Fourier coefficients can meet each coordinate in at most four lifts.
-- The divisor estimate is applied only after squaring the row.
private theorem two_coord_moment {M : ℕ} (R : Finset ℕ) (w : ℕ → ℕ × ℕ → ℝ)
    (a b : ℕ → ℝ) (D : ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hw : ∀ r q, 0 ≤ w r q)
    (h₁ : ∀ r ∈ R, ∀ i < M, ∑ j ∈ range M, w r (i,j) ≤ 4)
    (h₂ : ∀ r ∈ R, ∀ j < M, ∑ i ∈ range M, w r (i,j) ≤ 4)
    (hc : ∀ q ∈ range M ×ˢ range M, ∑ r ∈ R, w r q ≤ 2*D) :
    ∑ r ∈ R, (∑ q ∈ range M ×ˢ range M, w r q * (a q.1*b q.2))^2 ≤
      8*D*(∑ i ∈ range M, (a i)^(4/3:ℝ))^(3/2:ℝ)*
        (∑ j ∈ range M, (b j)^(4/3:ℝ))^(3/2:ℝ) := by
  let T := range M ×ˢ range M
  let A i := (a i)^(4/3:ℝ)
  let B j := (b j)^(4/3:ℝ)
  let U := ∑ i ∈ range M, A i
  let V := ∑ j ∈ range M, B j
  have hA i : 0 ≤ A i := Real.rpow_nonneg (ha i) _
  have hB j : 0 ≤ B j := Real.rpow_nonneg (hb j) _
  have hU : 0 ≤ U := sum_nonneg fun i _ => hA i
  have hV : 0 ≤ V := sum_nonneg fun j _ => hB j
  let small (q : ℕ × ℕ) := (a q.1)^(2/3:ℝ)*(b q.2)^(2/3:ℝ)
  let large (q : ℕ × ℕ) := A q.1 * B q.2
  have hs q : 0 ≤ small q := mul_nonneg (Real.rpow_nonneg (ha _) _) (Real.rpow_nonneg (hb _) _)
  have hl q : 0 ≤ large q := mul_nonneg (hA _) (hB _)
  have sqs (x : ℝ) (hx : 0 ≤ x) : (x^(2/3:ℝ))^2 = x^(4/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hx]; norm_num
  have recon (x : ℝ) (hx : 0 ≤ x) : x^2 = x^(4/3:ℝ)*x^(2/3:ℝ) := by
    rw [← Real.rpow_add' hx (by norm_num : (4/3:ℝ)+2/3 ≠ 0)]
    norm_num
  have row (r : ℕ) (hr : r ∈ R) :
      (∑ q ∈ T, w r q * (a q.1*b q.2))^2 ≤
        (∑ q ∈ T, w r q * large q)*(4*(Real.sqrt U*Real.sqrt V)) := by
    have cu : ∑ q ∈ T, w r q * A q.1 ≤ 4*U := by
      rw [sum_product, mul_sum]
      exact sum_le_sum fun i hi => by
        simp only [← sum_mul]
        exact mul_le_mul_of_nonneg_right (h₁ r hr i (mem_range.mp hi)) (hA i)
    have cv : ∑ q ∈ T, w r q * B q.2 ≤ 4*V := by
      rw [sum_product, sum_comm, mul_sum]
      exact sum_le_sum fun j hj => by
        simp only [← sum_mul]
        exact mul_le_mul_of_nonneg_right (h₂ r hr j (mem_range.mp hj)) (hB j)
    have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul T
      (fun q _ => mul_nonneg (hw r q) (hA q.1)) (fun q _ => mul_nonneg (hw r q) (hB q.2))
      (r := fun q => w r q * small q) (fun q _ => by
        simp only [small, mul_pow, sqs _ (ha _), sqs _ (hb _), A, B]; ring_nf; exact le_rfl)
    have hcs' := hcs.trans (mul_le_mul cu cv (sum_nonneg fun q _ => mul_nonneg (hw r q) (hB _))
      (mul_nonneg (by norm_num) hU))
    have hsmall : ∑ q ∈ T, w r q*small q ≤ 4*(Real.sqrt U*Real.sqrt V) := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hV]
      exact hcs'.trans_eq (by ring)
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul T
      (fun q _ => mul_nonneg (hw r q) (hl q)) (fun q _ => mul_nonneg (hw r q) (hs q))
      (fun q _ => ?_)).trans (mul_le_mul_of_nonneg_left hsmall (sum_nonneg fun q _ => mul_nonneg (hw r q) (hl q)))
    rw [mul_pow, mul_pow, recon _ (ha _), recon _ (hb _)]
    dsimp only [large, small, A, B]
    exact le_of_eq (by ring)
  have col : ∑ r ∈ R, ∑ q ∈ T, w r q*large q ≤ 2*D*(U*V) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ q ∈ T, 2*D*large q := sum_le_sum fun q hq => by
        rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hc q hq) (hl q)
      _ = _ := by simp only [T, large, U, V, ← mul_sum, sum_product, sum_mul]
  have powform (x : ℝ) (hx : 0 ≤ x) : x^(3/2:ℝ) = x*Real.sqrt x := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add_one' hx (by norm_num), ← Real.sqrt_eq_rpow, mul_comm]
  refine (sum_le_sum row).trans ?_
  rw [← sum_mul, powform _ hU, powform _ hV]
  exact (mul_le_mul_of_nonneg_right col (by positivity)).trans_eq (by dsimp [U,V,A,B]; ring)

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

private theorem walsh_lift (m : ℕ) (S : Finset ℕ) (d : ℕ) :
    walshFourier m S (d:ℕ) = lift (2^m) (fun y => (word S y:ℂ)) d := by
  rw [fourier_nat, transform, lift]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [kernel, phase_neg_nat, phase]
  congr 2
  push_cast
  ring

private theorem character_bits (S : Finset ℕ) (y : ℕ) :
    word S y = ∏ j ∈ S, if y.testBit j then (-1:ℝ) else 1 := by
  unfold word walshSign
  exact prod_congr rfl fun j hj => by simp [readBits,hj]

private theorem split_word (n : ℕ) (S : Finset ℕ) {a : ℕ} (ha : a < 2^n) (h : ℕ) :
    let g := S.filter (· < n)
    let f := (S.filter (n ≤ ·)).image (· - n)
    word S (a+h*2^n) = word g a * word f h := by
  dsimp only
  simp_rw [character_bits]
  have inj : Set.InjOn (· - n) (↑(S.filter (n ≤ ·)) : Set ℕ) := by
    intro i hi j hj he
    dsimp at he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    omega
  rw [prod_image inj, ← prod_filter_mul_prod_filter_not S (· < n)]
  simp only [Nat.not_lt, show a+h*2^n = 2^n*h+a by ring, Nat.testBit_two_pow_mul_add h ha]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
  · exact prod_congr rfl fun i hi => by simp [Nat.not_lt.mpr (mem_filter.mp hi).2]

private theorem cell_mem_bound {n : ℕ} (g : ZMod (2^n) → ℂ) (j : ZMod (2^n)) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) : ‖shiftedFourierCoeff n g j x‖ ≤ fourierCellSup n g j := by
  unfold fourierCellSup
  apply le_csSup _ (Set.mem_image_of_mem _ hx)
  exact ⟨_, by rintro _ ⟨t,ht,rfl⟩; exact interp_bound g j ht⟩

private theorem walsh_factor_bound {n : ℕ} (S : Finset ℕ) {u j : ℕ} (hu : u < 2^n) (hj : j < 2^n) :
    let f := (S.filter (n ≤ ·)).image (· - n)
    let g := S.filter (· < n)
    ‖walshFourier (2*n) S (u+j*2^n:ℕ)‖ ≤
      ‖walshFourier n f (u:ℕ)‖ * fourierCellSup n (fun y => (word g y.val:ℂ)) (j:ℕ) := by
  dsimp only
  let M := 2^n
  let G (y : ZMod M) : ℂ := word (S.filter (· < n)) y.val
  have spl := lift_split (K := M) (N := M) (Nat.two_pow_pos n) (Nat.two_pow_pos n)
    (f := fun y => (word S y:ℂ)) (u := fun a => G a)
    (v := fun h => (word ((S.filter (n ≤ ·)).image (· - n)) h:ℂ)) (by
      intro a ha h _
      simpa only [G, ZMod.val_natCast_of_lt ha, ← Complex.ofReal_mul] using
        congrArg Complex.ofReal (split_word n S ha h)) j u 0
  simp only [add_zero] at spl
  rw [walsh_lift, show 2^(2*n) = M*M by simp [M,two_mul,pow_add], spl, norm_mul, mul_comm]
  rw [walsh_lift]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hx : (u:ℝ)/M ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one (by dsimp [M]; positivity)).mpr (by exact_mod_cast hu.le)⟩
  simpa only [shiftedFourierCoeff, ZMod.val_natCast_of_lt hj] using cell_mem_bound G (j:ℕ) hx

/-- The high and low Fourier ℓ⁴ᐟ³ norms control the unnormalized sum of squared
biases over all odd orders in the dyadic window. -/
theorem walsh_l43_two_coord_sum_sq_le {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ range (2*n)) (hne : S.Nonempty) :
    let f := (S.filter (n ≤ ·)).image (· - n)
    let g := S.filter (· < n)
    ∑ r ∈ oddOrders n, (walshBias (2*n) (shorOrderLaw (2*n) r) S)^2 ≤
      8*(maxDivisorCount (2^(2*n)):ℝ)*((n:ℝ)+3)^2*
        (∑ u, ‖walshFourier n f u‖^(4/3:ℝ))^(3/2:ℝ)*
        (∑ j, ‖walshFourier n g j‖^(4/3:ℝ))^(3/2:ℝ) := by
  intro f g
  let M := 2^n
  let T := range M ×ˢ range M
  let G (y : ZMod M) : ℂ := word g y.val
  let a (u : ℕ) := ‖walshFourier n f (u:ℕ)‖
  let b (j : ℕ) := fourierCellSup n G (j:ℕ)
  let w (r : ℕ) (q : ℕ × ℕ) := cutCoeff (2*n) r (q.1+q.2*M:ℕ)
  have hw r q : 0 ≤ w r q := cut_nonneg ..
  have hM : 2^(2*n) = M*M := by simp [M,two_mul,pow_add]
  have ind {u j : ℕ} (hu : u < M) (hj : j < M) : u+j*M < 2^(2*n) := by
    rw [hM]
    have h := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at h
    omega
  have row (r : ℕ) : (walshBias (2*n) (shorOrderLaw (2*n) r) S)^2 ≤
      (∑ q ∈ T, w r q*(a q.1*b q.2))^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, bias_fourier]
    refine (norm_sum_le ..).trans ?_
    have hc (d : ZMod (2^(2*n))) :
        ‖walshFourier (2*n) S d * (shorFourierCoeff (2*n) r d:ℂ)‖ =
          cutCoeff (2*n) r d * ‖walshFourier (2*n) S d‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coeff_nonneg ..), cutCoeff]
      split_ifs with hd
      · simp [hd, fourier_zero hS hne]
      · ring
    simp_rw [hc]
    rw [grid_sum, sum_product]
    conv_lhs => arg 1; rw [hM]
    rw [sum_blocks]
    exact sum_le_sum fun u hu => sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (walsh_factor_bound S (mem_range.mp hu) (mem_range.mp hj)) (hw r (u,j))
  have win (r : ℕ) (hr : r ∈ oddOrders n) : 0 < r ∧ M ≤ 2*r ∧ M.Coprime r := by
    obtain ⟨hh,ho⟩ := mem_filter.mp hr
    have hl := (mem_Ioc.mp hh).1
    have he : M = 2^(n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact ⟨(Nat.two_pow_pos _).trans hl, by omega, (Nat.coprime_two_left.mpr ho).pow_left _⟩
  have coord := two_coord_moment (M := M) (oddOrders n) w a b (maxDivisorCount (2^(2*n)))
    (fun _ => norm_nonneg _) (fun _ => cell_nonneg ..) hw (by
      intro r hr u hu
      obtain ⟨hp,hl,hc⟩ := win r hr
      simpa only [w, mul_comm M] using cut_line (m := 2*n) (D := M) (v := u) hp hl hc
        (fun k hk => by rw [mul_comm]; exact ind hu hk)) (by
      intro r hr j hj
      obtain ⟨hp,hl,_⟩ := win r hr
      simpa only [w, one_mul, add_comm (j*M)] using cut_line (m := 2*n) (D := 1) (v := j*M)
        hp hl (Nat.coprime_one_left _) (fun k hk => by rw [one_mul,add_comm]; exact ind hk hj))
    (fun _ _ => cut_column ..)
  have hi := walsh_dirichlet_shift_lp_bound n G (p := 4/3) (by norm_num)
  norm_num only [show (1/(4/3):ℝ) = 3/4 by norm_num] at hi
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (sum_nonneg fun j _ =>
    Real.rpow_nonneg (cell_nonneg G j) _) _) hi 2
  rw [mul_pow, ← Real.rpow_mul_natCast (sum_nonneg fun j _ => Real.rpow_nonneg (cell_nonneg G j) _),
    ← Real.rpow_mul_natCast (sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _)] at hsq
  norm_num only [Nat.cast_ofNat, show (3/4:ℝ)*2 = 3/2 by norm_num] at hsq
  rw [grid_sum (fun i => (fourierCellSup n G i)^(4/3:ℝ))] at hsq
  refine ((sum_le_sum fun r _ => row r).trans coord).trans ?_
  rw [grid_sum (fun u => ‖walshFourier n f u‖^(4/3:ℝ))]
  change _ ≤ _ * _ * _ * (∑ j, ‖fourierCoeff n G j‖^(4/3:ℝ))^(3/2:ℝ)
  exact (mul_le_mul_of_nonneg_left hsq (show 0 ≤ 8*(maxDivisorCount (2^(2*n)):ℝ)*
    (∑ i ∈ range M,(a i)^(4/3:ℝ))^(3/2:ℝ) by dsimp [a]; positivity)).trans_eq (by ring)

/-! ## A 64-interval transfer certificate in the coordinate `sin (πx)` -/

-- Pack the 21-bit ordinates into a numeral at elaboration time for kernel evaluation.
local macro "knotData%[" xs:num,* "]" : term => do
  let mut v := 0
  for x in xs.getElems.reverse do
    v := v*2097152+x.getNat
  return Lean.quote v

private def knot (i : ℕ) : ℕ :=
  let data := knotData%[1000000, 1001251, 1003086, 1005207, 1007522, 1009986, 1012565, 1015239,
    1017992, 1020813, 1023690, 1026618, 1029588, 1032596, 1035637, 1038707,
    1041803, 1044922, 1048060, 1051217, 1054388, 1057574, 1060772, 1063981,
    1067198, 1070424, 1073657, 1076896, 1080140, 1083389, 1086642, 1089897,
    1093154, 1096413, 1099674, 1102935, 1106196, 1109458, 1112718, 1115978,
    1119236, 1122493, 1125749, 1129001, 1132252, 1135500, 1138746, 1141988,
    1145228, 1148464, 1151696, 1154925, 1158151, 1161372, 1164590, 1167804,
    1171013, 1174218, 1177419, 1180615, 1183807, 1186994, 1190177, 1193356,
    1196529]
  (data >>> (21*(min i 64)))%2097152

private abbrev mesh := 393216

private def lowerSin (i : ℕ) := 64*i
private def upperSin (i : ℕ) := 64*(i+1)

-- The 64 linear segments each span 6144 units of the checking mesh.
private def sample (j : ℕ) : ℕ :=
  let i := j/6144
  6144*knot i + j%6144*(knot (i+1)-knot i)

-- Four integer Newton steps propose an enclosure. Each cell checks both square inequalities.
private def cosGuess (j : ℕ) : ℕ :=
  let z := mesh^2-j^2
  let step (g : ℕ) := (g+z/g)/2
  let g := step (step (step (step mesh)))
  if g*g ≤ z then g else g-1

private def lowerCos (i : ℕ) := cosGuess (upperSin i)
private def upperCos (i : ℕ) := cosGuess (lowerSin i)+1
private def lowerParent (i : ℕ) := 2*lowerSin i*lowerCos i/mesh
private def upperParent (i : ℕ) := 2*upperSin i*upperCos i/mesh+1

-- These are cubes after clearing the common denominator of the transfer row.
private def branchCube (s : ℕ) := s^4*(10000*sample s)^3
private def parentCube (k t : ℕ) := mesh^4*(k*sample t)^3

private def upperTest (X Y Z : ℕ) := decide (X+Y ≤ Z ∧ 27*X*Y*Z ≤ (Z-(X+Y))^3)
private def lowerTest (X Y Z : ℕ) := decide (Z ≤ X+Y ∨ (Z-(X+Y))^3 ≤ 27*X*Y*Z)

private def cellTest (i : ℕ) :=
  decide ((lowerCos i)^2 + (upperSin i)^2 ≤ mesh^2 ∧ mesh^2 < (upperCos i)^2+(lowerSin i)^2) &&
  upperTest (branchCube (upperSin i)) (branchCube (upperCos i)) (parentCube 11968 (lowerParent i)) &&
  lowerTest (branchCube (lowerSin i)) (branchCube (lowerCos i)) (parentCube 11960 (upperParent i))

private def checkBlock : ℕ → ℕ → Bool
  | 0, i => cellTest i
  | Nat.succ d, i => checkBlock d i && checkBlock d (i+2^d)

private theorem knot_mono : Monotone knot := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < 64
  · exact (by decide : ∀ j : Fin 64, knot j.val ≤ knot (j.val+1)) ⟨i,hi⟩
  · unfold knot
    rw [min_eq_right (by omega : 64 ≤ i), min_eq_right (by omega : 64 ≤ i+1)]

private theorem sample_interval (j : ℕ) :
    6144*knot (j/6144) ≤ sample j ∧ sample j ≤ 6144*knot (j/6144+1) := by
  let a := knot (j/6144)
  let b := knot (j/6144+1)
  have hab : a ≤ b := knot_mono (by omega)
  have hrem : j%6144 ≤ 6144 := by omega
  have ht := Nat.mul_le_mul_right (b-a) hrem
  change 6144*a ≤ 6144*a+_ ∧ 6144*a+j%6144*(b-a) ≤ 6144*b
  rw [Nat.mul_sub 6144 b a] at ht
  have := Nat.mul_le_mul_left 6144 hab
  omega

private theorem sample_mono : Monotone sample := by
  intro i j hij
  by_cases he : i/6144 = j/6144
  · simp only [sample, he]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    omega
  · exact (sample_interval i).2.trans ((Nat.mul_le_mul_left 6144
      (knot_mono (by omega : i/6144+1 ≤ j/6144))).trans (sample_interval j).1)

-- Linear interpolation between consecutive samples recovers the affine segment.
private noncomputable def profile (x : ℝ) : ℝ :=
  let t := (mesh:ℝ)*x
  let j := ⌊t⌋₊
  sample j + (t-j)*((sample (j+1):ℝ)-sample j)

private theorem profile_interval {x : ℝ} (hx : 0 ≤ x) :
    let j := ⌊(mesh:ℝ)*x⌋₊
    (sample j:ℝ) ≤ profile x ∧ profile x ≤ sample (j+1) := by
  intro j
  have ht : 0 ≤ (mesh:ℝ)*x := by positivity
  have h₁ := Nat.floor_le ht
  have h₂ := Nat.lt_floor_add_one ((mesh:ℝ)*x)
  have hd : (sample j:ℝ) ≤ sample (j+1) := Nat.cast_le.mpr (sample_mono (Nat.le_succ _))
  change _ ≤ (sample j:ℝ)+((mesh:ℝ)*x-j)*(sample (j+1)-sample j) ∧ _ ≤ _
  unfold profile
  change (j:ℝ) ≤ _ at h₁
  change _ < (j:ℝ)+1 at h₂
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hd))
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h₂.le) (sub_nonneg.mpr hd)]

private theorem profile_box {x : ℝ} {a b : ℕ} (ha : (a:ℝ) ≤ mesh*x) (hb : (mesh:ℝ)*x < b)
    (hx : 0 ≤ x) : (sample a:ℝ) ≤ profile x ∧ profile x ≤ sample b := by
  obtain ⟨hl,hu⟩ := profile_interval hx
  refine ⟨(Nat.cast_le.mpr (sample_mono (Nat.le_floor ha))).trans hl, hu.trans (Nat.cast_le.mpr (sample_mono ?_))⟩
  exact (Nat.floor_lt (by positivity)).mpr hb

private theorem profile_bounds {x : ℝ} (hx : 0 ≤ x) :
    6144000000 ≤ profile x ∧ profile x ≤ 7372800000 := by
  obtain ⟨hl,hu⟩ := profile_interval hx
  refine ⟨(Nat.cast_le.mpr (sample_mono (Nat.zero_le _)) : ((sample 0:ℕ):ℝ) ≤ _).trans hl, hu.trans ?_⟩
  change _ ≤ ((7372800000:ℕ):ℝ)
  apply Nat.cast_le.mpr
  refine (sample_interval _).2.trans ?_
  have sat (i : ℕ) : knot i ≤ 1200000 := by
    have he : knot i = knot (min i 64) := by simp only [knot,min_assoc,min_self]
    rw [he]
    exact (knot_mono (min_le_right i 64)).trans (by decide : knot 64 ≤ 1200000)
  exact Nat.mul_le_mul_left 6144 (sat _)

private theorem profile_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : profile x ≤ profile y := by
  have h := mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ (mesh:ℝ))
  by_cases he : ⌊(mesh:ℝ)*x⌋₊ = ⌊(mesh:ℝ)*y⌋₊
  · simp only [profile, he]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right h _)
      (sub_nonneg.mpr (Nat.cast_le.mpr (sample_mono (Nat.le_succ _))))) _
  · exact (profile_interval hx).2.trans ((Nat.cast_le.mpr (sample_mono
      (Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.floor_le_floor h) he)))).trans (profile_interval (hx.trans hxy)).1)

private theorem cubic_compare {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    (a+b ≤ c ↔ a^3+b^3+3*a*b*c ≤ c^3) ∧ (c ≤ a+b ↔ c^3 ≤ a^3+b^3+3*a*b*c) := by
  let K := c^2+(a+b)*c+(a-b)^2+a*b
  have hk : 0 < K := by dsimp [K]; positivity
  have he : c^3-(a^3+b^3+3*a*b*c) = (c-(a+b))*K := by dsimp [K]; ring
  constructor
  · rw [← sub_nonneg, ← sub_nonneg (a := c^3), he, mul_nonneg_iff_of_pos_right hk]
  · rw [← sub_nonpos, ← sub_nonpos (a := c^3), he]
    exact ⟨fun h => mul_nonpos_of_nonpos_of_nonneg h hk.le, fun h => le_of_not_gt (fun hh => (mul_pos hh hk).not_ge h)⟩

private theorem cube_tests {a b c : ℝ} {X Y Z : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hx : a^3 = X) (hy : b^3 = Y) (hz : c^3 = Z) :
    (upperTest X Y Z = true → a+b ≤ c) ∧ (lowerTest X Y Z = true → c ≤ a+b) := by
  have hp : (3*a*b*c)^3 = (27*X*Y*Z:ℕ) := by push_cast; rw [← hx, ← hy, ← hz]; ring
  have castDiff (h : X+Y ≤ Z) : ((Z-(X+Y):ℕ):ℝ) = c^3-(a^3+b^3) := by
    rw [Nat.cast_sub h, Nat.cast_add, ← hx, ← hy, ← hz]
  constructor
  · intro hu
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true hu
    apply (cubic_compare ha hb hc).1.mpr
    have h : (3*a*b*c)^3 ≤ (((Z-(X+Y):ℕ):ℝ))^3 := by rw [hp]; exact_mod_cast h₂
    have hh := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h
    rw [castDiff h₁] at hh
    linarith
  · intro hl
    apply (cubic_compare ha hb hc).2.mpr
    rcases of_decide_eq_true hl with h | h
    · have ht : c^3 ≤ a^3+b^3 := by rw [hx,hy,hz]; exact_mod_cast h
      linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) ha) hb) hc.le]
    · by_cases ht : X+Y ≤ Z
      · have hle : (((Z-(X+Y):ℕ):ℝ))^3 ≤ (3*a*b*c)^3 := by rw [hp]; exact_mod_cast h
        have hh := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hle
        rw [castDiff ht] at hh
        linarith
      · have ht' : c^3 ≤ a^3+b^3 := by rw [hx,hy,hz]; exact_mod_cast (by omega : Z ≤ X+Y)
        linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) ha) hb) hc.le]

private theorem block_sound (d i : ℕ) (h : checkBlock d i = true) :
    ∀ k < 2^d, cellTest (i+k) = true := by
  induction d generalizing i with
  | zero => intro k hk; simpa [checkBlock, show k = 0 by simpa using hk] using h
  | succ d ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    intro k hk
    by_cases hlt : k < 2^d
    · exact ih i h₁ k hlt
    · rw [pow_succ] at hk
      simpa only [show i+2^d+(k-2^d) = i+k by omega] using ih (i+2^d) h₂ (k-2^d) (by omega)

private theorem sample_pos (i : ℕ) : 0 < sample i :=
  (by decide : 0 < sample 0).trans_le (sample_mono (Nat.zero_le i))

private noncomputable abbrev fracPow (x : ℝ) := x^(4/3:ℝ)

private theorem frac_cube {x : ℝ} (hx : 0 ≤ x) : (fracPow x)^3 = x^4 := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

-- On the first octant the child coordinates are s and c and the parent is 2*s*c.
-- Monotonicity of the interpolant bounds all three values throughout a checking cell.
private theorem row_bounds {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hle : s ≤ c)
    (hcirc : s^2+c^2 = 1) (checks : ∀ i < 4352, cellTest i = true) :
    (11960/10000:ℝ)*profile (2*s*c) ≤ fracPow s*profile s+fracPow c*profile c ∧
    fracPow s*profile s+fracPow c*profile c ≤ (11968/10000:ℝ)*profile (2*s*c) := by
  let i := ⌊6144*s⌋₊
  have h₀ : (i:ℝ) ≤ 6144*s := Nat.floor_le (by positivity)
  have h₁ : 6144*s < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hs₀ : (lowerSin i:ℝ) ≤ mesh*s := by simp only [lowerSin,Nat.cast_mul,Nat.cast_ofNat]; linarith
  have hs₁ : (mesh:ℝ)*s < upperSin i := by simp only [upperSin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]; linarith
  have hi : i < 4352 := (Nat.floor_lt (by positivity)).mpr (by
    by_contra! hh
    have hs' : 17/24 ≤ s := by norm_num at hh; linarith
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17/24) hs' 2,
      pow_le_pow_left₀ hs hle 2, hcirc])
  have test := checks i hi
  obtain ⟨⟨hbox,hu⟩,hl⟩ := (Bool.and_eq_true_iff.mp test).imp_left Bool.and_eq_true_iff.mp
  obtain ⟨hL,hU⟩ := of_decide_eq_true hbox
  have hL' : (lowerCos i:ℝ)^2+(upperSin i:ℝ)^2 ≤ (mesh:ℝ)^2 := by exact_mod_cast hL
  have hU' : (mesh:ℝ)^2 < (upperCos i:ℝ)^2+(lowerSin i:ℝ)^2 := by exact_mod_cast hU
  have circle : ((mesh:ℝ)*s)^2+(mesh*c)^2 = (mesh:ℝ)^2 := by
    rw [mul_pow, mul_pow, ← mul_add, hcirc, mul_one]
  have hc₀ : (lowerCos i:ℝ) ≤ mesh*c := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ (mesh:ℝ)*s) hs₁.le 2]
  have hc₁ : (mesh:ℝ)*c < upperCos i := by
    apply lt_of_not_ge
    intro h
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (upperCos i)) h 2,
      pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (lowerSin i)) hs₀ 2]
  have ht₀ : (lowerParent i:ℝ) ≤ mesh*(2*s*c) := by
    have h := Nat.cast_div_le (α := ℝ) (m := 2*lowerSin i*lowerCos i) (n := mesh)
    simp only [Nat.cast_mul,Nat.cast_ofNat] at h
    refine h.trans ((div_le_iff₀ (by norm_num : 0 < (mesh:ℝ))).mpr ?_)
    nlinarith only [mul_le_mul hs₀ hc₀ (Nat.cast_nonneg _) (by positivity)]
  have ht₁ : (mesh:ℝ)*(2*s*c) < upperParent i := by
    have hh := Nat.lt_mul_div_succ (2*upperSin i*upperCos i) (by decide : 0 < mesh)
    have cast : (2:ℝ)*upperSin i*upperCos i < (mesh:ℝ)*upperParent i := by exact_mod_cast hh
    apply lt_of_mul_lt_mul_left (a := (mesh:ℝ)) _ (by positivity)
    nlinarith only [mul_le_mul hs₁.le hc₁.le (by positivity : 0 ≤ (mesh:ℝ)*c)
      (by positivity : (0:ℝ) ≤ upperSin i), cast]
  have ps := profile_box hs₀ hs₁ hs
  have pc := profile_box hc₀ hc₁ hc
  have pt := profile_box ht₀ ht₁ (by positivity)
  let A (j : ℕ) := fracPow j*(10000*sample j)
  let B (k j : ℕ) := fracPow mesh*((k:ℝ)*sample j)
  have apos (j : ℕ) : 0 ≤ A j := by dsimp [A,fracPow]; positivity
  have bpos (k j : ℕ) (hk : 0 < k) : 0 < B k j := by
    have := sample_pos j
    dsimp [B,fracPow]; positivity
  have acube (j : ℕ) : (A j)^3 = branchCube j := by
    simp only [A,branchCube,mul_pow, frac_cube (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_mul,Nat.cast_ofNat]
  have bcube (k j : ℕ) : (B k j)^3 = parentCube k j := by
    dsimp only [B]
    rw [mul_pow, frac_cube (by positivity)]
    push_cast [parentCube]
    ring
  have lo := (cube_tests (apos (lowerSin i)) (apos (lowerCos i)) (bpos 11960 (upperParent i) (by decide))
    (acube _) (acube _) (bcube _ _)).2 hl
  have up := (cube_tests (apos (upperSin i)) (apos (upperCos i)) (bpos 11968 (lowerParent i) (by decide))
    (acube _) (acube _) (bcube _ _)).1 hu
  let K := fracPow mesh * 10000
  have hK : 0 < K := by dsimp [K,fracPow]; positivity
  have squeeze (x : ℝ) (j k : ℕ) (hx : 0 ≤ x) (h₀ : (j:ℝ) ≤ mesh*x)
      (h₁ : (mesh:ℝ)*x ≤ k) (p₀ : (sample j:ℝ) ≤ profile x) (p₁ : profile x ≤ sample k) :
      A j ≤ K*(fracPow x*profile x) ∧ K*(fracPow x*profile x) ≤ A k := by
    have eqK : K*(fracPow x*profile x) = fracPow ((mesh:ℝ)*x)*(10000*profile x) := by
      dsimp only [K,fracPow]
      rw [Real.mul_rpow (by positivity) hx]
      ring
    rw [eqK]
    exact ⟨mul_le_mul (Real.rpow_le_rpow (by positivity) h₀ (by norm_num))
      (mul_le_mul_of_nonneg_left p₀ (by norm_num)) (by positivity) (Real.rpow_nonneg (by positivity) _),
      mul_le_mul (Real.rpow_le_rpow (by positivity) h₁ (by norm_num))
      (mul_le_mul_of_nonneg_left p₁ (by norm_num)) (by linarith [(profile_bounds hx).1]) (Real.rpow_nonneg (by positivity) _)⟩
  have ss := squeeze s _ _ hs hs₀ hs₁.le ps.1 ps.2
  have cc := squeeze c _ _ hc hc₀ hc₁.le pc.1 pc.2
  have pL := mul_le_mul_of_nonneg_left pt.1 (show 0 ≤ fracPow mesh*11968 by dsimp [fracPow]; positivity)
  have pU := mul_le_mul_of_nonneg_left pt.2 (show 0 ≤ fracPow mesh*11960 by dsimp [fracPow]; positivity)
  change fracPow (mesh:ℝ)*(11960*sample (upperParent i)) ≤ _ at lo
  change _ ≤ fracPow (mesh:ℝ)*(11968*sample (lowerParent i)) at up
  constructor <;> apply (mul_le_mul_iff_right₀ hK).mp
  · rw [mul_add]
    refine le_trans ?_ (add_le_add ss.1 cc.1)
    dsimp only [K]
    linear_combination lo + pU
  · rw [mul_add]
    refine (add_le_add ss.2 cc.2).trans ?_
    dsimp only [K]
    linear_combination up + pL

private theorem first_block : checkBlock 12 0 = true := by decide +kernel
private theorem last_block : checkBlock 8 4096 = true := by decide +kernel

private theorem all_cells (i : ℕ) (hi : i < 4352) : cellTest i = true := by
  by_cases h : i < 4096
  · simpa using block_sound 12 0 first_block i h
  · simpa only [show 4096+(i-4096) = i by omega] using
      block_sound 8 4096 last_block (i-4096) (by norm_num; omega)

private theorem transfer_test {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hcirc : s^2+c^2 = 1)
    (checks : ∀ i < 4352, cellTest i = true) :
    (11960/10000:ℝ)*profile (2*s*c) ≤ fracPow s*profile s+fracPow c*profile c ∧
    fracPow s*profile s+fracPow c*profile c ≤ (11968/10000:ℝ)*profile (2*s*c) ∧
    fracPow c*profile s+fracPow s*profile c ≤ (11968/10000:ℝ)*profile (2*s*c) := by
  have main : (11960/10000:ℝ)*profile (2*s*c) ≤ fracPow s*profile s+fracPow c*profile c ∧
      fracPow s*profile s+fracPow c*profile c ≤ (11968/10000:ℝ)*profile (2*s*c) := by
    rcases le_total s c with h | h
    · exact row_bounds hs hc h hcirc checks
    · simpa only [show 2*c*s = 2*s*c by ring, add_comm (fracPow c*profile c)] using
        row_bounds hc hs h (by linarith) checks
  refine ⟨main.1, main.2, le_trans ?_ main.2⟩
  rcases le_total s c with h | h
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hs h (by norm_num : (0:ℝ) ≤ 4/3)))
      (sub_nonneg.mpr (profile_mono hs h))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hc h (by norm_num : (0:ℝ) ≤ 4/3)))
      (sub_nonneg.mpr (profile_mono hc h))]

private noncomputable def moment (S : Finset ℕ) (l : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ range (2^l), fracPow ‖lift (2^l) (fun y => (word (S ∩ range l) y:ℂ)) (d+x)‖

private theorem moment_zero (S : Finset ℕ) (x : ℝ) : moment S 0 x = 1 := by
  simp [moment, fracPow, lift, word, walshSign, phase]

private theorem moment_step (S : Finset ℕ) (l : ℕ) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    let s := Real.sin (Real.pi*x/2)
    let c := Real.cos (Real.pi*x/2)
    moment S (l+1) x =
      fracPow (if l ∈ S then s else c) * moment S l (x/2) +
      fracPow (if l ∈ S then c else s) * moment S l ((1+x)/2) := by
  intro s c
  have pos := transfer_bounds hx
  have hnrm (u v : ℂ) : fracPow ‖u*v‖ = fracPow ‖v‖ * fracPow ‖u‖ := by
    unfold fracPow
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm]
  rw [moment, pow_succ']
  conv_lhs => arg 1; rw [Nat.mul_comm]
  rw [sum_blocks]
  have split (i h : ℕ) := lift_split (by decide : 0 < 2) (Nat.two_pow_pos l)
    (f := fun y => (word (S ∩ range (l+1)) y:ℂ))
    (u := fun y => (word (S ∩ range l) y:ℂ)) (v := signDigit (decide (l ∈ S)))
    (fun a ha j _ => word_digit l S a ha j) i h x
  simp only [split, hnrm, ← mul_sum]
  change (∑ h ∈ range 2, fracPow ‖lift 2 (signDigit (decide (l ∈ S))) (h+x)‖ *
    moment S l ((h+x)/2)) = _
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, lift_digit,
    show Real.pi*(1+x)/2 = Real.pi*x/2+Real.pi/2 by ring, Real.sin_add_pi_div_two,
    Real.cos_add_pi_div_two, abs_neg, abs_of_nonneg pos.1, abs_of_nonneg pos.2.1,
    decide_eq_true_eq, s, c]

private noncomputable def shape (x : ℝ) := profile (Real.sin (Real.pi*x))

private theorem shape_bounds {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    6144000000 ≤ shape x ∧ shape x ≤ 7372800000 := profile_bounds
  (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
    (mul_le_of_le_one_right Real.pi_pos.le hx.2))

private theorem shape_step {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    let s := Real.sin (Real.pi*x/2)
    let c := Real.cos (Real.pi*x/2)
    (11960/10000:ℝ)*shape x ≤ fracPow s*shape (x/2)+fracPow c*shape ((1+x)/2) ∧
    fracPow s*shape (x/2)+fracPow c*shape ((1+x)/2) ≤ (11968/10000:ℝ)*shape x ∧
    fracPow c*shape (x/2)+fracPow s*shape ((1+x)/2) ≤ (11968/10000:ℝ)*shape x := by
  intro s c
  have pos := transfer_bounds hx
  have h := transfer_test pos.1 pos.2.1 (Real.sin_sq_add_cos_sq _) all_cells
  have ht : shape x = profile (2*s*c) := by
    unfold shape
    rw [show Real.pi*x = 2*(Real.pi*x/2) by ring, Real.sin_two_mul]
  rw [ht, shape, shape, show Real.pi*(x/2) = Real.pi*x/2 by ring,
    show Real.pi*((1+x)/2) = Real.pi*x/2+Real.pi/2 by ring, Real.sin_add_pi_div_two]
  exact h

private theorem moment_upper (S : Finset ℕ) (l : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    moment S l x ≤ ((11968/10000:ℝ)^l/6144000000)*shape x := by
  induction l generalizing x with
  | zero => rw [moment_zero, pow_zero]; linarith [(shape_bounds hx).1]
  | succ l ih =>
    let s := Real.sin (Real.pi*x/2)
    let c := Real.cos (Real.pi*x/2)
    have p := transfer_bounds hx
    have test := shape_step hx
    let v := (11968/10000:ℝ)^l/6144000000
    have h (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : fracPow a*shape (x/2)+fracPow b*shape ((1+x)/2) ≤
        (11968/10000:ℝ)*shape x) :
        fracPow a*moment S l (x/2)+fracPow b*moment S l ((1+x)/2) ≤
        ((11968/10000:ℝ)^(l+1)/6144000000)*shape x := by
      have h₀ := ih (x := x/2) ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have h₁ := ih (x := (1+x)/2) ⟨by linarith [hx.1],by linarith [hx.2]⟩
      refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (Real.rpow_nonneg ha _))
        (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hb _))).trans ?_
      convert mul_le_mul_of_nonneg_left ht (show 0 ≤ v by dsimp [v]; positivity) using 1 <;> dsimp [v] <;> ring
    rw [moment_step S l x hx]
    split_ifs with hh
    · exact h s c p.1 p.2.1 test.2.1
    · exact h c s p.2.1 p.1 test.2.2

private theorem moment_lower (S : Finset ℕ) (l : ℕ) (hS : range l ⊆ S) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ((11960/10000:ℝ)^l/7372800000)*shape x ≤ moment S l x := by
  induction l generalizing x with
  | zero => rw [moment_zero,pow_zero]; linarith [(shape_bounds hx).2]
  | succ l ih =>
    have p := transfer_bounds hx
    rw [moment_step S l x hx, ite_eq_left (hS (mem_range.mpr (Nat.lt_succ_self l))), ite_eq_left (hS (mem_range.mpr (Nat.lt_succ_self l)))]
    have hS' := (range_mono (Nat.le_succ l)).trans hS
    have h₀ := ih hS' (x := x/2) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have h₁ := ih hS' (x := (1+x)/2) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₀ (Real.rpow_nonneg p.1 _))
      (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg p.2.1 _)))
    convert mul_le_mul_of_nonneg_left (shape_step hx).1
      (show 0 ≤ (11960/10000:ℝ)^l/7372800000 by positivity) using 1 <;> ring

private theorem moment_fourier {l : ℕ} {W : Finset ℕ} (hW : W ⊆ range l) :
    ∑ d, ‖walshFourier l W d‖^(4/3:ℝ) = moment W l 0 := by
  rw [grid_sum]
  simp only [moment, inter_eq_left.mpr hW, add_zero, walsh_lift, fracPow]

/-- The uniform cyclic Fourier moment of order four thirds is bounded by a fixed
multiple of the upper transfer base to the length of the word. -/
theorem walsh_fourier_l43_le_pow {l : ℕ} {W : Finset ℕ} (hW : W ⊆ range l) :
    ∑ d, ‖walshFourier l W d‖^(4/3:ℝ) ≤ (6/5:ℝ)*(11968/10000:ℝ)^l := by
  rw [moment_fourier hW]
  have hx : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,by norm_num⟩
  refine (moment_upper W l hx).trans ?_
  exact (mul_le_mul_of_nonneg_left (shape_bounds hx).2 (by positivity)).trans_eq (by ring)

/-- Thue–Morse attains at least the lower transfer base at every finite length. -/
theorem thueMorse_fourier_l43_lower (l : ℕ) :
    (5/6:ℝ)*(1196/1000:ℝ)^l ≤ ∑ d, ‖walshFourier l (range l) d‖^(4/3:ℝ) := by
  rw [moment_fourier Subset.rfl]
  have hx : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,by norm_num⟩
  refine le_trans ?_ (moment_lower _ l Subset.rfl hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shape_bounds hx).1 (by positivity))
  ring_nf
  exact le_rfl

/-- The upper transfer base is strictly below the threshold for exponent one ninth. -/
theorem walsh_l43_base_pow_lt : ((11968 : ℝ) / 10000)^27 < 2^7 := by norm_num

private theorem half_word_cost {n : ℕ} {f g : Finset ℕ} (hf : f ⊆ range n) (hg : g ⊆ range n) :
    (∑ u, ‖walshFourier n f u‖^(4/3:ℝ))^(3/2:ℝ)*
      (∑ j, ‖walshFourier n g j‖^(4/3:ℝ))^(3/2:ℝ) ≤
        (6/5:ℝ)^3*((11968/10000:ℝ)^3)^n := by
  have bound {W : Finset ℕ} (hw : W ⊆ range n) := Real.rpow_le_rpow
    (sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg (walshFourier n W j)) (4/3))
    (walsh_fourier_l43_le_pow hw) (by norm_num : 0 ≤ (3/2:ℝ))
  refine (mul_le_mul (bound hf) (bound hg) (by positivity) (by positivity)).trans_eq ?_
  rw [← sq, ← Real.rpow_mul_natCast (by positivity)]
  rw [show (3/2:ℝ)*(2:ℕ) = 3 by norm_num, Real.rpow_ofNat, mul_pow]
  congr 1
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 3]

/-- Every nonempty Walsh word has mean squared bias at most the stated polynomial
and divisor factors times two to the power minus one ninth of the full depth. -/
theorem singleWalsh_uniform_beats_one_ninth {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ range (2*n)) (hne : S.Nonempty) :
    (1/((oddOrders n).card:ℝ))*∑ r ∈ oddOrders n, (walshBias (2*n) (shorOrderLaw (2*n) r) S)^2 ≤
      56*(maxDivisorCount (2^(2*n)):ℝ)*((n:ℝ)+3)^2*(2:ℝ)^(-(2*(n:ℝ))/9) := by
  let f := (S.filter (n ≤ ·)).image (· - n)
  let g := S.filter (· < n)
  have hf : f ⊆ range n := by
    rintro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := mem_range.mp (hS (mem_filter.mp hj).1)
    exact mem_range.mpr (by omega)
  have hg : g ⊆ range n := fun _ hj => mem_range.mpr (mem_filter.mp hj).2
  let C := 8*(maxDivisorCount (2^(2*n)):ℝ)*((n:ℝ)+3)^2
  have pos : 0 ≤ C := by dsimp [C]; positivity
  have h := walsh_l43_two_coord_sum_sq_le hn hS hne
  dsimp only at h
  rw [mul_assoc (8*(maxDivisorCount (2^(2*n)):ℝ)*((n:ℝ)+3)^2)] at h
  have total := h.trans (mul_le_mul_of_nonneg_left (half_word_cost hf hg) pos)
  have val := mul_le_mul (window_scale n) total (sum_nonneg fun r _ => sq_nonneg _) (by positivity)
  have base : (11968/10000:ℝ)^3 ≤ (2:ℝ)^((7:ℝ)/9) := by
    apply le_of_pow_le_pow_left₀ (by decide : 9 ≠ 0) (by positivity)
    rw [← pow_mul, ← Real.rpow_mul_natCast (by norm_num)]
    simpa only [Nat.cast_ofNat, show (7/9:ℝ)*9 = 7 by norm_num, Real.rpow_ofNat] using walsh_l43_base_pow_lt.le
  have scale := pow_le_pow_left₀ (by norm_num) base n
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at scale
  have exp := mul_le_mul_of_nonneg_left scale (by positivity : 0 ≤ (2:ℝ)^(-(n:ℝ)))
  rw [← Real.rpow_add (by norm_num), show -(n:ℝ)+7/9*n = -(2*n)/9 by ring] at exp
  have hconst : (4:ℝ)*8*(6/5)^3 ≤ 56 := by norm_num
  refine val.trans ?_
  let D := (maxDivisorCount (2^(2*n)):ℝ)*((n:ℝ)+3)^2
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul hconst exp (by positivity) (by norm_num))
    (show 0 ≤ D by dsimp [D]; positivity)
  convert hh using 1 <;> dsimp [C,D] <;> ring

/-- The certified upper base gives an exponent above one ninth, while Thue–Morse
forces the exponent of this two-coordinate bound below 0.113. -/
theorem walsh_l43_exponent_comparisons :
    1/9 < (1/2:ℝ) - (3/2)*(Real.log (11968/10000)/Real.log 2) ∧
    (1/2:ℝ) - (3/2)*(Real.log (1196/1000)/Real.log 2) < 113/1000 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have up := Real.log_lt_log (by positivity) walsh_l43_base_pow_lt
  have lo := Real.log_lt_log (by positivity) (by norm_num : (2:ℝ)^8 < (1196/1000:ℝ)^31)
  rw [Real.log_pow, Real.log_pow] at up lo
  have a : Real.log (11968/10000)/Real.log 2 < 7/27 := (div_lt_iff₀ hp).mpr (by norm_num at up ⊢; linarith)
  have b : 8/31 < Real.log (1196/1000)/Real.log 2 := (lt_div_iff₀ hp).mpr (by norm_num at lo ⊢; linarith)
  constructor <;> linarith

#print axioms oddWeight_walsh_reflection
#print axioms oddWeight_walsh_bias_le_subgroup_mass
#print axioms oddWeight_walsh_bias_le_two_pow_neg_b_add_inv_r
#print axioms oddWeight_walsh_quarter_msb_pointwise_half
#print axioms walsh_dirichlet_shift_lp_bound
#print axioms walsh_l43_two_coord_sum_sq_le
#print axioms walsh_fourier_l43_le_pow
#print axioms walsh_l43_base_pow_lt
#print axioms singleWalsh_uniform_beats_one_ninth
#print axioms thueMorse_fourier_l43_lower
#print axioms walsh_l43_exponent_comparisons
#print axioms character_cauchy_majorant_lower_1_over_144

end ShorResearch.WalshL43AndOddWeight
