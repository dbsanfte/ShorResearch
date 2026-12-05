import ShorResearch.WalshL43AndOddWeight

/-!
# Signed shell operators for the balanced readout

The rows are indexed by odd orders. Each column collects both triangular lifts
at one residue of the high Fourier grid, retaining the complex low-word phase.
-/

namespace ShorResearch.SignedShellOperator

open Finset ScatteredReadout ReadoutPhaseTransition SingleWalshReadout WalshL43AndOddWeight
open private word word_abs fourier_nat transform transform_energy kernel kernel_scale period_reduce
  word_period sum_blocks grid_sum bias_fourier coeff_nonneg cutCoeff cut_nonneg weighted_sq
  divisor_column window_card generator generator_order phase char_sum inversion coeff from
  ShorResearch.SingleWalshReadout
open private lift lift_split word_digit signDigit dirichlet_neg phase_conj word_gram digit_eq_iff
  lift_digit pi_square_lt_ten from ShorResearch.UniformWalshAndHybridBasis
open private walsh_lift split_word cut_line cell_mem_bound cell_nonneg residue_row from
  ShorResearch.WalshL43AndOddWeight
open private phase_norm phase_add phase_int from ShorResearch.ReadoutLowerBounds
open private norm_dirichletNorm_le_left norm_dirichletNorm_le_right harmonic_sum_le_one_add_log from
  ShorResearch.ScatteredReadout
open private grid_norm from ShorResearch.ReadoutPhaseTransition

/-- Normalized Fourier polynomial of the low word at a frequency in cycles per sample. -/
noncomputable def lowBeta (n : ℕ) (g : ZMod (2 ^ n) → ℂ) (z : ℝ) : ℂ :=
  (2 ^ n : ℂ)⁻¹ * ∑ ℓ ∈ range (2 ^ n),
    g ℓ * Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (z : ℂ))

/-- Residues whose canonical representative has exact two-adic valuation `v`. -/
def shellIndices (n v : ℕ) : Finset (ZMod (2 ^ n)) :=
  univ.filter fun u => u.val % (2 ^ (v + 1)) = 2 ^ v

/-- Signed triangularly weighted Fourier samples in one residue class. -/
noncomputable def shellEntry (n : ℕ) (g : ZMod (2 ^ n) → ℂ) (r : ℕ)
    (u : ZMod (2 ^ n)) : ℂ :=
  ∑ d ∈ (Ico 1 (2 ^ (2 * n))).filter (fun d : ℕ => (d : ZMod (2 ^ n)) = u),
    (shorFourierCoeff (2 * n) r d : ℂ) * lowBeta n g ((d : ℝ) / 2 ^ (2 * n))

/-- Squared Euclidean norm of the signed shell readout over the odd order window. -/
noncomputable def shellEnergy (n v : ℕ) (g x : ZMod (2 ^ n) → ℂ) : ℝ :=
  ∑ r ∈ oddOrders n, ‖∑ u ∈ shellIndices n v, shellEntry n g r u * x u‖ ^ 2

/-- A low Walsh word selecting the single bit at position `b`. -/
def lowBit (n b : ℕ) (ℓ : ZMod (2 ^ n)) : ℂ :=
  if ℓ.val.testBit b then -1 else 1

/-- A point mass with mean square one on the low grid. -/
noncomputable def lowSpike (n : ℕ) (ℓ : ZMod (2 ^ n)) : ℂ :=
  if ℓ = 0 then (Real.sqrt (2 ^ n) : ℂ) else 0

private theorem square_grid (n : ℕ) : 2 ^ (2*n) = 2^n * 2^n := by rw [two_mul, pow_add]

private theorem window {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) :
    0 < r ∧ 2^n ≤ 2*r ∧ r ≤ 2^n ∧ (2^n).Coprime r := by
  obtain ⟨hi, ho⟩ := mem_filter.mp hr
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
  have h : 2^n = 2^(n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact ⟨(Nat.two_pow_pos _).trans hl, by omega, by omega, (Nat.coprime_two_left.mpr ho).pow_left _⟩

private theorem blocks_lt {M u j : ℕ} (hu : u < M) (hj : j < M) : u+j*M < M*M := by
  have h := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at h
  omega

private theorem shell_ne_zero {n v : ℕ} {u : ZMod (2^n)} (hu : u ∈ shellIndices n v) : u ≠ 0 := by
  rintro rfl
  simp [shellIndices, (Nat.two_pow_pos v).ne] at hu

private theorem beta_lift (n : ℕ) (g : ZMod (2^n) → ℂ) (t : ℝ) :
    lowBeta n g (t / (2^n : ℕ)) = lift (2^n) (fun a => g a) t := by
  rw [lowBeta, lift, ← div_eq_inv_mul]
  push_cast
  congr 1
  apply sum_congr rfl
  intro a _
  congr 2
  push_cast
  ring_nf

private theorem factor_fourier (n : ℕ) (S : Finset ℕ) (d : ℕ) :
    walshFourier (2*n) S d =
      lowBeta n (fun a => (walshChar (S.filter (· < n)) a.val : ℂ)) (d / (2:ℝ)^(2*n)) *
        walshFourier n ((S.filter (n ≤ ·)).image (· - n)) d := by
  let M := 2^n
  let G (a : ZMod M) : ℂ := word (S.filter (· < n)) a.val
  let f := (S.filter (n ≤ ·)).image (· - n)
  let u := d % M
  let j := d / M
  have hd : u+j*M = d := by rw [mul_comm j, Nat.mod_add_div]
  have hs := lift_split (K := M) (N := M) (Nat.two_pow_pos n) (Nat.two_pow_pos n)
    (f := fun y => (word S y : ℂ)) (u := fun a => G a) (v := fun h => (word f h : ℂ))
    (by
      intro a ha h _
      simpa only [G, ZMod.val_natCast_of_lt ha, ← Complex.ofReal_mul] using
        congrArg Complex.ofReal (split_word n S ha h)) j u 0
  simp only [add_zero, hd] at hs
  have hcast : (u : ZMod M) = d := ZMod.natCast_mod d M
  have hreal : (d:ℝ) / 2^(2*n) = ((j:ℝ)+u/M)/M := by
    have h := congrArg (Nat.cast (R := ℝ)) hd
    push_cast at h
    rw [two_mul, pow_add, ← h]
    dsimp [M]
    push_cast
    field_simp
    ring
  change walshFourier (2*n) S d = lowBeta n G _ * walshFourier n f d
  rw [walsh_lift, square_grid, hs, hreal, beta_lift, ← hcast, walsh_lift]

private theorem shell_support {n v b : ℕ} {F : Finset ℕ} (hn : n = b+1+v)
    (hb : b ∈ F) (hF : F ⊆ range (b+1)) (u : ZMod (2^n)) (hu : u ∉ shellIndices n v) :
    walshFourier n F u = 0 := by
  let D := 2^v
  let H := 2^(b+1)
  have hgrid : D*H = 2^n := by rw [hn, pow_add, mul_comm]
  rw [← ZMod.natCast_zmod_val u, fourier_nat]
  have per (a : ℕ) (ha : a ∈ range H) (j : ℕ) (_ : j ∈ range D) :
      (word F (a+j*H) : ℂ) = word F a := by
    apply congrArg Complex.ofReal
    simpa only [zero_add] using word_period (b := 0) (ℓ := b+1) (v := F)
      (by simpa using hF) a j (by simpa only [zero_add] using mem_range.mp ha)
  rw [period_reduce hgrid _ per]
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    have hD : 0 < D := Nat.two_pow_pos _
    have hdiv : u.val / D = q := by rw [hq, Nat.mul_div_cancel_left _ hD]
    have he : q % 2 = 0 := by
      by_contra h
      have hodd : q % 2 = 1 := by omega
      apply hu
      simp only [shellIndices, mem_filter, mem_univ, true_and, pow_succ, hq]
      change D*q % (D*2) = D
      rw [Nat.mul_mod_mul_left, hodd, Nat.mul_one]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero he
    rw [hdiv, hk]
    have hH : 2*2^b = H := by simp [H, pow_succ, mul_comm]
    rw [transform, ← congrArg range hH, sum_blocks]
    apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro a ha
    have digit (i : ℕ) := word_digit b F a (mem_range.mp ha) i
    rw [inter_eq_left.mpr hF, decide_eq_true hb] at digit
    simp only [sum_range_succ, sum_range_zero, zero_add, zero_mul, add_zero, one_mul]
    have hk' : kernel H (2*k) (a+2^b) = kernel H (2*k) a := by
      rw [kernel_scale hH, kernel_scale hH]
      simp [kernel, Nat.cast_add, Nat.cast_mul]
    have hsign := digit 1
    have hbase := digit 0
    simp [signDigit] at hsign hbase
    rw [hsign, hbase, hk']
    ring
  · rfl

private theorem fiber_grid {A : Type*} [AddCommMonoid A] {n : ℕ} (F : ℕ → A)
    (u : ZMod (2^n)) (hu : u ≠ 0) :
    ∑ d ∈ (Ico 1 (2^(2*n))).filter (fun d : ℕ => (d : ZMod (2^n)) = u), F d =
      ∑ j ∈ range (2^n), F (u.val+j*2^n) := by
  let M := 2^n
  have hi : u.val < M := ZMod.val_lt u
  have hp : 0 < u.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero u).mp hu)
  apply sum_nbij' (· / M) (fun j => u.val+j*M)
  · intro d hd
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr
      ((mem_Ico.mp (mem_filter.mp hd).1).2.trans_eq (square_grid n)))
  · intro j hj
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, (blocks_lt hi (mem_range.mp hj)).trans_eq
      (square_grid n).symm⟩, ?_⟩
    simp [M]
  · intro d hd
    have he := congrArg ZMod.val (mem_filter.mp hd).2
    rw [ZMod.val_natCast] at he
    change u.val + d/M*M = d
    rw [← he, mul_comm (d/M), Nat.mod_add_div]
  · intro j _
    rw [Nat.add_mul_div_right _ _ (show 0 < M from Nat.two_pow_pos n), Nat.div_eq_of_lt hi, zero_add]
  · intro d hd
    have he := congrArg ZMod.val (mem_filter.mp hd).2
    rw [ZMod.val_natCast] at he
    change F d = F (u.val + d/M*M)
    rw [← he, mul_comm (d/M), Nat.mod_add_div]

/-- The high Walsh transform is a unit vector on its valuation shell. Applying the
signed shell operator to this vector recovers the squared biases of the full word. -/
theorem walsh_bias_sum_sq_le_shellEnergy {n v : ℕ} (_hn : 2 ≤ n) (hv : v < n)
    {S : Finset ℕ} (_hS : S ⊆ range (2*n))
    (htop : n-1-v ∈ (S.filter (n ≤ ·)).image (· - n))
    (hmax : (S.filter (n ≤ ·)).image (· - n) ⊆ range (n-1-v+1)) :
    let f := (S.filter (n ≤ ·)).image (· - n)
    let g := fun a : ZMod (2^n) => (walshChar (S.filter (· < n)) a.val : ℂ)
    let x := walshFourier n f
    (∀ u ∉ shellIndices n v, x u = 0) ∧
      (∑ u ∈ shellIndices n v, ‖x u‖^2 = 1) ∧
      ∑ r ∈ oddOrders n, (walshBias (2*n) (shorOrderLaw (2*n) r) S)^2 = shellEnergy n v g x := by
  intro f g x
  have supp : ∀ u ∉ shellIndices n v, x u = 0 :=
    shell_support (by omega : n = n-1-v+1+v) htop hmax
  have restrict {A : Type} [AddCommMonoid A] (F : ZMod (2^n) → A)
      (h : ∀ u ∉ shellIndices n v, F u = 0) :
      ∑ u ∈ shellIndices n v, F u = ∑ u, F u :=
    sum_subset (subset_univ _) fun u _ hu => h u hu
  refine ⟨supp, ?_, ?_⟩
  · rw [restrict (fun u => ‖x u‖^2) (fun u hu => by simp [supp u hu]), grid_sum]
    simpa only [x, fourier_nat] using transform_energy (T := 2^n)
      (fun a => (word f a : ℂ)) (fun a => by rw [Complex.norm_real, Real.norm_eq_abs, word_abs])
  · apply sum_congr rfl
    intro r _
    have zero : x 0 = 0 := supp 0 (fun h => shell_ne_zero h rfl)
    have eqn : (walshBias (2*n) (shorOrderLaw (2*n) r) S : ℂ) =
        ∑ u ∈ shellIndices n v, shellEntry n g r u * x u := by
      rw [bias_fourier, grid_sum]
      simp_rw [factor_fourier]
      rw [restrict (fun u => shellEntry n g r u * x u) (fun u hu => by rw [supp u hu, mul_zero])]
      simp only [shellEntry, sum_mul, sum_filter]
      rw [sum_comm]
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
      rw [← sum_range_add_sum_Ico _ (Nat.one_le_two_pow (n := 2*n)), sum_range_one]
      change lowBeta n g _ * x (0:ℕ) * _ + _ = _
      simp only [Nat.cast_zero, zero, mul_zero, zero_mul, zero_add]
      exact sum_congr rfl fun d _ => by ring
    rw [← eqn, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ## Folded mass and column estimates -/

-- At each nonzero frequency the two divisor counts enter with weights summing to one.
private theorem sharp_divisor_column {m d : ℕ} (R : Finset ℕ) (hd : d ∈ Ico 1 (2^m)) :
    ∑ r ∈ R, shorFourierCoeff m r d ≤ maxDivisorCount (2^m) := by
  have hd' := mem_Ico.mp hd
  let Q := 2^m
  have hq : (0:ℝ) < Q := by dsimp [Q]; positivity
  let w := (d:ℝ)/Q
  have hw : w ≤ 1 := (div_le_one hq).mpr (by exact_mod_cast hd'.2.le)
  have hw' : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) hq.le
  have splitC (r : ℕ) : shorFourierCoeff m r d =
      (1-w)*(if r ∣ d then 1 else 0) + w*(if r ∣ Q-d then 1 else 0) := by
    simp only [shorFourierCoeff, ZMod.val_natCast_of_lt hd'.2, Nat.cast_sub hd'.2.le]
    dsimp [w,Q]
    push_cast
    split_ifs <;> field_simp <;> ring
  simp_rw [splitC]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have a := mul_le_mul_of_nonneg_left (divisor_column R hd) (sub_nonneg.mpr hw)
  have b := mul_le_mul_of_nonneg_left (divisor_column R (d := Q-d) (Q := Q)
    (mem_Ico.mpr ⟨by dsimp [Q]; omega, by dsimp [Q]; omega⟩)) hw'
  exact (add_le_add a b).trans_eq (by dsimp [Q]; ring)

private theorem shifted_range_sum {M : ℕ} [NeZero M] {A : Type*} [AddCommMonoid A]
    (F : ℕ → A) (t : ℕ) :
    ∑ j ∈ range M, F ((t+j)%M) = ∑ j ∈ range M, F j := by
  have h := Equiv.sum_comp (Equiv.addLeft (t : ZMod M)) (fun z => F z.val)
  rw [grid_sum, grid_sum (fun z : ZMod M => F z.val)] at h
  change (∑ j ∈ range M, F (((t:ZMod M)+j).val)) = _ at h
  simpa only [← Nat.cast_add, ZMod.val_natCast] using
    h.trans (sum_congr rfl fun j hj => congrArg F (ZMod.val_natCast_of_lt (mem_range.mp hj)))

private theorem fiber_count {M r : ℕ} (hp : 0 < r) (hl : M ≤ 2*r) (hu : r ≤ M)
    (hc : M.Coprime r) (x u : ℕ) :
    let s := ∑ j ∈ range M, if (x+u+j*M)%(M*M) ≡ x [MOD r] then (1:ℝ) else 0
    1 ≤ s ∧ s ≤ 2 := by
  have : NeZero r := ⟨hp.ne'⟩
  have : NeZero M := ⟨(hp.trans_le hu).ne'⟩
  let a := (x+u)%M
  let T := (range M).filter (fun k : ℕ => (a : ZMod r) + (M:ZMod r)*k = x)
  have hterm (j : ℕ) : (x+u+j*M)%(M*M) = a+M*(((x+u)/M+j)%M) := by
    rw [Nat.mod_mul, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (NeZero.pos M)]
  have hsum : (∑ j ∈ range M, if (x+u+j*M)%(M*M) ≡ x [MOD r] then (1:ℝ) else 0) =
      (T.card : ℝ) := by
    simp_rw [hterm, ← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul]
    rw [shifted_range_sum (fun k : ℕ => if (a:ZMod r)+(M:ZMod r)*k=x then (1:ℝ) else 0), ← sum_filter]
    simp [T]
  dsimp only
  rw [hsum]
  constructor
  · obtain ⟨w, hw⟩ := ((ZMod.isUnit_iff_coprime M r).mpr hc).exists_left_inv
    let k := w*((x:ZMod r)-a)
    have hk : k.val ∈ T := by
      refine mem_filter.mpr ⟨mem_range.mpr ((ZMod.val_lt k).trans_le hu), ?_⟩
      rw [ZMod.natCast_zmod_val]
      dsimp [k]
      rw [← mul_assoc, mul_comm (M:ZMod r), hw, one_mul]
      ring
    exact_mod_cast card_pos.mpr ⟨_, hk⟩
  · have h : T.card ≤ 2 := residue_row hp hl hc (a:ZMod r) (x:ZMod r)
    exact_mod_cast h

-- Count work-label returns before summing the two ramps. For each starting point
-- the allowed shifts run through a complete low residue class once or twice.
private theorem fiber_mass {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) (u : ZMod (2^n)) :
    let mass := ∑ j ∈ range (2^n), shorFourierCoeff (2*n) r (u.val+j*2^n : ℕ)
    1 ≤ mass ∧ mass ≤ 2 := by
  let M := 2^n
  let Q := 2^(2*n)
  let A (x d : ℕ) : ℝ := if (x+d)%Q ≡ x [MOD r] then 1 else 0
  have hQ : 0 < (Q:ℝ) := by dsimp [Q]; positivity
  have count {d : ℕ} (hd : d < Q) :
      shorFourierCoeff (2*n) r d = (∑ x ∈ range Q, A x d) / Q := by
    have h := congrArg (Nat.cast (R := ℝ)) (work_label_cyclic_count (generator r) hd.le)
    simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, apply_ite Nat.cast, Nat.cast_one,
      Nat.cast_zero, pow_eq_pow_iff_modEq, ← orderOf_dvd_iff_pow_eq_one, generator_order] at h
    change _ = (∑ x ∈ range Q, if (x+d)%Q ≡ x [MOD r] then (1:ℝ) else 0) / Q
    rw [h, shorFourierCoeff, ZMod.val_natCast_of_lt hd]
    dsimp [Q]
    push_cast
    split_ifs <;> ring
  have hm : (∑ j ∈ range M, shorFourierCoeff (2*n) r (u.val+j*M : ℕ)) =
      (∑ x ∈ range Q, ∑ j ∈ range M, A x (u.val+j*M))/Q := by
    rw [sum_congr rfl (fun j hj => count ((blocks_lt (ZMod.val_lt u) (mem_range.mp hj)).trans_eq
      (square_grid n).symm)), ← sum_div, sum_comm]
  obtain ⟨hp,hl,hu,hc⟩ := window hn hr
  have bound (x : ℕ) : 1 ≤ ∑ j ∈ range M, A x (u.val+j*M) ∧
      ∑ j ∈ range M, A x (u.val+j*M) ≤ 2 := by
    simpa only [A, Q, square_grid, ← add_assoc] using fiber_count hp hl hu hc x u.val
  change 1 ≤ _ ∧ _ ≤ 2
  rw [hm, le_div_iff₀ hQ, div_le_iff₀ hQ]
  constructor
  · simpa using sum_le_sum (s := range Q) (fun x _ => (bound x).1)
  · simpa [mul_comm] using sum_le_sum (s := range Q) (fun x _ => (bound x).2)

private noncomputable def weight (n r : ℕ) (u : ZMod (2^n)) (j : ℕ) : ℝ :=
  shorFourierCoeff (2*n) r (u.val+j*2^n : ℕ)

private noncomputable def sample (n : ℕ) (g : ZMod (2^n) → ℂ) (u : ZMod (2^n)) (j : ℕ) : ℂ :=
  lowBeta n g (((u.val+j*2^n : ℕ) : ℝ) / 2^(2*n))

private theorem entry_grid {n : ℕ} (g : ZMod (2^n) → ℂ) (r : ℕ) {u : ZMod (2^n)} (hu : u ≠ 0) :
    shellEntry n g r u = ∑ j ∈ range (2^n), (weight n r u j : ℂ) * sample n g u j :=
  fiber_grid _ _ hu

private theorem weight_column {n j : ℕ} (hj : j < 2^n) {u : ZMod (2^n)} (hu : u ≠ 0) :
    ∑ r ∈ oddOrders n, weight n r u j ≤ maxDivisorCount (2^(2*n)) := by
  have hp : 0 < u.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero u).mp hu)
  exact sharp_divisor_column _ (mem_Ico.mpr ⟨by omega,
    (blocks_lt (ZMod.val_lt u) hj).trans_eq (square_grid n).symm⟩)

private theorem sample_shift (n : ℕ) (g : ZMod (2^n) → ℂ) (u : ZMod (2^n)) (j : ℕ) :
    sample n g u j = lift (2^n) (fun a => g a) (j+(u.val:ℝ)/(2^n:ℕ)) := by
  rw [sample, ← beta_lift]
  congr 1
  rw [two_mul, pow_add]
  push_cast
  field_simp
  ring

private theorem sample_parseval (n : ℕ) (g : ZMod (2^n) → ℂ) (u : ZMod (2^n)) :
    ∑ j ∈ range (2^n), ‖sample n g u j‖^2 =
      (2^n : ℝ)⁻¹ * ∑ a : ZMod (2^n), ‖g a‖^2 := by
  let M := 2^n
  let z := Complex.exp (2*Real.pi*Complex.I/M)
  let t := (u.val:ℝ)/M
  let c (a : ℕ) := g a * ReadoutLowerBounds.phase (-t*a/M)
  have h (j : ℕ) : sample n g u j = (∑ a ∈ range M, c a*(z⁻¹^j)^a)/M := by
    rw [sample_shift, lift]
    apply congrArg (· / (M:ℂ))
    apply sum_congr rfl
    intro a _
    have tone : (z⁻¹^j)^a = ReadoutLowerBounds.phase (-(j:ℝ)*a/M) := by
      dsimp [z,ReadoutLowerBounds.phase]
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [tone, show -((j:ℝ)+t)*a/M = -t*a/M + (-(j:ℝ)*a/M) by ring,
      phase_add]
    simp only [c, mul_assoc]
  have parse := OddCycle.discrete_parseval (Complex.isPrimitiveRoot_exp M (Nat.two_pow_pos n).ne').inv
    (Nat.two_pow_pos n) c
  have cn (a : ℕ) : ‖c a‖ = ‖g a‖ := by
    simp only [c, norm_mul, phase_norm, mul_one]
  simp_rw [cn] at parse
  simp_rw [h, norm_div, Complex.norm_natCast, div_pow]
  rw [← sum_div, grid_sum, ← div_eq_inv_mul]
  rw [show (2:ℝ)^n = (M:ℝ) by simp [M]]
  rw [sq, ← div_div]
  rw [show (∑ j ∈ range M, ‖∑ a ∈ range M, c a * (z⁻¹ ^ j) ^ a‖ ^ 2) / M =
    ∑ a ∈ range M, ‖g a‖^2 from parse]

private theorem entry_norm {n r : ℕ} (g : ZMod (2^n) → ℂ) {u : ZMod (2^n)} (hu : u ≠ 0) :
    ‖shellEntry n g r u‖ ≤ ∑ j ∈ range (2^n), weight n r u j * ‖sample n g u j‖ := by
  rw [entry_grid _ _ hu]
  exact (norm_sum_le ..).trans_eq (sum_congr rfl fun j _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weight n r u j from coeff_nonneg ..)])

/-- The squared norm of each nonzero column is at most twice the maximal divisor
count times the mean square of the low word. -/
theorem shell_column_l2_le_two_maxDivisorCount {n : ℕ} (hn : 2 ≤ n)
    (g : ZMod (2^n) → ℂ) {u : ZMod (2^n)} (hu : u ≠ 0) :
    ∑ r ∈ oddOrders n, ‖shellEntry n g r u‖^2 ≤
      2 * (maxDivisorCount (2^(2*n)) : ℝ) * ((2^n : ℝ)⁻¹ * ∑ a, ‖g a‖^2) := by
  let J := range (2^n)
  let B (j : ℕ) := ‖sample n g u j‖
  have row (r : ℕ) (hr : r ∈ oddOrders n) : ‖shellEntry n g r u‖^2 ≤
      2 * ∑ j ∈ J, weight n r u j * B j ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (entry_norm g hu) 2).trans ?_
    exact (weighted_sq J (weight n r u) B (fun _ _ => coeff_nonneg ..)).trans
      (mul_le_mul_of_nonneg_right (fiber_mass hn hr u).2
        (sum_nonneg fun j _ => mul_nonneg (coeff_nonneg ..) (sq_nonneg _)))
  refine (sum_le_sum row).trans ?_
  rw [← mul_sum, sum_comm, ← sample_parseval n g u, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  exact sum_le_sum fun j hj => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (weight_column (mem_range.mp hj) hu) (sq_nonneg _)

private theorem schur {ι κ : Type*} (R : Finset ι) (U : Finset κ)
    (a : ι → κ → ℂ) (x : κ → ℂ) {B C : ℝ} (hB : 0 ≤ B)
    (hr : ∀ r ∈ R, ∑ u ∈ U, ‖a r u‖ ≤ B) (hc : ∀ u ∈ U, ∑ r ∈ R, ‖a r u‖ ≤ C)
    (hx : ∑ u ∈ U, ‖x u‖^2 = 1) :
    ∑ r ∈ R, ‖∑ u ∈ U, a r u * x u‖^2 ≤ B*C := by
  have row (r : ι) (h : r ∈ R) : ‖∑ u ∈ U, a r u*x u‖^2 ≤
      B*∑ u ∈ U, ‖a r u‖*‖x u‖^2 := by
    have tri := norm_sum_le U (fun u => a r u*x u)
    simp only [norm_mul] at tri
    exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans
      ((weighted_sq U (fun u => ‖a r u‖) (fun u => ‖x u‖) (fun _ _ => norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hr r h) (by positivity)))
  refine (sum_le_sum row).trans ?_
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ hB
  calc
    _ ≤ ∑ u ∈ U, C*‖x u‖^2 := sum_le_sum fun u h => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hc u h) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, hx, mul_one]

private theorem cell_weight {n v r j : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) (hj : j < 2^n) :
    ∑ u ∈ shellIndices n v, weight n r u j ≤ 4 := by
  let M := 2^n
  obtain ⟨hp,hl,_,_⟩ := window hn hr
  let c (u : ZMod M) := cutCoeff (2*n) r (u.val+j*M : ℕ)
  have he (u : ZMod M) (hu : u ∈ shellIndices n v) : weight n r u j = c u := by
    have h : 0 < u.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero u).mp (shell_ne_zero hu))
    have hlt := (blocks_lt (ZMod.val_lt u) hj).trans_eq (square_grid n).symm
    have hne : ((u.val+j*M : ℕ) : ZMod (2^(2*n))) ≠ 0 := by
      intro hz
      have hh := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hh
      omega
    exact (ite_eq_right hne).symm
  rw [sum_congr rfl he]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => cut_nonneg ..)).trans ?_
  rw [grid_sum]
  have H := cut_line (m := 2*n) (D := 1) (v := j*M) hp hl (Nat.coprime_one_left r)
    (fun k hk => by rw [one_mul, add_comm]; exact (blocks_lt hk hj).trans_eq (square_grid n).symm)
  refine le_trans (le_of_eq (sum_congr rfl (fun k hk => ?_))) H
  rw [ZMod.val_natCast_of_lt (mem_range.mp hk), one_mul, add_comm (j*M)]

/-- Schur's test and dyadic Fourier interpolation bound the squared shell
operator norm by the squared Fourier ℓ¹ norm of the low word. -/
theorem shell_schur_l1_upper {n v : ℕ} (hn : 2 ≤ n) (_hv : v < n)
    (g x : ZMod (2^n) → ℂ) (hx : ∑ u ∈ shellIndices n v, ‖x u‖^2 = 1) :
    shellEnergy n v g x ≤ 4 * (maxDivisorCount (2^(2*n)) : ℝ) * ((n:ℝ)+3)^2 *
      (∑ k, ‖fourierCoeff n g k‖)^2 := by
  let M := 2^n
  let b (j : ℕ) := fourierCellSup n g j
  let U := shellIndices n v
  let D : ℝ := maxDivisorCount (2^(2*n))
  let L := ∑ j ∈ range M, b j
  have hL : 0 ≤ L := sum_nonneg fun _ _ => cell_nonneg ..
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have major (r : ℕ) (u : ZMod M) (hu : u ∈ U) :
      ‖shellEntry n g r u‖ ≤ ∑ j ∈ range M, weight n r u j*b j := by
    refine (entry_norm g (shell_ne_zero hu)).trans (sum_le_sum fun j hj => ?_)
    apply mul_le_mul_of_nonneg_left _ (coeff_nonneg ..)
    rw [sample_shift]
    have h := cell_mem_bound g (j : ZMod M) (x := (u.val:ℝ)/M)
      ⟨by positivity, (div_le_one (by dsimp [M]; positivity)).mpr (by exact_mod_cast (ZMod.val_lt u).le)⟩
    simpa only [shiftedFourierCoeff, ZMod.val_natCast_of_lt (mem_range.mp hj)] using h
  have bound {ι : Type} (s : Finset ι) (f : ι → ℝ) (w : ι → ℕ → ℝ) (C : ℝ)
      (hf : ∀ i ∈ s, f i ≤ ∑ j ∈ range M, w i j*b j)
      (hw : ∀ j < M, ∑ i ∈ s, w i j ≤ C) : ∑ i ∈ s, f i ≤ C*L := by
    refine (sum_le_sum hf).trans ?_
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hw j (mem_range.mp hj)) (cell_nonneg ..)
  have hs := schur (oddOrders n) U (shellEntry n g) x (B := 4*L) (C := D*L) (by positivity)
    (fun r hr => bound U _ (weight n r) 4 (major r) (fun _ hj => cell_weight hn hr hj))
    (fun u hu => bound _ _ (fun r => weight n r u) D (fun r _ => major r u hu)
      (fun _ hj => weight_column hj (shell_ne_zero hu))) hx
  have hi := walsh_dirichlet_shift_lp_bound n g (p := 1) le_rfl
  simp only [one_div_one, Real.rpow_one] at hi
  rw [grid_sum (fourierCellSup n g)] at hi
  calc
    _ ≤ (4*L)*(D*L) := hs
    _ = 4*D*L^2 := by ring
    _ ≤ 4*D*(((n:ℝ)+3)*(∑ k, ‖fourierCoeff n g k‖))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hi 2) (by positivity)
    _ = _ := by ring

/-! ## The spatial spike and the order Gram matrix -/

private theorem shell_card {n v : ℕ} (hv : v < n) :
    (shellIndices n v).card * (2*2^v) = 2^n := by
  let s := 2^v
  let P := 2^(v+1)
  let K := 2^(n-(v+1))
  have hP : P = 2*s := by simp [P,s,pow_succ,mul_comm]
  have hs : s < P := by rw [hP]; have := Nat.two_pow_pos v; dsimp [s]; omega
  have hg : K*P = 2^n := by dsimp [K,P]; rw [← pow_add, Nat.sub_add_cancel (by omega : v+1 ≤ n)]
  have hlt {j : ℕ} (hj : j < K) : s+j*P < 2^n := by
    have hh := Nat.mul_le_mul_right P (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul, hg] at hh
    omega
  have card : (shellIndices n v).card = (range K).card := by
    apply card_nbij' (fun u => u.val/P) (fun j => ((s+j*P:ℕ) : ZMod (2^n)))
    · intro u _
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ((ZMod.val_lt u).trans_eq hg.symm))
    · intro j hj
      have hh := hlt (mem_range.mp hj)
      exact mem_filter.mpr ⟨mem_univ _, by rw [ZMod.val_natCast_of_lt hh]; exact
        (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt hs)⟩
    · intro u hu
      have h : u.val % P = s := (mem_filter.mp hu).2
      change ((s+u.val/P*P:ℕ) : ZMod (2^n)) = u
      rw [← h, mul_comm (u.val/P), Nat.mod_add_div, ZMod.natCast_zmod_val]
    · intro j hj
      change ((s+j*P:ℕ) : ZMod (2^n)).val/P = j
      rw [ZMod.val_natCast_of_lt (hlt (mem_range.mp hj)), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hs, zero_add]
  rwa [card, card_range, ← hP]

private theorem orders_card {n : ℕ} (hn : 2 ≤ n) : (oddOrders n).card * 4 = 2^n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [window_card,pow_add]

private theorem beta_spike (n : ℕ) (z : ℝ) :
    lowBeta n (lowSpike n) z = ((Real.sqrt (2^n))⁻¹ : ℝ) := by
  rw [lowBeta, sum_eq_single 0]
  · simp only [lowSpike, Nat.cast_zero, ite_true, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.ofReal_inv]
    have hs := congrArg Complex.ofReal (Real.sq_sqrt (show (0:ℝ) ≤ 2^n by positivity))
    push_cast at hs
    rw [← hs]
    have hn : (Real.sqrt (2^n) : ℂ) ≠ 0 := by norm_cast; positivity
    field_simp
  · intro a ha hne
    have hv := ZMod.val_natCast_of_lt (mem_range.mp ha)
    have h : (a:ZMod (2^n)) ≠ 0 := fun he => hne (by simpa [he] using hv.symm)
    simp [lowSpike, h]
  · simp

/-- On every shell the spike has squared norm between the two stated multiples
of the shell size. The lower bound uses the normalized constant vector. -/
theorem spike_shell_bounds {n v : ℕ} (hn : 2 ≤ n) (hv : v < n) :
    let U := shellIndices n v
    let x₀ := fun _ : ZMod (2^n) => ((Real.sqrt U.card)⁻¹ : ℂ)
    (∑ u ∈ U, ‖x₀ u‖^2 = 1) ∧
      (2:ℝ)^n/(8*2^v) ≤ shellEnergy n v (lowSpike n) x₀ ∧
      ∀ x : ZMod (2^n) → ℂ, (∑ u ∈ U, ‖x u‖^2 = 1) →
        shellEnergy n v (lowSpike n) x ≤ (2:ℝ)^n/(2*2^v) := by
  intro U x₀
  let M : ℝ := 2^n
  let k : ℝ := U.card
  let N : ℝ := (oddOrders n).card
  let s : ℝ := 2^v
  have hM : 0 < M := by dsimp [M]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hk : k*(2*s) = M := by dsimp [k,U,s,M]; exact_mod_cast shell_card hv
  have hN : N*4 = M := by dsimp [N,M]; exact_mod_cast orders_card hn
  have hkp : 0 < k := pos_of_mul_pos_left (hk.trans_gt hM) (by positivity)
  let c := (Real.sqrt M)⁻¹
  let t := (Real.sqrt k)⁻¹
  have cp : 0 ≤ c := by dsimp [c]; positivity
  have tp : 0 ≤ t := by dsimp [t]; positivity
  have cs : c^2 = M⁻¹ := by rw [inv_pow, Real.sq_sqrt hM.le]
  have ts : t^2 = k⁻¹ := by rw [inv_pow, Real.sq_sqrt hkp.le]
  let A (r : ℕ) (u : ZMod (2^n)) := (∑ j ∈ range (2^n), weight n r u j)*c
  have entry (r : ℕ) (u : ZMod (2^n)) (hu : u ∈ U) : shellEntry n (lowSpike n) r u = A r u := by
    rw [entry_grid _ _ (shell_ne_zero hu)]
    simp only [sample, beta_spike, A, Complex.ofReal_mul, Complex.ofReal_sum, sum_mul, c, M]
  have hb (r : ℕ) (hr : r ∈ oddOrders n) (u : ZMod (2^n)) :
      c ≤ A r u ∧ A r u ≤ 2*c := by
    obtain ⟨h₁,h₂⟩ := fiber_mass hn hr u
    exact ⟨(one_mul c).symm.le.trans (mul_le_mul_of_nonneg_right h₁ cp),
      mul_le_mul_of_nonneg_right h₂ cp⟩
  have re : ∀ u, x₀ u = (t:ℂ) := fun _ => (Complex.ofReal_inv _).symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg tp, sum_const, nsmul_eq_mul]
    change k*t^2 = 1
    rw [ts, mul_inv_cancel₀ hkp.ne']
  · have row (r : ℕ) (hr : r ∈ oddOrders n) :
        (k*c*t)^2 ≤ ‖∑ u ∈ U, shellEntry n (lowSpike n) r u*x₀ u‖^2 := by
      rw [sum_congr rfl (fun u hu => by rw [entry r u hu, re u, ← Complex.ofReal_mul]),
        ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      apply pow_le_pow_left₀ (by positivity)
      have h := sum_le_sum (s := U) (fun u _ => mul_le_mul_of_nonneg_right (hb r hr u).1 tp)
      simpa only [sum_const, nsmul_eq_mul, mul_assoc, k] using h
    have h := sum_le_sum row
    simp only [sum_const, nsmul_eq_mul] at h
    refine le_trans (le_of_eq ?_) h
    change M/(8*s) = N*(k*c*t)^2
    rw [mul_pow, mul_pow, cs, ts]
    field_simp
    linear_combination -(M*hk + 2*s*k*hN)
  · intro x hx
    have normA (r : ℕ) (hr : r ∈ oddOrders n) (u : ZMod (2^n)) (hu : u ∈ U) :
        ‖shellEntry n (lowSpike n) r u‖ ≤ 2*c := by
      rw [entry r u hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cp.trans (hb r hr u).1)]
      exact (hb r hr u).2
    have h := schur (oddOrders n) U (shellEntry n (lowSpike n)) x (B := k*(2*c)) (C := N*(2*c))
      (by positivity)
      (fun r hr => (sum_le_sum (fun u hu => normA r hr u hu)).trans_eq (by simp [k]))
      (fun u hu => (sum_le_sum (fun r hr => normA r hr u hu)).trans_eq (by simp [N])) hx
    refine h.trans_eq ?_
    change k*(2*c)*(N*(2*c)) = M/(2*s)
    rw [show k*(2*c)*(N*(2*c)) = k*(N*4)*c^2 by ring, cs, hN]
    field_simp
    linear_combination hk

private theorem law_inner (m r t : ℕ) :
    (∑ y : ZMod (2^m), shorOrderLaw m r y.val * shorOrderLaw m t y.val) =
      (∑ d : ZMod (2^m), shorFourierCoeff m r (-d) * shorFourierCoeff m t d) / 2^m := by
  let Q := 2^m
  let p (r : ℕ) (y : ZMod Q) : ℂ := shorOrderLaw m r y.val
  have hc (d : ZMod Q) : coeff (p r) d = (shorFourierCoeff m r (-d):ℂ)/Q := by
    rw [coeff, ← char_sum]
    simp only [neg_mul, p, Q]
  have eqc : ∑ y, p r y * p t y =
      (∑ d : ZMod Q, (shorFourierCoeff m r (-d):ℂ) * (shorFourierCoeff m t d:ℂ))/Q := by
    conv_lhs => arg 2; ext y; rw [← inversion (p r) y]
    simp_rw [sum_mul, hc]
    rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro d _
    rw [← char_sum m t d, mul_sum, sum_div]
    exact sum_congr rfl fun y _ => by dsimp [p]; ring
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, p, Q, Nat.cast_pow, Nat.cast_ofNat] using eqc

private theorem total_mass {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) :
    ∑ d, shorFourierCoeff (2*n) r (-d) ≤ 2*(2:ℝ)^n := by
  rw [← Equiv.neg_apply, Equiv.sum_comp, grid_sum, ← congrArg range (square_grid n).symm, sum_blocks]
  have h := sum_le_sum (s := range (2^n)) (fun a ha => (fiber_mass hn hr (a:ZMod (2^n))).2)
  simp only [sum_const, nsmul_eq_mul, card_range, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [mul_comm (2:ℝ)]
  refine le_trans (le_of_eq (sum_congr rfl (fun a ha => ?_))) h
  rw [ZMod.val_natCast_of_lt (mem_range.mp ha)]

/-- The spatial order Gram matrix has row sums at most three times the maximal
divisor count, including its zero Fourier mode. -/
theorem spatial_order_gram_row_sum_le {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) :
    ∑ t ∈ oddOrders n, (2:ℝ)^n * ∑ y : ZMod (2^(2*n)),
      shorOrderLaw (2*n) r y.val * shorOrderLaw (2*n) t y.val ≤
        3 * (maxDivisorCount (2^(2*n)) : ℝ) := by
  let m := 2*n
  let M : ℝ := 2^n
  let D : ℝ := maxDivisorCount (2^m)
  let R := oddOrders n
  let c := shorFourierCoeff m
  have hD : 1 ≤ D := by
    have hd : 1 ∈ Ico 1 (2^m) := mem_Ico.mpr ⟨le_rfl, Nat.one_lt_two_pow (by dsimp [m]; omega)⟩
    have hh := le_sup (f := fun d : ℕ => d.divisors.card) hd
    simpa [D, maxDivisorCount] using (Nat.cast_le (α := ℝ)).mpr hh
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : (R.card:ℝ)*4 = M := by dsimp [R,M]; exact_mod_cast orders_card hn
  have zero (t : ℕ) : c t 0 = 1 := by simp [c, shorFourierCoeff]
  have col (d : ZMod (2^m)) (hd : d ≠ 0) : ∑ t ∈ R, c t d ≤ D := by
    have h := sharp_divisor_column (m := m) R (d := d.val) (mem_Ico.mpr
      ⟨Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero d).mp hd), ZMod.val_lt d⟩)
    simpa only [ZMod.natCast_zmod_val] using h
  have all := total_mass hn hr
  have tail : (∑ d ∈ univ.erase 0, c r (-d)) ≤ 2*M :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => coeff_nonneg ..)).trans all
  have mass : ∑ d : ZMod (2^m), c r (-d)*(∑ t ∈ R, c t d) ≤ 3*D*M := by
    rw [← add_sum_erase _ _ (mem_univ 0), neg_zero, zero, one_mul]
    simp_rw [zero]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have h := sum_le_sum (s := univ.erase (0 : ZMod (2^m))) (fun d hd =>
      mul_le_mul_of_nonneg_left (col d (mem_erase.mp hd).1) (coeff_nonneg m r (-d)))
    rw [← sum_mul] at h
    have hh := h.trans (mul_le_mul_of_nonneg_right tail (by dsimp [D]; positivity))
    nlinarith only [hh, hN, mul_le_mul_of_nonneg_right hD hM.le, Nat.cast_nonneg (α := ℝ) R.card]
  simp_rw [law_inner, ← mul_div_assoc]
  rw [← sum_div, ← mul_sum, sum_comm]
  simp_rw [← mul_sum]
  change M * _ / (2:ℝ)^m ≤ 3*D
  rw [show (2:ℝ)^m = M*M by dsimp [m,M]; rw [two_mul,pow_add],
    div_le_iff₀ (mul_pos hM hM)]
  exact (mul_le_mul_of_nonneg_left mass hM.le).trans_eq (by ring)

/-! ## Signed lifts and the constant low word -/

private def lifts (n r : ℕ) := (Ico 1 (2*2^n)).filter fun h => r*h < 2^(2*n)

private noncomputable def tent (n r h : ℕ) : ℝ := 1 - (r*h:ℕ)/(2:ℝ)^(2*n)

private theorem ramp_sum {A : Type*} [AddCommMonoid A] {n r : ℕ} (hn : 2 ≤ n)
    (hr : r ∈ oddOrders n) (F : ℕ → A) :
    (∑ d ∈ Ico 1 (2^(2*n)), if r ∣ d then F d else 0) =
      ∑ h ∈ lifts n r, F (r*h) := by
  obtain ⟨hp,hl,_,_⟩ := window hn hr
  rw [← sum_filter]
  symm
  apply sum_nbij' (r * ·) (· / r)
  · intro h hh
    obtain ⟨hh, hq⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hp (mem_Ico.mp hh).1, hq⟩, dvd_mul_right ..⟩
  · intro d hd
    obtain ⟨hh, hd⟩ := mem_filter.mp hd
    obtain ⟨_, rfl⟩ := hd
    obtain ⟨hd,hq⟩ := mem_Ico.mp hh
    rw [Nat.mul_div_cancel_left _ hp]
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pos_of_mul_pos_left hd, ?_⟩, hq⟩
    rw [square_grid] at hq
    exact Nat.lt_of_mul_lt_mul_left (hq.trans_le (by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_right (2^n) hl))
  · intro h _
    exact Nat.mul_div_cancel_left _ hp
  · intro d hd
    exact Nat.mul_div_cancel' (mem_filter.mp hd).2
  · intro _ _
    rfl

private theorem reflect_Ico {A : Type*} [AddCommMonoid A] (Q : ℕ) (F : ℕ → A) :
    ∑ d ∈ Ico 1 Q, F (Q-d) = ∑ d ∈ Ico 1 Q, F d := by
  apply sum_nbij' (Q - ·) (Q - ·)
  all_goals intro d hd; obtain ⟨h₁,h₂⟩ := mem_Ico.mp hd
  all_goals first | exact mem_Ico.mpr ⟨by omega, by omega⟩ | exact Nat.sub_sub_self h₂.le | rfl

private theorem signed_sum {A : Type*} [AddCommGroup A] [Module ℝ A] {n r : ℕ}
    (hn : 2 ≤ n) (hr : r ∈ oddOrders n) (F : ℕ → A) :
    ∑ d ∈ Ico (1:ℕ) (2^(2*n)), shorFourierCoeff (2*n) r d • F d =
      ∑ h ∈ lifts n r, tent n r h • (F (r*h) + F (2^(2*n)-r*h)) := by
  let Q := 2^(2*n)
  let B (d : ℕ) := 1-(d:ℝ)/Q
  let P (d : ℕ) := if r ∣ d then B d • F d else 0
  let N (d : ℕ) := if r ∣ d then B d • F (Q-d) else 0
  have he (d : ℕ) (hd : d ∈ Ico 1 Q) :
      shorFourierCoeff (2*n) r d • F d = P d + N (Q-d) := by
    have hh := (mem_Ico.mp hd).2.le
    have hQ : (Q:ℝ) ≠ 0 := by dsimp [Q]; positivity
    rw [shorFourierCoeff, ZMod.val_natCast_of_lt (mem_Ico.mp hd).2, add_smul]
    simp only [P,N,B,Nat.sub_sub_self hh,Nat.cast_sub hh]
    rw [Nat.cast_sub (show d ≤ 2^(2*n) from hh), show (2:ℝ)^(2*n) = Q by simp [Q]]
    change (if r ∣ d then ((Q:ℝ)-d)/Q else 0) • F d +
      (if r ∣ Q-d then (d:ℝ)/Q else 0) • F d = _
    rw [show 1-(d:ℝ)/Q = (Q-d)/Q by field_simp,
      show 1-((Q:ℝ)-d)/Q = d/Q by field_simp; ring]
    split_ifs <;> simp only [zero_smul]
  rw [sum_congr rfl he, sum_add_distrib, reflect_Ico]
  change (∑ d ∈ Ico 1 _, if r ∣ d then B d • F d else 0) +
    (∑ d ∈ Ico 1 _, if r ∣ d then B d • F (Q-d) else 0) = _
  rw [ramp_sum hn hr, ramp_sum hn hr, ← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  simp only [smul_add, tent,B,Q,Nat.cast_pow,Nat.cast_ofNat]

private theorem signed_entry {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (g : ZMod (2^n) → ℂ) (u : ZMod (2^n)) :
    let F (d : ℕ) := if (d : ZMod (2^n)) = u then lowBeta n g (d/(2:ℝ)^(2*n)) else 0
    shellEntry n g r u = ∑ h ∈ lifts n r, (tent n r h : ℂ)*(F (r*h)+F (2^(2*n)-r*h)) := by
  intro F
  rw [shellEntry, sum_filter]
  refine Eq.trans ?_ (signed_sum hn hr F)
  exact sum_congr rfl fun d _ => by dsimp [F]; split <;> simp

private theorem neg_cast {n d : ℕ} (hd : d < 2^(2*n)) :
    ((2^(2*n)-d : ℕ) : ZMod (2^n)) = -(d:ZMod (2^n)) := by
  rw [Nat.cast_sub hd.le, square_grid, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub]

private theorem constant_beta (n : ℕ) (z : ℝ) :
    ‖lowBeta n (fun _ => 1) z‖ = ‖dirichletNorm (2^n) z‖ := by
  have he : lowBeta n (fun _ => 1) z = dirichletNorm (2^n) (-z) := by
    simp only [lowBeta, dirichletNorm, ← div_eq_inv_mul, one_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    apply sum_congr rfl
    intro a _
    congr 1
    push_cast
    ring
  rw [he]
  change ‖dirichletSum (2^n) (-z) / _‖ = ‖dirichletSum (2^n) z / _‖
  rw [norm_div, norm_div, dirichlet_neg]

private theorem reciprocal_envelope {M : ℕ} (hm : 0 < M) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ‖dirichletNorm M x‖ ≤ 1/(2*M*x*(1-x)) := by
  by_cases hh : x ≤ 1/2
  · refine (norm_dirichletNorm_le_left hm hx hh).trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  · refine (norm_dirichletNorm_le_right hm (le_of_not_ge hh) hx').trans
      (one_div_le_one_div_of_le (by positivity) ?_)
    simpa only [mul_right_comm (2*(M:ℝ)) x] using
      mul_le_of_le_one_right (show 0 ≤ 2*(M:ℝ)*(1-x) by positivity) hx'.le

private theorem tent_beta {n r h : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) (hh : h ∈ lifts n r) :
    let Q : ℕ := 2^(2*n)
    let W (d : ℕ) := tent n r h * ‖lowBeta n (fun _ => 1) (d / (Q:ℝ))‖
    W (r*h) ≤ 1/(h:ℝ) ∧ W (Q-r*h) ≤ 1/(h:ℝ) := by
  intro Q W
  let M := 2^n
  let z := (r*h:ℕ)/(Q:ℝ)
  obtain ⟨hp,hl,_,_⟩ := window hn hr
  obtain ⟨hi,hq⟩ := mem_filter.mp hh
  have hhp := (mem_Ico.mp hi).1
  have hpM : 0 < (M:ℝ) := by dsimp [M]; positivity
  have hpQ : 0 < (Q:ℝ) := by dsimp [Q]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hz' : z < 1 := (div_lt_one hpQ).mpr (by exact_mod_cast hq)
  have ht : tent n r h = 1-z := by simp [tent,z,Q]
  have comp : 1/(2*(M:ℝ)*z) ≤ 1/(h:ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hhp)
    dsimp [z]
    rw [← mul_div_assoc, le_div_iff₀ hpQ, show (Q:ℝ) = M*M by exact_mod_cast square_grid n,
      Nat.cast_mul]
    have h' : (M:ℝ) ≤ 2*r := by exact_mod_cast hl
    nlinarith only [mul_le_mul_of_nonneg_right h' (mul_nonneg hpM.le (Nat.cast_nonneg (α := ℝ) h))]
  have can : (1-z)*(1/(2*M*z*(1-z))) = 1/(2*M*z) := by field_simp [sub_ne_zero.mpr hz'.ne']
  constructor
  · dsimp only [W]
    rw [ht,constant_beta]
    exact (mul_le_mul_of_nonneg_left (reciprocal_envelope (Nat.two_pow_pos n) hz hz')
      (by linarith)).trans (can.le.trans comp)
  · dsimp only [W]
    rw [ht,constant_beta, Nat.cast_sub hq.le, show ((Q:ℝ)-(r*h:ℕ))/Q = 1-z by dsimp [z]; field_simp]
    have H := reciprocal_envelope (Nat.two_pow_pos n) (x := 1-z) (by linarith) (by linarith)
    rw [sub_sub_cancel, mul_right_comm (2*((2^n:ℕ):ℝ)) (1-z)] at H
    exact (mul_le_mul_of_nonneg_left H (by linarith)).trans (can.le.trans comp)

private theorem hit_valuation {n v r h : ℕ} (hv : v < n) (ho : Odd r)
    {u : ZMod (2^n)} (hu : u ∈ shellIndices n v)
    (hit : ((r*h:ℕ) : ZMod (2^n)) = u ∨ ((r*h:ℕ) : ZMod (2^n)) = -u) :
    ∃ j, Odd j ∧ h = 2^v*j := by
  let s := 2^v
  let P := 2^(v+1)
  let φ := ZMod.castHom (pow_dvd_pow 2 (show v+1 ≤ n by omega)) (ZMod P)
  have hP : P = 2*s := by simp [P,s,pow_succ,mul_comm]
  have hs : s < P := by have := Nat.two_pow_pos v; rw [hP]; dsimp [s]; omega
  have hus : φ u = s := by
    conv_lhs => arg 2; rw [← ZMod.natCast_zmod_val u]
    rw [map_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs]
    exact (mem_filter.mp hu).2
  have zero : (2:ZMod P)*s = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod P) (n := 2), ← Nat.cast_mul, ← hP, ZMod.natCast_self]
  have neg : -(s:ZMod P) = s := neg_eq_iff_add_eq_zero.mpr (by linear_combination zero)
  have hhit : ((r:ZMod P)*h) = s := by
    rcases hit with h | h <;> have he := congrArg φ h
    · simpa only [map_natCast, Nat.cast_mul, map_mul, hus] using he
    · simpa only [map_natCast, Nat.cast_mul, map_mul, map_neg, hus, neg] using he
  have hrs : (r:ZMod P)*s = s := by
    obtain ⟨a,ha⟩ := ho
    rw [ha]
    push_cast
    linear_combination (a:ZMod P)*zero
  have hcop : r.Coprime P := ((Nat.coprime_two_left.mpr ho).pow_left _).symm
  have he := ((ZMod.isUnit_iff_coprime r P).mpr hcop).mul_left_cancel (hhit.trans hrs.symm)
  have hmod := (ZMod.natCast_eq_natCast_iff' h s P).mp he
  rw [Nat.mod_eq_of_lt hs] at hmod
  refine ⟨2*(h/P)+1, ⟨_,rfl⟩, ?_⟩
  have hh := Nat.mod_add_div h P
  rw [hmod] at hh
  calc h = s+P*(h/P) := hh.symm
       _ = s*(2*(h/P)+1) := by generalize h/P = a; rw [hP]; ring

private def oddLifts (n : ℕ) := (Ico 1 (2*2^n)).filter Odd

private noncomputable def envelope (v j : ℕ) : ℝ := 1/((2:ℝ)^v*j)

private noncomputable def hitWeight (n v r j : ℕ) (u : ZMod (2^n)) : ℝ :=
  if ((r*(2^v*j):ℕ) : ZMod (2^n)) = u then envelope v j else 0

private theorem constant_entry {n v r : ℕ} (hn : 2 ≤ n) (hv : v < n) (hr : r ∈ oddOrders n)
    {u : ZMod (2^n)} (hu : u ∈ shellIndices n v) :
    ‖shellEntry n (fun _ => 1) r u‖ ≤
      ∑ j ∈ oddLifts n, (hitWeight n v r j u + hitWeight n v r j (-u)) := by
  let M := 2^n
  let s := 2^v
  let W (w : ZMod M) (h : ℕ) := if ((r*h:ℕ) : ZMod M) = w then 1/(h:ℝ) else 0
  have one (w : ZMod M) (hw : w = u ∨ w = -u) :
      ∑ h ∈ lifts n r, W w h ≤ ∑ j ∈ oddLifts n, hitWeight n v r j w := by
    dsimp only [W]
    rw [← sum_filter]
    let T := (lifts n r).filter fun h : ℕ => ((r*h:ℕ) : ZMod M) = w
    have rep {h : ℕ} (hh : h ∈ T) : Odd (h/s) ∧ s*(h/s) = h := by
      have eqn := (mem_filter.mp hh).2
      obtain ⟨j,hj,he⟩ := hit_valuation hv (mem_filter.mp hr).2 hu (hw.imp (eqn.trans ·) (eqn.trans ·))
      rw [he, Nat.mul_div_cancel_left _ (Nat.two_pow_pos v)]
      exact ⟨hj,rfl⟩
    apply sum_le_sum_of_injOn (fun h => h/s)
    · intro a ha b hb e
      exact (rep ha).2.symm.trans ((congrArg (s*·) e).trans (rep hb).2)
    · intro j hj
      obtain ⟨h,hh,rfl⟩ := mem_image.mp hj
      have hi := mem_Ico.mp (mem_filter.mp (mem_filter.mp hh).1).1
      have hjpos : 0 < h/s := by
        have hrep := (rep hh).2
        by_contra! hz
        simp [Nat.eq_zero_of_le_zero hz] at hrep
        omega
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hjpos, (Nat.div_le_self ..).trans_lt hi.2⟩, (rep hh).1⟩
    · intro h hh
      have eh := (rep hh).2
      have e : (2:ℝ)^v*(h/s:ℕ) = (h:ℝ) := by exact_mod_cast eh
      rw [hitWeight, show 2^v*(h/s) = h from eh, ite_eq_left (mem_filter.mp hh).2, envelope, e]
    · intro j _ _
      dsimp only [hitWeight,envelope]
      split <;> positivity
  rw [signed_entry hn hr]
  refine (norm_sum_le ..).trans ?_
  refine (sum_le_sum (g := fun h => W u h + W (-u) h) (fun h hh => ?_)).trans ?_
  · have hl := (mem_filter.mp hh).2
    have ht : 0 ≤ tent n r h := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by exact_mod_cast hl.le))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) ht).trans ?_
    dsimp only
    simp only [mul_add, neg_cast hl, neg_eq_iff_eq_neg]
    obtain ⟨a,b⟩ := tent_beta hn hr hh
    dsimp only [W]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at a b
    apply add_le_add
    · split <;> first | exact a | simp
    · split <;> first | exact b | simp
  · rw [sum_add_distrib, sum_add_distrib]
    exact add_le_add (one u (Or.inl rfl)) (one (-u) (Or.inr rfl))

private theorem hits_per_column {n v j : ℕ} (hn : 2 ≤ n) (hv : v < n) (hj : Odd j)
    (u : ZMod (2^n)) :
    ∑ r ∈ oddOrders n, hitWeight n v r j u ≤ (2:ℝ)^v * envelope v j := by
  let s := 2^v
  let H := 2^(n-v)
  have hg : s*H = 2^n := by dsimp [s,H]; rw [← pow_add, Nat.add_sub_of_le hv.le]
  let T := (oddOrders n).filter (fun r : ℕ => ((r*(s*j):ℕ):ZMod (2^n)) = u)
  have hc : T.card ≤ s := by
    refine (card_le_card_of_injOn (fun r => r/H) (t := range s) ?_ ?_).trans_eq (card_range _)
    · intro r hr
      have h := (window hn (mem_filter.mp hr).1).2.2.1
      have ho := (mem_filter.mp (mem_filter.mp hr).1).2
      have he : r ≠ 2^n := by
        rintro rfl
        obtain ⟨a,ha⟩ := ho
        have hp := pow_succ (2:ℕ) (n-1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hp
        omega
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (hg ▸ lt_of_le_of_ne h he))
    · intro a ha b hb he
      have hh := (ZMod.natCast_eq_natCast_iff ..).mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      rw [← hg, show a*(s*j) = s*(j*a) by ring, show b*(s*j) = s*(j*b) by ring] at hh
      have hm := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos v).ne' hh
      have e := (ZMod.natCast_eq_natCast_iff ..).mpr hm
      simp only [Nat.cast_mul] at e
      have unit := (ZMod.isUnit_iff_coprime j H).mpr ((Nat.coprime_two_left.mpr hj).pow_left _).symm
      have eqm := (ZMod.natCast_eq_natCast_iff' ..).mp (unit.mul_left_cancel e)
      exact (Nat.mod_add_div a H).symm.trans (by rw [eqm, show a/H = b/H from he, Nat.mod_add_div])
  simp only [hitWeight, ← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ 2^v by exact_mod_cast hc)
    (by dsimp [envelope]; positivity)

private theorem harmonic_lifts (n v : ℕ) :
    ∑ j ∈ oddLifts n, envelope v j ≤ ((n:ℝ)+2)/2^v := by
  have hh := harmonic_sum_le_one_add_log (2^(n+1)) Nat.one_le_two_pow
  have sub : oddLifts n ⊆ Ico 1 (2^(n+1)+1) := by
    intro j hj
    obtain ⟨a,b⟩ := mem_Ico.mp (mem_filter.mp hj).1
    exact mem_Ico.mpr ⟨a, by rw [pow_succ]; omega⟩
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => 1/(j:ℝ)) sub (fun _ _ _ => by positivity)).trans hh
  have hlog : Real.log (2:ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one] at h
  calc
    _ = (∑ j ∈ oddLifts n, 1/(j:ℝ))/2^v := by rw [sum_div]; exact sum_congr rfl fun _ _ => by unfold envelope; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_le_of_le_one_right (show 0 ≤ (n:ℝ)+1 by positivity) hlog]

/-- On shell `v` the constant low word has squared operator norm at most `4 (n+2)² / 2^v`. -/
theorem constant_shell_upper {n v : ℕ} (hn : 2 ≤ n) (hv : v < n) (x : ZMod (2^n) → ℂ)
    (hx : ∑ u ∈ shellIndices n v, ‖x u‖^2 = 1) :
    shellEnergy n v (fun _ => 1) x ≤ (4/(2:ℝ)^v)*((n:ℝ)+2)^2 := by
  let U := shellIndices n v
  let L := ∑ j ∈ oddLifts n, envelope v j
  let s : ℝ := 2^v
  have hL : 0 ≤ L := sum_nonneg fun _ _ => by unfold envelope; positivity
  have unit (r j : ℕ) (negate : Bool) :
      (∑ u ∈ U, hitWeight n v r j (if negate then -u else u)) ≤ envelope v j := by
    have pos (u : ZMod (2^n)) : 0 ≤ hitWeight n v r j u := by unfold hitWeight envelope; split <;> positivity
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pos _)).trans ?_
    cases negate
    · simp [hitWeight]
    · change (∑ u, hitWeight n v r j (-u)) ≤ _
      rw [← Equiv.neg_apply, Equiv.sum_comp]
      simp [hitWeight]
  have rows (r : ℕ) (hr : r ∈ oddOrders n) : ∑ u ∈ U, ‖shellEntry n (fun _ => 1) r u‖ ≤ 2*L := by
    refine (sum_le_sum fun u hu => constant_entry hn hv hr hu).trans ?_
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun j _ => by rw [sum_add_distrib,two_mul]; exact add_le_add (unit r j false) (unit r j true)
  have cols (u : ZMod (2^n)) (hu : u ∈ U) :
      ∑ r ∈ oddOrders n, ‖shellEntry n (fun _ => 1) r u‖ ≤ (2*s)*L := by
    refine (sum_le_sum fun r hr => constant_entry hn hv hr hu).trans ?_
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro j hj
    rw [sum_add_distrib, two_mul s, add_mul]
    exact add_le_add (hits_per_column hn hv (mem_filter.mp hj).2 u) (hits_per_column hn hv (mem_filter.mp hj).2 (-u))
  refine (schur _ U _ x (by positivity : 0 ≤ 2*L) rows cols hx).trans ?_
  have h := pow_le_pow_left₀ hL (harmonic_lifts n v) 2
  calc (2*L)*(2*s*L) = 4*s*L^2 := by ring
       _ ≤ 4*s*(((n:ℝ)+2)/s)^2 := mul_le_mul_of_nonneg_left h (by dsimp [s]; positivity)
       _ = _ := by dsimp [s]; field_simp

/-! ## Averaging over the low Walsh word -/

private theorem sinc_lower {r : ℕ} (hr : 0 < r) {t : ℝ} (ht : |t| ≤ 1/2) :
    2/Real.pi ≤ ‖dirichletNorm r (t/r)‖ := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  change _ ≤ ‖dirichletSum r (t/r) / (r:ℂ)‖
  rw [norm_div, Complex.norm_natCast]
  have normAbs : ‖dirichletSum r (t/r)‖ = ‖dirichletSum r (|t|/r)‖ := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_div, dirichlet_neg]
  rw [normAbs, le_div_iff₀ hp]
  by_cases hz : t = 0
  · simp [hz, dirichletSum]
    have hh := Real.sin_le (x := Real.pi/2) (by positivity)
    rw [Real.sin_pi_div_two] at hh
    exact mul_le_of_le_one_left hp.le ((div_le_one Real.pi_pos).mpr (by linarith))
  have h0 := abs_pos.mpr hz
  have H := grid_norm (N := r) (h := 0) (mem_range.mpr hr) (θ := |t|) ⟨h0,by linarith⟩
  simp only [Nat.cast_zero, zero_add] at H
  have hs := Real.mul_le_sin (mul_nonneg Real.pi_pos.le h0.le)
    (by nlinarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le] : Real.pi*|t| ≤ Real.pi/2)
  have arg : 0 < Real.pi*(|t|/r) := by positivity
  have hlt : |t|/(r:ℝ) < 1 := (div_lt_one hp).mpr (by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith)
  rw [H, le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi arg (mul_lt_of_lt_one_right Real.pi_pos hlt))]
  refine (mul_le_mul_of_nonneg_left (Real.sin_le arg.le) (by positivity : 0 ≤ 2/Real.pi*r)).trans ?_
  convert hs using 1
  field_simp

private theorem dirichlet_phase (r : ℕ) (t : ℝ) :
    dirichletNorm r t = (∑ a ∈ range r, ReadoutLowerBounds.phase (a*t))/(r:ℂ) := by
  unfold dirichletNorm
  congr 1
  apply sum_congr rfl
  intro a _
  unfold ReadoutLowerBounds.phase
  congr 1
  push_cast
  ring

private theorem phase_parseval {Q : ℕ} (hq : 0 < Q) (H : Finset ℕ) (hH : H ⊆ range Q)
    (w : ℕ → ℂ) :
    ∑ y ∈ range Q, ‖∑ h ∈ H, w h * ReadoutLowerBounds.phase (-(y:ℝ)*h/Q)‖^2 =
      Q * ∑ h ∈ H, ‖w h‖^2 := by
  let z := Complex.exp (2*Real.pi*Complex.I/Q)
  let c (h : ℕ) := if h ∈ H then w h else 0
  have he (y : ℕ) : ∑ h ∈ H, w h * ReadoutLowerBounds.phase (-(y:ℝ)*h/Q) =
      ∑ h ∈ range Q, c h*(z⁻¹^y)^h := by
    simp only [c, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hH]
    apply sum_congr rfl
    intro h _
    dsimp [z,ReadoutLowerBounds.phase]
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have E := (div_eq_iff (Nat.cast_ne_zero.mpr hq.ne' : (Q:ℝ) ≠ 0)).mp
    (OddCycle.discrete_parseval (Complex.isPrimitiveRoot_exp Q hq.ne').inv hq c)
  simp only [c, apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
    ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hH] at E
  simp_rw [he]
  exact E.trans (mul_comm ..)

-- Average the full-grid Fourier polynomial over disjoint blocks of length r.
-- Half-cell modulation keeps its Dirichlet multiplier above 2/π throughout this band.
private theorem sampling_half {M r Q : ℕ} (hr : 0 < r) (hq : 0 < Q) (hpack : M*r ≤ Q)
    (H : Finset ℕ) (hH : ∀ h ∈ H, r*h < Q) (c : ℕ → ℂ) :
    ∑ l ∈ range M, ‖∑ h ∈ H, c h * ReadoutLowerBounds.phase (-(l:ℝ)*(r*h)/Q)‖^2 ≤
      (Real.pi^2*Q/(4*r)) * ∑ h ∈ H, ‖c h‖^2 := by
  let t (h : ℕ) : ℝ := 1/2 - r*h/(Q:ℝ)
  let B (h : ℕ) := dirichletNorm r (t h/r)
  let w (h : ℕ) := c h / B h
  let Y (y : ℕ) := ∑ h ∈ H, w h * ReadoutLowerBounds.phase (-(y:ℝ)*h/Q)
  let e (a : ℕ) := ReadoutLowerBounds.phase ((a:ℝ)/(2*r))
  have pr : (0:ℝ) < r := by exact_mod_cast hr
  have pq : (0:ℝ) < Q := by exact_mod_cast hq
  have bnd (h : ℕ) (hh : h ∈ H) : 2/Real.pi ≤ ‖B h‖ := by
    apply sinc_lower hr
    rw [abs_le]
    have hlt : (r:ℝ)*h / Q < 1 := (div_lt_one pq).mpr (by exact_mod_cast hH h hh)
    dsimp [t]
    constructor <;> linarith [div_nonneg (mul_nonneg pr.le (Nat.cast_nonneg (α := ℝ) h)) pq.le]
  have smooth (l : ℕ) : ∑ h ∈ H, c h * ReadoutLowerBounds.phase (-(l:ℝ)*(r*h)/Q) =
      (∑ a ∈ range r, e a * Y (a+l*r))/r := by
    simp only [Y, mul_sum]
    rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro h hh
    let p := ReadoutLowerBounds.phase (-(l:ℝ)*(r*h)/Q)
    have term (a : ℕ) : e a * (w h * ReadoutLowerBounds.phase (-((a+l*r:ℕ):ℝ)*h/Q)) =
        w h*p*ReadoutLowerBounds.phase ((a:ℝ)*(t h/r)) := by
      dsimp only [e,p]
      rw [mul_left_comm, mul_assoc, ← phase_add, ← phase_add]
      congr 2
      dsimp [t]
      push_cast
      field_simp
      ring
    simp_rw [term]
    rw [← mul_sum, mul_div_assoc (w h*p), ← dirichlet_phase]
    change c h*p = (c h/B h)*p*B h
    have nz : B h ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < 2/Real.pi).trans_le (bnd h hh))
    field_simp
  have row (l : ℕ) : ‖(∑ a ∈ range r, e a*Y (a+l*r))/(r:ℂ)‖^2 ≤
      (∑ a ∈ range r, ‖Y (a+l*r)‖^2)/r := by
    rw [norm_div, Complex.norm_natCast, div_pow, div_le_div_iff₀ (sq_pos_of_pos pr) pr]
    have ht := norm_sum_le (range r) (fun a => e a*Y (a+l*r))
    simp only [norm_mul, e, phase_norm, one_mul] at ht
    have hcs := weighted_sq (range r) (fun _ => 1) (fun a => ‖Y (a+l*r)‖) (fun _ _ => zero_le_one)
    simp only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
    exact (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hcs) pr.le).trans_eq (by ring)
  have packing : (∑ l ∈ range M, ∑ a ∈ range r, ‖Y (a+l*r)‖^2) ≤ ∑ y ∈ range Q, ‖Y y‖^2 := by
    rw [sum_comm, ← sum_blocks M r (fun y => ‖Y y‖^2)]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hpack) (fun _ _ _ => sq_nonneg _)
  have energy := phase_parseval hq H (fun h hh => mem_range.mpr ((Nat.le_mul_of_pos_left h hr).trans_lt (hH h hh))) w
  have small (h : ℕ) (hh : h ∈ H) : ‖w h‖^2 ≤ (Real.pi/2)^2*‖c h‖^2 := by
    have bpos := (by positivity : 0 < 2/Real.pi).trans_le (bnd h hh)
    have hbound := one_div_le_one_div_of_le (by positivity : 0 < 2/Real.pi) (bnd h hh)
    rw [one_div_div] at hbound
    dsimp only [w]
    rw [norm_div, div_eq_mul_one_div, mul_comm ‖c h‖, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)) 2
  simp_rw [smooth]
  refine (sum_le_sum (fun l _ => row l)).trans ?_
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right (packing.trans_eq energy) pr.le).trans ?_
  have h := sum_le_sum small
  rw [← mul_sum] at h
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h pq.le) pr.le).trans_eq (by ring)

private theorem walsh_average (n : ℕ) (F : ℕ → ℂ) :
    ∑ W ∈ (range n).powerset, ‖∑ l ∈ range (2^n), (walshChar W l : ℂ)*F l‖^2 =
      (2:ℝ)^n * ∑ l ∈ range (2^n), ‖F l‖^2 := by
  let M := 2^n
  have gram {l k : ℕ} (hl : l < M) (hk : k < M) :
      ∑ W ∈ (range n).powerset, (walshChar W l : ℂ)*starRingEnd ℂ (walshChar W k : ℂ) =
        if l = k then (2:ℂ)^n else 0 := by
    have d := digit_eq_iff 0 n l k
    simp only [pow_zero, Nat.div_one,
      zero_add, Nat.Ico_zero_eq_range] at d
    rw [Nat.mod_eq_of_lt (show l < 2^n from hl), Nat.mod_eq_of_lt (show k < 2^n from hk)] at d
    have G := word_gram (range n) l k
    by_cases he : l = k
    · rw [ite_eq_left he]
      simpa only [word, walshChar, ite_eq_left (d.mp he), card_range] using G
    · rw [ite_eq_right he]
      simpa only [word, walshChar, ite_eq_right (mt d.mpr he)] using G
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.sq_norm, ← Complex.mul_conj, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [sum_comm]
  have inner (k : ℕ) : ∑ W ∈ (range n).powerset,
      (walshChar W k:ℂ)*F k*(starRingEnd ℂ (walshChar W l:ℂ)*starRingEnd ℂ (F l)) =
      (F k*starRingEnd ℂ (F l)) *
      ∑ W ∈ (range n).powerset, (walshChar W k:ℂ)*starRingEnd ℂ (walshChar W l:ℂ) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [inner]
  rw [sum_congr rfl (fun k hk => by rw [gram (mem_range.mp hk) (mem_range.mp hl)]),
    sum_eq_single l]
  · simp [mul_comm]
  · intro k _ hne
    simp [hne]
  · exact fun h => (h hl).elim

private noncomputable def rowTone (n : ℕ) (l d : ℕ) :=
  ReadoutLowerBounds.phase (-(l:ℝ)*d/(2^(2*n):ℕ))

private theorem beta_tones (n : ℕ) (g : ZMod (2^n) → ℂ) (d : ℕ) :
    lowBeta n g (d/(2:ℝ)^(2*n)) = (∑ l ∈ range (2^n), g l*rowTone n l d)/(2^n:ℕ) := by
  rw [lowBeta, ← div_eq_inv_mul]
  push_cast
  congr 1
  apply sum_congr rfl
  intro l _
  dsimp [rowTone,ReadoutLowerBounds.phase]
  congr 2
  push_cast
  ring

private noncomputable def projected (n v : ℕ) (x : ZMod (2^n) → ℂ) (d : ℕ) : ℂ :=
  if (d : ZMod (2^n)) ∈ shellIndices n v then x d else 0

private theorem shell_synthesis (n v r : ℕ) (g x : ZMod (2^n) → ℂ) :
    ∑ u ∈ shellIndices n v, shellEntry n g r u*x u =
      (∑ l ∈ range (2^n), g l *
        ∑ d ∈ Ico 1 (2^(2*n)), (shorFourierCoeff (2*n) r (d:ℕ):ℂ)*projected n v x d*rowTone n l d)/(2^n:ℕ) := by
  simp only [shellEntry, sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq]
  simp_rw [beta_tones, mul_sum]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro d _
  by_cases hd : (d:ZMod (2^n)) ∈ shellIndices n v
  · simp only [hd, ite_true, projected]
    have term (l : ℕ) : g l*((shorFourierCoeff (2*n) r d:ℂ)*x d*rowTone n l d) =
        ((shorFourierCoeff (2*n) r d:ℂ)*x d)*(g l*rowTone n l d) := by ring
    simp_rw [term, ← mul_sum]
    ring
  · simp [hd,projected]

private theorem projected_mass {n v r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (x : ZMod (2^n) → ℂ) (hx : ∑ u ∈ shellIndices n v, ‖x u‖^2 = 1) :
    ∑ d ∈ Ico (1:ℕ) (2^(2*n)), shorFourierCoeff (2*n) r d * ‖projected n v x d‖^2 ≤ 2 := by
  rw [← sum_fiberwise _ (fun d : ℕ => (d:ZMod (2^n)))]
  calc
    _ ≤ ∑ u, if u ∈ shellIndices n v then 2*‖x u‖^2 else 0 := by
      apply sum_le_sum
      intro u _
      by_cases hu : u ∈ shellIndices n v
      · rw [ite_eq_left hu, sum_congr rfl (fun d hd => by
          rw [projected, (mem_filter.mp hd).2, ite_eq_left hu]), ← sum_mul, fiber_grid _ u (shell_ne_zero hu)]
        exact mul_le_mul_of_nonneg_right (fiber_mass hn hr u).2 (sq_nonneg _)
      · rw [ite_eq_right hu]
        exact sum_eq_zero (fun d hd => by simp [projected, (mem_filter.mp hd).2, hu]) |>.le
    _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum, hx, mul_one]

private theorem signed_sampling {n v r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (x : ZMod (2^n) → ℂ) (hx : ∑ u ∈ shellIndices n v, ‖x u‖^2 = 1) :
    ∑ l ∈ range (2^n), ‖∑ d ∈ Ico (1:ℕ) (2^(2*n)), (shorFourierCoeff (2*n) r d:ℂ)*
      projected n v x d*rowTone n l d‖^2 ≤ Real.pi^2*(2^(2*n):ℕ)/r := by
  let M := 2^n
  let Q := 2^(2*n)
  let H := lifts n r
  let X := projected n v x
  let c (d h : ℕ) := (tent n r h:ℂ)*X d
  let A (h : ℕ) := c (r*h) h
  let B (h : ℕ) := c (Q-r*h) h
  let P (l h : ℕ) := rowTone n l (r*h)
  let f (a : ℕ → ℂ) (l : ℕ) := ∑ h ∈ H, a h * P l h
  let b (h : ℕ) := starRingEnd ℂ (B h)
  have hQ : (0:ℝ) < Q := by dsimp [Q]; positivity
  obtain ⟨hp,_,hu,_⟩ := window hn hr
  have Hpos (h : ℕ) (hh : h ∈ H) : r*h < Q := (mem_filter.mp hh).2
  have tg (h : ℕ) (hh : h ∈ H) : 0 ≤ tent n r h ∧ tent n r h ≤ 1 := by
    have hlt : ((r*h:ℕ):ℝ) ≤ 2^(2*n) := by exact_mod_cast (Hpos h hh).le
    unfold tent
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr hlt), sub_le_self _ (by positivity)⟩
  have neg (l h : ℕ) (hh : h ∈ H) : rowTone n l (Q-r*h) = starRingEnd ℂ (P l h) := by
    dsimp [P,rowTone]
    rw [phase_conj, Nat.cast_sub (Hpos h hh).le]
    have he : -(l:ℝ)*((Q:ℝ)-(r*h:ℕ))/Q = -(-(l:ℝ)*(r*h:ℕ)/Q) + ((-(l:ℤ):ℤ):ℝ) := by
      push_cast
      field_simp
      ring
    rw [he, phase_add, phase_int, mul_one]
  have applyRow (l : ℕ) : ∑ d ∈ Ico (1:ℕ) Q, (shorFourierCoeff (2*n) r d:ℂ)*X d*rowTone n l d =
      f A l + starRingEnd ℂ (f b l) := by
    have hs := signed_sum hn hr (fun d => X d*rowTone n l d)
    simp only [Complex.real_smul, ← mul_assoc] at hs
    rw [hs]
    simp only [f, map_sum, map_mul, b, Complex.conj_conj, ← sum_add_distrib]
    apply sum_congr rfl
    intro h hh
    rw [neg l h hh]
    dsimp [A,B,c,P]
    ring
  have mass : (∑ h ∈ H, ‖A h‖^2) + ∑ h ∈ H, ‖b h‖^2 ≤ 2 := by
    have hs := signed_sum hn hr (fun d => ‖X d‖^2)
    rw [← sum_add_distrib]
    refine (sum_le_sum (g := fun h => tent n r h*(‖X (r*h)‖^2+‖X (Q-r*h)‖^2)) (fun h hh => ?_)).trans
      (hs.symm.le.trans (projected_mass hn hr x hx))
    simp only [A,B,b,c,Complex.norm_conj,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left (tg h hh).2 (tg h hh).1] :
      tent n r h^2 ≤ tent n r h) (by positivity)
  let C := Real.pi^2*(Q:ℝ)/(4*r)
  have sampleBound (a : ℕ → ℂ) : ∑ l ∈ range M, ‖f a l‖^2 ≤ C * ∑ h ∈ H, ‖a h‖^2 := by
    simpa only [f,P,rowTone,Nat.cast_mul] using sampling_half (M := M) hp (Nat.two_pow_pos (2*n))
      ((Nat.mul_le_mul_left M hu).trans_eq (square_grid n).symm) H Hpos a
  change (∑ l ∈ range M, ‖∑ d ∈ Ico (1:ℕ) Q, (shorFourierCoeff (2*n) r d:ℂ)*X d*rowTone n l d‖^2) ≤ _
  simp_rw [applyRow]
  calc
    _ ≤ ∑ l ∈ range M, 2*(‖f A l‖^2+‖f b l‖^2) := by
      apply sum_le_sum
      intro l _
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f A l) (starRingEnd ℂ (f b l))) 2
      rw [Complex.norm_conj] at h
      nlinarith only [h,sq_nonneg (‖f A l‖-‖f b l‖)]
    _ ≤ 2*(C*2) := by
      rw [← mul_sum, sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (add_le_add (sampleBound A) (sampleBound b)).trans
        ((mul_add C _ _).ge.trans (mul_le_mul_of_nonneg_left mass (by dsimp [C]; positivity)))
    _ = _ := by dsimp [C,Q]; ring

/-- Averaging over the complete low Walsh family gives the full half-rate bound
for each fixed unit high vector on the shell. -/
theorem walsh_low_average_half_rate {n v : ℕ} (hn : 2 ≤ n) (_hv : v < n)
    (x : ZMod (2^n) → ℂ) (hx : ∑ u ∈ shellIndices n v, ‖x u‖^2 = 1) :
    (2^n : ℝ)⁻¹ * ∑ W ∈ (range n).powerset,
      shellEnergy n v (fun l => (walshChar W l.val : ℂ)) x ≤ Real.pi^2/2 := by
  let M : ℝ := 2^n
  let G (W : Finset ℕ) (l : ZMod (2^n)) : ℂ := walshChar W l.val
  have hp : 0 < M := by dsimp [M]; positivity
  have row (r : ℕ) (hr : r ∈ oddOrders n) :
      (∑ W ∈ (range n).powerset, ‖∑ u ∈ shellIndices n v, shellEntry n (G W) r u*x u‖^2)/M ≤
        2*Real.pi^2/M := by
    let F (l : ℕ) := ∑ d ∈ Ico (1:ℕ) (2^(2*n)),
      (shorFourierCoeff (2*n) r d:ℂ)*projected n v x d*rowTone n l d
    have he (W : Finset ℕ) : ∑ u ∈ shellIndices n v, shellEntry n (G W) r u*x u =
        (∑ l ∈ range (2^n), (walshChar W l:ℂ)*F l)/(2^n:ℕ) := by
      rw [shell_synthesis]
      congr 1
      exact sum_congr rfl fun l hl => by dsimp only [G,F]; rw [ZMod.val_natCast_of_lt (mem_range.mp hl)]
    simp_rw [he,norm_div,Complex.norm_natCast,div_pow]
    rw [← sum_div, walsh_average, Nat.cast_pow, Nat.cast_ofNat]
    change M*_ / M^2 / M ≤ _
    rw [div_le_div_iff_of_pos_right hp, div_le_iff₀ (sq_pos_of_pos hp)]
    have samp := signed_sampling hn hr x hx
    have bound : Real.pi^2*((2^(2*n):ℕ):ℝ)/r ≤ 2*Real.pi^2*M := by
      obtain ⟨pr,hl,_,_⟩ := window hn hr
      rw [div_le_iff₀ (by exact_mod_cast pr : 0 < (r:ℝ)), show ((2^(2*n):ℕ):ℝ) = M*M by
        dsimp [M]; exact_mod_cast square_grid n]
      have h : M ≤ 2*(r:ℝ) := by dsimp [M]; exact_mod_cast hl
      nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg Real.pi) hp.le)]
    exact (mul_le_mul_of_nonneg_left (samp.trans bound) hp.le).trans_eq (by ring)
  change M⁻¹*(∑ W ∈ _, ∑ r ∈ _, _) ≤ _
  rw [← div_eq_inv_mul,sum_comm,sum_div]
  refine (sum_le_sum row).trans ?_
  simp only [sum_const,nsmul_eq_mul]
  have h : ((oddOrders n).card:ℝ)*4 = M := by dsimp [M]; exact_mod_cast orders_card hn
  exact le_of_eq (by field_simp; linarith only [h])

/-- Averaging also over the order gives squared readout at most `2π² / 2^n` on the balanced grid. -/
theorem walsh_low_order_mean_half_rate {n v : ℕ} (hn : 2 ≤ n) (hv : v < n)
    (x : ZMod (2^n) → ℂ) (hx : ∑ u ∈ shellIndices n v, ‖x u‖^2 = 1) :
    ((2^n : ℝ)⁻¹ * ∑ W ∈ (range n).powerset,
      shellEnergy n v (fun l => (walshChar W l.val : ℂ)) x) / (oddOrders n).card ≤
        2*Real.pi^2/(2:ℝ)^n := by
  refine (div_le_div_of_nonneg_right (walsh_low_average_half_rate hn hv x hx) (Nat.cast_nonneg _)).trans_eq ?_
  have h : ((oddOrders n).card : ℝ)*4 = 2^n := by exact_mod_cast orders_card hn
  rw [← h]
  ring

/-! ## A divisor lower bound for a single Walsh bit -/

private theorem bit_word (b a : ℕ) :
    (word {b} a : ℂ) = if a.testBit b then -1 else 1 := by
  simp [word, walshSign, readBits, apply_ite Complex.ofReal]

private theorem bit_reduce {n b j : ℕ} (hn : n = b+1+j) (d : ℕ) :
    walshFourier n {b} d = if 2^j ∣ d then walshFourier (b+1) {b} (d/2^j:ℕ) else 0 := by
  have hg : 2^j * 2^(b+1) = 2^n := by rw [← pow_add, hn, Nat.add_comm j]
  have per (a : ℕ) (ha : a ∈ range (2^(b+1))) (i : ℕ) (_ : i ∈ range (2^j)) :
      (word {b} (a+i*2^(b+1)):ℂ) = word {b} a := by
    apply congrArg Complex.ofReal
    simpa only [zero_add] using word_period (b := 0) (ℓ := b+1) (v := {b})
      (by simp) a i (by simpa only [zero_add] using mem_range.mp ha)
  rw [fourier_nat, fourier_nat, period_reduce hg _ per]

private theorem fundamental {n b j : ℕ} (hn : n = b+1+j) :
    2/Real.pi ≤ ‖walshFourier n {b} (2^j:ℕ)‖ := by
  let N := 2^b
  have hp : 0 < N := Nat.two_pow_pos b
  rw [bit_reduce hn, ite_eq_left (dvd_refl _), Nat.div_self (Nat.two_pow_pos _), walsh_lift]
  have H := lift_split (K := 2) (N := N) (by decide) hp
    (f := fun a => (word {b} a:ℂ)) (u := fun _ => 1) (v := signDigit true) (by
      intro a ha i _
      rw [bit_word, show a+i*N = 2^b*i+a by dsimp [N]; ring, Nat.testBit_two_pow_mul_add i ha]
      simp [signDigit]) 0 1 0
  simp only [Nat.zero_mul,Nat.cast_one,Nat.cast_zero,add_zero,zero_add,Nat.cast_ofNat] at H
  rw [show 2^(b+1) = 2*N by simp [N,pow_succ,mul_comm], Nat.cast_one, H, norm_mul, lift_digit]
  simp only [ite_true,mul_one,Real.sin_pi_div_two,abs_one]
  have L : lift N (fun _ => 1) (1/2) = dirichletNorm N ((-(1/2):ℝ)/N) := by
    rw [dirichlet_phase, lift]
    simp only [one_mul]
    congr 1
    exact sum_congr rfl fun _ _ => congrArg ReadoutLowerBounds.phase (by ring)
  rw [L]
  exact sinc_lower hp (by norm_num)

private theorem lift_lipschitz {M : ℕ} (hM : 0 < M) (g : ℕ → ℂ) (hg : ∀ a, ‖g a‖ ≤ 1)
    (t s : ℝ) :
    ‖lift M g t-lift M g s‖ ≤ 2*Real.pi*|t-s| := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  rw [lift, lift, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hp]
  calc
    _ ≤ _ := norm_sum_le ..
    _ ≤ ∑ _a ∈ range M, 2*Real.pi*|t-s| := by
      apply sum_le_sum
      intro a ha
      rw [← mul_sub, norm_mul]
      apply (mul_le_mul_of_nonneg_right (hg a) (norm_nonneg _)).trans
      rw [one_mul]
      refine (ReadoutLowerBounds.norm_phase_sub_le ..).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hd := ReadoutLowerBounds.distToInt_le (-t*a/M- -s*a/M) 0
      rw [Int.cast_zero,sub_zero,show -t*a/M- -s*a/M = -(t-s)*(a/M) by ring,
        abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)/M)] at hd
      rw [show -t*a/M- -s*a/M = -(t-s)*(a/M) by ring]
      exact hd.trans (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hp).mpr
        (by exact_mod_cast (mem_range.mp ha).le)))
    _ = _ := by simp [mul_comm]

private theorem bit_sample {n b : ℕ} (u : ZMod (2^n)) (i t : ℕ) :
    ‖sample n (lowBit n b) u i - walshFourier n {b} (i+t:ℕ)‖ ≤
      2*Real.pi*|(u.val:ℝ)/(2^n:ℕ)-t| := by
  let M := 2^n
  let g (a : ℕ) := (word {b} a:ℂ)
  have eqn (f : ℝ) : lift M (fun a => lowBit n b a) f = lift M g f := by
    rw [lift,lift]
    congr 1
    exact sum_congr rfl fun a ha => by
      simp only [lowBit, ZMod.val_natCast_of_lt (mem_range.mp ha), g, bit_word]
  rw [sample_shift, walsh_lift, eqn, Nat.cast_add]
  have hg (a : ℕ) : ‖g a‖ ≤ 1 := by rw [show ‖g a‖ = |word {b} a| from Complex.norm_real _, word_abs]
  have h := lift_lipschitz (Nat.two_pow_pos n) g hg ((i:ℝ)+u.val/M) (i+t)
  simpa only [add_sub_add_left_eq_sub] using h

-- Two resonant sample indices agree modulo four and modulo the odd order.
-- Both possible representatives lie in a single interval of length 4r.
private theorem isolated_grid {M r i q t k e d u : ℕ}
    (hr : M ≤ 2*r) (ho : Odd r) (hc : M.Coprime r) (h4 : 4 ∣ M)
    (hi : i < M) (hq : q < M) (hk : k = q+t) (hk4 : 4 ∣ k)
    (he : e = u+i*M) (hd : d = u+q*M) (hde : e ≤ M*M) (hdr : r ∣ d)
    (ha : 4 ∣ i+t) (hb : r ∣ e ∨ r ∣ M*M-e) : i = q := by
  have hmod : (i:ZMod 4) = q := by
    have a := (ZMod.natCast_eq_zero_iff ..).mpr ha
    have b := (ZMod.natCast_eq_zero_iff ..).mpr hk4
    rw [hk,Nat.cast_add] at b
    rw [Nat.cast_add] at a
    exact add_right_cancel (a.trans b.symm)
  have hdiv : 4*r ≥ 2*M := by omega
  have hunit := (ZMod.isUnit_iff_coprime M r).mpr hc
  have combine {z : ℕ} (hz : z < 2*M) (h₄ : (i:ZMod 4) = z) (hᵣ : (i:ZMod r) = z) : i = z := by
    have cop : Nat.Coprime 4 r := (Nat.coprime_two_left.mpr ho).pow_left 2
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨(ZMod.natCast_eq_natCast_iff ..).mp h₄, (ZMod.natCast_eq_natCast_iff ..).mp hᵣ⟩
    change i % (4*r) = z % (4*r) at hh
    rwa [Nat.mod_eq_of_lt (show i < 4*r by omega), Nat.mod_eq_of_lt (show z < 4*r by omega)] at hh
  have zero := (ZMod.natCast_eq_zero_iff ..).mpr hdr
  rw [hd,Nat.cast_add,Nat.cast_mul] at zero
  rcases hb with h | h
  · have hh := (ZMod.natCast_eq_zero_iff ..).mpr h
    rw [he,Nat.cast_add,Nat.cast_mul] at hh
    exact combine (by omega) hmod (hunit.mul_right_cancel (add_left_cancel (hh.trans zero.symm)))
  · have hh := (ZMod.natCast_eq_zero_iff ..).mpr h
    rw [Nat.cast_sub hde,sub_eq_zero,he,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at hh
    have heq : (i:ZMod r)*M = ((M+q:ℕ):ZMod r)*M := by
      push_cast
      linear_combination -hh-zero
    have hi' := combine (z := M+q) (by omega)
      (by rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff ..).mpr h4,zero_add]; exact hmod)
      (hunit.mul_right_cancel heq)
    omega

private theorem divisor_order {n k L d a : ℕ} (hn : 2 ≤ n) (hs : 1024*L ≤ 2^n)
    (hd : Odd d) (ha : a ∣ d) (hl : k*2^n ≤ d+L) (hu : d ≤ k*2^n+L)
    (hka : k < a) (hak : a < 2*k) :
    d/a ∈ oddOrders n := by
  let M := 2^n
  let r := d/a
  have hp : 0 < M := Nat.two_pow_pos n
  have eqn : r*a = d := Nat.div_mul_cancel ha
  have ho := hd.of_dvd_nat (show r ∣ d from ⟨a,eqn.symm⟩)
  have hhi : r ≤ M := by
    by_contra! hg
    have hb := Nat.mul_le_mul hg.le (Nat.succ_le_of_lt hka)
    rw [eqn,Nat.mul_succ] at hb
    dsimp [M] at *
    rw [Nat.mul_comm (2^n) k] at hb
    omega
  have hlo : M < 2*r := by
    by_contra! hg
    have h₁ := Nat.mul_le_mul_right a hg
    have h₂ := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hak)
    rw [Nat.mul_assoc,eqn] at h₁
    rw [Nat.mul_succ,show M*(2*k) = 2*(k*M) by ring] at h₂
    dsimp [M] at *
    omega
  have hM : M = 2*2^(n-1) := by rw [mul_comm, ← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,ho⟩

private theorem one_bit_entry {n j L d r : ℕ} (hn : 2 ≤ n) (hj : 2 ≤ j) (hjn : j < n)
    (hk : 2^j ≤ L) (hs : 1024*L ≤ 2^n) (hdr : r ∣ d) (hr : r ∈ oddOrders n)
    (hl : 2^j*2^n ≤ d+L) (hu : d ≤ 2^j*2^n+L) (hnz : (d:ZMod (2^n)) ≠ 0) :
    3/5 ≤ ‖shellEntry n (lowBit n (n-j-1)) r d‖ := by
  let M := 2^n
  let Q := 2^(2*n)
  let k := 2^j
  let b := n-j-1
  let q := d/M
  let t := k-q
  let u : ZMod M := d
  let w := weight n r u
  let F (i : ℕ) := walshFourier n {b} (i+t:ℕ)
  let V (i : ℕ) := sample n (lowBit n b) u i
  have hp : 0 < M := Nat.two_pow_pos n
  have hpQ : 0 < Q := Nat.two_pow_pos _
  have hpR : 0 < (M:ℝ) := by exact_mod_cast hp
  have hn' : n = b+1+j := by dsimp [b]; omega
  have hqk : q ≤ k := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul]
    dsimp [k,M]
    omega
  have hkt : k = q+t := by dsimp [t]; omega
  have small : 512*d ≤ Q := by
    have hLM := Nat.mul_le_mul_left L (show 1 ≤ M from hp)
    have hKM := Nat.mul_le_mul_right M hk
    have hbig := Nat.mul_le_mul_right M hs
    rw [Nat.mul_assoc] at hbig
    change 512*d ≤ 2^(2*n)
    rw [square_grid]
    dsimp [M] at *
    omega
  have hdQ : d < Q := by omega
  have qlt : q < M := (Nat.div_lt_iff_lt_mul hp).mpr (hdQ.trans_eq (square_grid n))
  have eqn : u.val+q*M = d := by rw [ZMod.val_natCast, mul_comm q, Nat.mod_add_div]
  obtain ⟨_,hwin,_,hcop⟩ := window hn hr
  have wpos (i : ℕ) : 0 ≤ w i := coeff_nonneg ..
  have isolate (i : ℕ) (hi : i ∈ range M) (hne : i ≠ q) : (w i:ℂ)*F i = 0 := by
    by_cases hw : w i = 0
    · simp [hw]
    by_cases hF : F i = 0
    · simp [hF]
    exfalso
    apply hne
    let e := u.val+i*M
    have heQ := (blocks_lt (ZMod.val_lt u) (mem_range.mp hi)).trans_eq (square_grid n).symm
    have ret : r ∣ e ∨ r ∣ M*M-e := by
      by_contra! H
      apply hw
      change shorFourierCoeff (2*n) r (e:ℕ) = 0
      rw [shorFourierCoeff, ZMod.val_natCast_of_lt (show e < 2^(2*n) from heQ),
        ite_eq_right H.1, ite_eq_right (show ¬r ∣ 2^(2*n)-e by rw [square_grid]; exact H.2), zero_add]
    have hkd : k ∣ i+t := by
      by_contra h
      exact hF (by dsimp only [F]; rw [bit_reduce hn', ite_eq_right h])
    have h4 : 4 ∣ k := pow_dvd_pow 2 hj
    exact isolated_grid hwin (mem_filter.mp hr).2 hcop (pow_dvd_pow 2 hn)
      (mem_range.mp hi) qlt hkt h4 rfl eqn.symm (blocks_lt (ZMod.val_lt u) (mem_range.mp hi)).le
      hdr (h4.trans hkd) ret
  have main : (∑ i ∈ range M, (w i:ℂ)*F i) = (w q:ℂ)*walshFourier n {b} (k:ℕ) := by
    rw [sum_eq_single_of_mem q (mem_range.mpr qlt) isolate]
    rw [hkt]
  have close : |(u.val:ℝ)/M-(t:ℝ)| ≤ 1/1024 := by
    have Hd := congrArg (Nat.cast (R := ℝ)) eqn
    have Hk := congrArg (Nat.cast (R := ℝ)) hkt
    push_cast at Hd Hk
    have A : (k:ℝ)*M ≤ d+L := by change ((2^j:ℕ):ℝ)*((2^n:ℕ):ℝ) ≤ _; exact_mod_cast hl
    have B : (d:ℝ) ≤ k*M+L := by change _ ≤ ((2^j:ℕ):ℝ)*((2^n:ℕ):ℝ)+_; exact_mod_cast hu
    have C : 1024*(L:ℝ) ≤ M := by exact_mod_cast hs
    rw [show (u.val:ℝ)/M-(t:ℝ) = (u.val - (t:ℝ)*M)/M by field_simp, abs_div,abs_of_pos hpR,div_le_iff₀ hpR,abs_le]
    rw [Hk,add_mul] at A B
    constructor <;> linarith
  have approx (i : ℕ) : ‖V i-F i‖ ≤ 2*Real.pi/1024 :=
    (bit_sample (b := b) u i t).trans ((mul_le_mul_of_nonneg_left close (by positivity)).trans_eq (by ring))
  have err : ‖shellEntry n (lowBit n b) r d - (w q:ℂ)*walshFourier n {b} (k:ℕ)‖ ≤
      4*Real.pi/1024 := by
    rw [← main,entry_grid _ _ hnz, ← sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ i ∈ range M, w i*(2*Real.pi/1024) := by
        apply sum_le_sum
        intro i _
        change ‖(w i:ℂ)*V i-(w i:ℂ)*F i‖ ≤ _
        rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wpos i)]
        exact mul_le_mul_of_nonneg_left (approx i) (wpos i)
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right (fiber_mass hn hr u).2 (by positivity : 0 ≤ 2*Real.pi/1024)).trans_eq (by ring)
  have hweight : 511/512 ≤ w q := by
    change _ ≤ shorFourierCoeff (2*n) r (u.val+q*M:ℕ)
    rw [eqn,shorFourierCoeff,ZMod.val_natCast_of_lt hdQ,ite_eq_left hdr,Nat.cast_sub hdQ.le]
    have lhs : (511/512:ℝ) ≤ ((Q:ℝ)-d)/Q := by
      rw [le_div_iff₀ (by exact_mod_cast hpQ : 0 < (Q:ℝ))]
      have hh : 512*(d:ℝ) ≤ Q := by exact_mod_cast small
      linarith
    have hh : 511/512 ≤ ((Q:ℝ)-d)/(2:ℝ)^(2*n) := by simpa [Q] using lhs
    refine hh.trans ?_
    apply le_add_of_nonneg_right
    split <;> positivity
  have hpi : Real.pi ≤ 16/5 := by nlinarith [pi_square_lt_ten,Real.pi_pos]
  have hf := fundamental hn'
  have strong : (5/8:ℝ) ≤ ‖walshFourier n {b} (k:ℕ)‖ :=
    (show 5/8 ≤ 2/Real.pi from (le_div_iff₀ Real.pi_pos).mpr (by linarith)).trans hf
  have tri := norm_sub_le (shellEntry n (lowBit n b) r d)
    (shellEntry n (lowBit n b) r d - (w q:ℂ)*walshFourier n {b} (k:ℕ))
  rw [sub_sub_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wpos q)] at tri
  linarith [mul_le_mul hweight strong (by norm_num : 0 ≤ (5/8:ℝ)) (wpos q)]

/-- An odd frequency selects a unit coordinate vector on the odd shell. -/
theorem odd_column_unit {n d : ℕ} (hn : 0 < n) (hd : Odd d) :
    (d : ZMod (2^n)) ∈ shellIndices n 0 ∧
      ∑ w ∈ shellIndices n 0, ‖(if w = (d : ZMod (2^n)) then 1 else 0 : ℂ)‖^2 = 1 := by
  have hmem : (d : ZMod (2^n)) ∈ shellIndices n 0 := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (d : ZMod (2^n)).val % 2 = 1
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd d (show 2 ∣ 2^n from pow_dvd_pow 2 hn)]
    exact Nat.odd_iff.mp hd
  refine ⟨hmem, ?_⟩
  simp only [apply_ite norm, norm_one, norm_zero, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
    sum_ite_eq', hmem, ite_true]

/-- Every divisor in the indicated dyadic interval contributes at least nine
twenty-fifths to the energy of the same unit column of a one-bit low word. -/
theorem oneBit_divisor_column_lower {n j L d : ℕ} (hn : 2 ≤ n) (hj : 2 ≤ j) (hjn : j < n)
    (hk : 2^j ≤ L) (_hL : Odd L) (hs : 1024*L ≤ 2^n) (hd : Odd d) (hdvd : L ∣ d)
    (hl : 2^j*2^n ≤ d+L) (hu : d ≤ 2^j*2^n+L) :
    (9/25:ℝ) * ((L.divisors.filter fun a => 2^j < a ∧ a < 2*2^j).card : ℝ) ≤
      shellEnergy n 0 (lowBit n (n-j-1)) (fun w => if w = (d:ZMod (2^n)) then 1 else 0) := by
  let U := shellIndices n 0
  let u : ZMod (2^n) := d
  let A := L.divisors.filter fun a => 2^j < a ∧ a < 2*2^j
  let g := lowBit n (n-j-1)
  have hmem : u ∈ U := (odd_column_unit (by omega : 0 < n) hd).1
  have facts {a : ℕ} (ha : a ∈ A) : a ∣ d ∧ 0 < a ∧ d/a ∈ oddOrders n := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    have h := (Nat.mem_divisors.mp h₁).1.trans hdvd
    exact ⟨h,(Nat.two_pow_pos _).trans h₂.1,divisor_order hn hs hd h hl hu h₂.1 h₂.2⟩
  change _ ≤ ∑ r ∈ oddOrders n, ‖∑ w ∈ U, shellEntry n g r w * (if w = u then 1 else 0)‖^2
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',hmem,ite_true]
  calc
    _ = ∑ _a ∈ A, (9/25:ℝ) := by simp [A,mul_comm]
    _ ≤ _ := by
      apply sum_le_sum_of_injOn (fun a => d/a)
      · intro a ha b hb he
        have h₁ := Nat.div_mul_cancel (facts ha).1
        have h₂ := Nat.div_mul_cancel (facts hb).1
        change d/a = d/b at he
        rw [← he] at h₂
        exact Nat.eq_of_mul_eq_mul_left (window hn (facts ha).2.2).1 (h₁.trans h₂.symm)
      · intro r h
        obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact (facts ha).2.2
      · intro a ha
        have h := one_bit_entry hn hj hjn hk hs (show d/a ∣ d from
          ⟨a,(Nat.div_mul_cancel (facts ha).1).symm⟩) (facts ha).2.2 hl hu (shell_ne_zero hmem)
        exact (show (9/25:ℝ) = (3/5)^2 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) h 2)
      · exact fun _ _ _ => sq_nonneg _

#print axioms walsh_bias_sum_sq_le_shellEnergy
#print axioms shell_column_l2_le_two_maxDivisorCount
#print axioms shell_schur_l1_upper
#print axioms odd_column_unit
#print axioms oneBit_divisor_column_lower
#print axioms spike_shell_bounds
#print axioms constant_shell_upper
#print axioms walsh_low_average_half_rate
#print axioms walsh_low_order_mean_half_rate
#print axioms spatial_order_gram_row_sum_le

end ShorResearch.SignedShellOperator
