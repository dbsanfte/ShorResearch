import ShorResearch.ReadoutPhaseTransition

/-!
# Complementary digit kernels and squared transfer

The exact convolution follows by pairing the two lifts of each dyadic frequency.
For the order-one lower bound we expand each squared difference cosine into
three real positive-definite kernels. Both arguments work at depth zero.
-/

namespace ShorResearch.OffDiagonalStructure

open Finset ShorResearch.ScatteredReadout ShorResearch.ReadoutPhaseTransition

open private sum_two_pow_lt_of_subset_range testBit_sum_two_pow from ShorResearch.ScatteredReadout
open private prod_reflect marginal_cylinder from ShorResearch.ReadoutPhaseTransition

/-- Integer with ones at exactly the positions in the digit set. -/
def digitSum (S : Finset ℕ) : ℕ := ∑ j ∈ S, 2 ^ j

/-- Complementary subcubes have no common nonzero digit difference modulo the grid size. -/
theorem digitDiff_support_inter_eq_zero {m : ℕ} {F X₁ X₂ Y₁ Y₂ : Finset ℕ}
    (hF : F ⊆ range m) (hx₁ : X₁ ∈ (range m \ F).powerset)
    (hx₂ : X₂ ∈ (range m \ F).powerset) (hy₁ : Y₁ ∈ F.powerset) (hy₂ : Y₂ ∈ F.powerset)
    (h : (digitSum X₁ : ℤ) - digitSum X₂ ≡ (digitSum Y₁ : ℤ) - digitSum Y₂ [ZMOD 2 ^ m]) :
    X₁ = X₂ ∧ Y₁ = Y₂ := by
  simp only [mem_powerset] at hx₁ hx₂ hy₁ hy₂
  have join {X Y : Finset ℕ} (hx : X ⊆ range m \ F) (hy : Y ⊆ F) :
      digitSum (X ∪ Y) = digitSum X + digitSum Y ∧ digitSum (X ∪ Y) < 2 ^ m :=
    ⟨sum_union (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hx hi)).2 (hy hj)),
      sum_two_pow_lt_of_subset_range (union_subset (hx.trans sdiff_subset) (hy.trans hF))⟩
  obtain ⟨h₁, b₁⟩ := join hx₁ hy₂
  obtain ⟨h₂, b₂⟩ := join hx₂ hy₁
  have hh := h.add_right ((digitSum X₂ : ℤ) + digitSum Y₂)
  have he : (digitSum (X₁ ∪ Y₂) : ℤ) ≡ digitSum (X₂ ∪ Y₁) [ZMOD 2^m] := by
    rw [h₁, h₂]
    push_cast
    convert hh using 1 <;> ring
  change _ % _ = _ % _ at he
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast b₁),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast b₂)] at he
  have hu : X₁ ∪ Y₂ = X₂ ∪ Y₁ := by
    ext j
    have ht := congrArg (fun n : ℕ => n.testBit j) (Int.ofNat_inj.mp he)
    simp only [digitSum, testBit_sum_two_pow, decide_eq_decide] at ht
    exact ht
  constructor <;> ext j <;> have hj := (Finset.ext_iff.mp hu j) <;>
    simp only [mem_union] at hj <;> grind

/-- Canonical nonnegative residue of a signed frequency on the dyadic grid. -/
def residue (m : ℕ) (z : ℤ) : ℕ := (z % (2 ^ m : ℤ)).toNat

/-- Magnitude of a single cosine factor on a signed dyadic grid. -/
private noncomputable def gridCos (s : ℕ) (z : ℤ) : ℝ :=
  |Real.cos (Real.pi * z / 2 ^ s)|

private theorem gridCos_add (s m : ℕ) (hs : s ≤ m) (z t : ℤ) :
    gridCos s (z + t * 2 ^ m) = gridCos s z := by
  have ha : Real.pi * ((z + t * 2 ^ m : ℤ) : ℝ) / 2 ^ s =
      Real.pi * z / 2 ^ s + ((t * 2 ^ (m-s) : ℤ) : ℝ) * Real.pi := by
    push_cast
    rw [show (2 : ℝ)^m = 2^(m-s) * 2^s by rw [← pow_add, Nat.sub_add_cancel hs]]
    field_simp
  unfold gridCos
  rw [ha, Real.cos_add_int_mul_pi, abs_mul]
  simp

private theorem gridCos_residue {s m : ℕ} (hs : s ≤ m) (z : ℤ) :
    gridCos s (residue m z) = gridCos s z := by
  have h := gridCos_add s m hs (z % 2^m) (z / 2^m)
  rwa [Int.emod_add_ediv_mul, ← Int.toNat_of_nonneg
    (Int.emod_nonneg z (by positivity : (2 : ℤ)^m ≠ 0)), eq_comm] at h

private theorem gridCos_neg (s : ℕ) (z : ℤ) : gridCos s (-z) = gridCos s z := by
  simp [gridCos, neg_div]

private theorem freq_sq_residue (m : ℕ) (F : Finset ℕ) (z : ℤ) :
    freqCosProd m F (residue m z) ^ 2 =
      ∏ j ∈ range m \ F, gridCos (m-j) z ^ 2 := by
  rw [freqCosProd, ← prod_pow]
  apply prod_congr rfl
  intro j _
  simpa only [gridCos, Int.cast_natCast] using congrArg (fun x : ℝ => x ^ 2) (gridCos_residue (Nat.sub_le m j) z)

private theorem shifted_grid_mass (shift : ℕ → ℤ) (m : ℕ) :
    (∑ e ∈ range (2^m), ∏ s ∈ Icc 1 m, gridCos s ((e : ℤ) - shift s)^2) = 1 := by
  let W (n e : ℕ) := ∏ s ∈ Icc 1 n, gridCos s ((e : ℤ) - shift s)^2
  change (∑ e ∈ range (2^m), W m e) = 1
  induction m with
  | zero => simp [W]
  | succ n ih =>
    have step (e : ℕ) : W (n+1) e = W n e * gridCos (n+1) ((e : ℤ) - shift (n+1))^2 :=
      prod_Icc_succ_top (by omega) _
    have shiftW (e : ℕ) : W n (2^n+e) = W n e := by
      apply prod_congr rfl
      intro s hs
      push_cast
      rw [show (2:ℤ)^n+e-shift s = (e-shift s)+1*2^n by ring,
        gridCos_add _ _ (mem_Icc.mp hs).2]
    rw [show 2^(n+1) = 2^n + 2^n by rw [pow_succ, mul_two], sum_range_add, ← sum_add_distrib, ← ih]
    apply sum_congr rfl
    intro e _
    rw [step, step, shiftW, ← mul_add]
    have ha : Real.pi * ((↑(2^n+e : ℕ) : ℝ) - shift (n+1)) / 2^(n+1) =
        Real.pi * (e - (shift (n+1) : ℝ)) / 2^(n+1) + Real.pi/2 := by
      push_cast
      rw [pow_succ]
      field_simp
      ring
    simp only [gridCos, Int.cast_sub, Int.cast_natCast, ha, Real.cos_add_pi_div_two, abs_neg,
      sq_abs, Real.cos_sq_add_sin_sq, mul_one]

/-- The squared cosine products on complementary masks convolve to one at every residue. -/
theorem cosSq_complement_convolution_eq_one {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m) (d : ℤ) :
    (∑ e ∈ range (2 ^ m), freqCosProd m F e ^ 2 *
      freqCosProd m (range m \ F) (residue m (d-e)) ^ 2) = 1 := by
  refine Eq.trans ?_ (shifted_grid_mass (fun s => if m-s ∈ F then d else 0) m)
  apply sum_congr rfl
  intro e _
  rw [← prod_reflect, freq_sq_residue, Finset.sdiff_sdiff_eq_self hF, ← prod_sdiff hF]
  have hj {j : ℕ} (h : j ∈ range m) : m-(m-j) = j := by have := mem_range.mp h; omega
  congr 1
  · rw [freqCosProd, ← prod_pow]
    apply prod_congr rfl
    intro j h
    simp [hj (mem_sdiff.mp h).1, (mem_sdiff.mp h).2, gridCos]
  · apply prod_congr rfl
    intro j h
    rw [hj (hF h), ite_eq_left h, ← gridCos_neg (m-j) (d-e), neg_sub]

/-- Summing the convolution against the squared free-bit product gives the exact pair mass. -/
theorem cosSq_pair_kernel_sum_eq_two_pow {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m) :
    (∑ d ∈ range (2^m), ∑ e ∈ range (2^m), freqCosProd m F d ^ 2 * freqCosProd m F e ^ 2 *
      freqCosProd m (range m \ F) (residue m ((d : ℤ)-e)) ^ 2) = (2 : ℝ)^F.card := by
  simp_rw [mul_assoc, ← mul_sum, cosSq_complement_convolution_eq_one F hF, mul_one]
  exact freqCosProd_sq_sum m F hF

/-! ## Folding signed returns and bounding slopes -/

/-- The nonzero signed returns of order r inside the dyadic window. -/
def returns (m r : ℕ) : Finset ℤ := (returnWindow (2^m) r).erase 0

/-- Triangular weight at an unwrapped signed frequency. -/
noncomputable def tent (m : ℕ) (z : ℤ) : ℝ := 1 - |(z : ℝ)| / 2^m

/-- Triangularly weighted free-bit amplitude at a signed return index. -/
noncomputable def aWeight (m r : ℕ) (F : Finset ℕ) (h : ℤ) : ℝ :=
  tent m (h*r) * freqCosProd m F (residue m (h*r))

/-- Complementary-bit amplitude at a difference of signed return indices. -/
noncomputable def bCos (m r : ℕ) (F : Finset ℕ) (u : ℤ) : ℝ :=
  freqCosProd m (range m \ F) (residue m (u*r))

private theorem cos_bounds (m d : ℕ) (F : Finset ℕ) :
    0 ≤ freqCosProd m F d ∧ freqCosProd m F d ≤ 1 :=
  ⟨prod_nonneg fun _ _ => abs_nonneg _,
    prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_le.mpr
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩⟩

private theorem return_bounds {m r : ℕ} {h : ℤ} (hh : h ∈ returns m r) :
    0 ≤ tent m (h*r) ∧ tent m (h*r) ≤ 1 := by
  have hb := (mem_filter.mp (mem_erase.mp hh).2).2
  have ht : |((h * (r : ℤ) : ℤ) : ℝ)| < (2:ℝ)^m := by exact_mod_cast hb
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht.le),
    sub_le_self _ (div_nonneg (abs_nonneg _) (by positivity))⟩

private theorem a_nonneg {m r : ℕ} {F : Finset ℕ} {h : ℤ} (hh : h ∈ returns m r) :
    0 ≤ aWeight m r F h := mul_nonneg (return_bounds hh).1 (cos_bounds _ _ _).1

private theorem residue_sub (m : ℕ) (x y : ℤ) :
    residue m (x - (residue m y : ℤ)) = residue m (x-y) := by
  unfold residue
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  simp [Int.sub_emod]

private theorem residue_nat {m e : ℕ} (he : e ∈ range (2^m)) : residue m e = e := by
  unfold residue
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast mem_range.mp he), Int.toNat_natCast]

private theorem unit_returns (m : ℕ) (z : ℤ) :
    z ∈ returns m 1 ↔ z ≠ 0 ∧ -(2:ℤ)^m < z ∧ z < 2^m := by
  simp [returns, returnWindow, abs_lt]

private theorem split_returns (m : ℕ) (f : ℤ → ℝ) :
    (∑ h ∈ returns m 1, f h) = ∑ d ∈ (range (2^m)).erase 0, (f d + f ((d:ℤ)-2^m)) := by
  let D := (range (2^m)).erase 0
  have hd {d : ℕ} (h : d ∈ D) : 0 < (d:ℤ) ∧ (d:ℤ) < 2^m := by
    obtain ⟨hn, hl⟩ := mem_erase.mp h
    exact ⟨by omega, by exact_mod_cast mem_range.mp hl⟩
  have hU : returns m 1 = D.image (fun d : ℕ => (d:ℤ)) ∪ D.image (fun d : ℕ => (d:ℤ)-2^m) := by
    ext z
    rw [unit_returns, mem_union]
    constructor
    · rintro ⟨hn, hl, hu⟩
      by_cases hz : 0 ≤ z
      · left
        refine mem_image.mpr ⟨z.toNat, mem_erase.mpr ⟨by omega, mem_range.mpr ?_⟩, by omega⟩
        exact_mod_cast (show (z.toNat:ℤ) < 2^m by omega)
      · right
        let e := z + 2^m
        have hp : 0 < e := by dsimp [e]; omega
        have he : (e.toNat : ℤ) = e := Int.toNat_of_nonneg hp.le
        refine mem_image.mpr ⟨e.toNat, mem_erase.mpr ⟨by omega, mem_range.mpr ?_⟩, ?_⟩
        · exact_mod_cast (show (e.toNat:ℤ) < 2^m by dsimp [e] at *; omega)
        · dsimp [e] at he
          omega
    · rintro (h | h) <;> obtain ⟨d, hmem, rfl⟩ := mem_image.mp h <;> obtain ⟨_, _⟩ := hd hmem <;> omega
  have hdis : Disjoint (D.image (fun d : ℕ => (d:ℤ))) (D.image (fun d : ℕ => (d:ℤ)-2^m)) := by
    refine disjoint_left.mpr ?_
    rintro _ hi hj
    obtain ⟨d, hd₁, rfl⟩ := mem_image.mp hi
    obtain ⟨e, he₁, he⟩ := mem_image.mp hj
    have := hd hd₁
    have := hd he₁
    omega
  rw [hU, sum_union hdis, sum_image (fun _ _ _ _ h => Int.ofNat_inj.mp h),
    sum_image (fun _ _ _ _ h => Int.ofNat_inj.mp (sub_left_inj.mp h)), sum_add_distrib]

/-- At order one the two unwrapped triangular weights fold to unit mass on each nonzero residue. -/
theorem orderOne_fold (m : ℕ) (f : ℕ → ℝ) :
    (∑ h ∈ returns m 1, tent m h * f (residue m h)) = ∑ d ∈ (range (2^m)).erase 0, f d := by
  rw [split_returns]
  apply sum_congr rfl
  intro d hd
  have he := (mem_erase.mp hd).2
  have hb : (d : ℝ) < 2^m := by exact_mod_cast mem_range.mp he
  have hmod : residue m ((d : ℤ)-2^m) = residue m d := by
    unfold residue
    rw [Int.sub_emod]
    simp
  rw [hmod, residue_nat he, ← add_mul]
  simp only [tent, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), Int.cast_sub,
    Int.cast_pow, Int.cast_ofNat, abs_of_neg (sub_neg.mpr hb)]
  field_simp
  ring

private theorem fold_nonzero_sq_le {m r : ℕ} (hr : 0 < r) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ h ∈ returns m r, tent m (h*r)^2 * f (residue m (h*r))) ≤ ∑ e ∈ (range (2^m)).erase 0, f e := by
  let g (z : ℤ) := tent m z * f (residue m z)
  have hmap : (returns m r).image (fun h => h*(r:ℤ)) ⊆ returns m 1 := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hz
    have hb := (mem_filter.mp (mem_erase.mp hh).2).2
    rw [unit_returns]
    exact ⟨mul_ne_zero (mem_erase.mp hh).1 (by exact_mod_cast hr.ne'), by exact_mod_cast abs_lt.mp hb⟩
  calc
    _ ≤ ∑ h ∈ returns m r, g (h*r) := by
      apply sum_le_sum
      intro h hh
      obtain ⟨hl, hu⟩ := return_bounds hh
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]) (hf _)
    _ = ∑ z ∈ (returns m r).image (fun h => h*(r:ℤ)), g z :=
      (sum_image fun _ _ _ _ he => mul_right_cancel₀ (by exact_mod_cast hr.ne') he).symm
    _ ≤ ∑ z ∈ returns m 1, g z := by
      apply sum_le_sum_of_subset_of_nonneg hmap
      intro z hz _
      exact mul_nonneg (by simpa using (return_bounds hz).1) (hf _)
    _ = _ := orderOne_fold m f

private theorem fold_sq_le {m r : ℕ} (hr : 0 < r) {H : Finset ℤ}
    (hH : H ⊆ returnWindow (2^m) r) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ h ∈ H, tent m (h*r)^2 * f (residue m (h*r))) ≤ ∑ e ∈ range (2^m), f e := by
  let w (h : ℤ) := tent m (h*r)^2 * f (residue m (h*r))
  have hz : (0 : ℤ) ∈ returnWindow (2^m) r := by
    simp [returnWindow, pow_pos (by decide : (0:ℤ) < 2)]
  have he : 0 ∈ range (2^m) := mem_range.mpr (by positivity)
  calc
    _ ≤ ∑ h ∈ returnWindow (2^m) r, w h :=
      sum_le_sum_of_subset_of_nonneg hH fun h _ _ => mul_nonneg (sq_nonneg _) (hf _)
    _ = w 0 + ∑ h ∈ returns m r, w h := (add_sum_erase _ w hz).symm
    _ ≤ f 0 + ∑ e ∈ (range (2^m)).erase 0, f e := by
      have hw : w 0 = f 0 := by simp [w, tent, residue]
      rw [hw]
      exact add_le_add_right (fold_nonzero_sq_le hr f hf) _
    _ = _ := add_sum_erase _ f he

/-- The squared pair bound holds on every subset of the return window, including the full window. -/
theorem return_pair_sq_le_diagonal_on {m r : ℕ} (hr : 0 < r) (F : Finset ℕ) (hF : F ⊆ range m)
    {H : Finset ℤ} (hH : H ⊆ returnWindow (2^m) r) :
    (∑ h ∈ H, ∑ l ∈ H, aWeight m r F h ^ 2 * aWeight m r F l ^ 2 *
      bCos m r F (h-l) ^ 2) ≤ ∑ h ∈ H, aWeight m r F h ^ 2 := by
  apply sum_le_sum
  intro h _
  simp_rw [mul_assoc, ← mul_sum]
  apply mul_le_of_le_one_right (sq_nonneg _)
  let f (e : ℕ) := freqCosProd m F e ^ 2 *
    freqCosProd m (range m \ F) (residue m (h*r-e)) ^ 2
  have hb := fold_sq_le hr hH f (fun e => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [show (∑ e ∈ range (2^m), f e) = 1 from cosSq_complement_convolution_eq_one F hF _] at hb
  simpa only [f, aWeight, bCos, mul_pow, sub_mul, residue_sub, mul_assoc] using hb

/-- On nonzero unwrapped returns the squared pair kernel costs at most one diagonal. -/
theorem return_pair_sq_le_diagonal {m r : ℕ} (hr : 0 < r) (F : Finset ℕ) (hF : F ⊆ range m) :
    (∑ h ∈ returns m r, ∑ l ∈ returns m r, aWeight m r F h ^ 2 * aWeight m r F l ^ 2 *
      bCos m r F (h-l) ^ 2) ≤ ∑ h ∈ returns m r, aWeight m r F h ^ 2 :=
  return_pair_sq_le_diagonal_on hr F hF (erase_subset _ _)

/-- Positive integer multiples of a signed direction with both coordinates in H. -/
def raySet (m : ℕ) (H : Finset ℤ) (u v : ℤ) : Finset ℕ :=
  (range (2^m)).filter fun g => 0 < g ∧ (g:ℤ)*u ∈ H ∧ (g:ℤ)*v ∈ H

/-- On return-supported sets the finite ray contains every eligible positive multiple. -/
theorem mem_raySet_iff {m r g : ℕ} {H : Finset ℤ} (hH : H ⊆ returns m r)
    {u v : ℤ} (hu : u ≠ 0) :
    g ∈ raySet m H u v ↔ 0 < g ∧ (g:ℤ)*u ∈ H ∧ (g:ℤ)*v ∈ H := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_range.mpr ?_, h⟩⟩
  have hwin := mem_Ioo.mp (mem_filter.mp (mem_erase.mp (hH h.2.1)).2).1
  have hb := abs_lt.mpr hwin
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg g)] at hb
  have hp : 1 ≤ |u| := by have := abs_pos.mpr hu; omega
  have hl := le_mul_of_one_le_right (Int.natCast_nonneg g) hp
  exact_mod_cast hl.trans_lt hb

/-- A signed direction costs at most one diagonal, without a coprimality requirement. -/
theorem primitive_slope_off_le_diagonal {m r : ℕ} (F : Finset ℕ) {H : Finset ℤ}
    (hH : H ⊆ returns m r) {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (∑ g ∈ raySet m H u v, aWeight m r F (g*u) * aWeight m r F (g*v) *
      bCos m r F (g*(u-v))) ≤ ∑ h ∈ returns m r, aWeight m r F h ^ 2 := by
  let R := raySet m H u v
  let a := aWeight m r F
  have maps {g : ℕ} (hg : g ∈ R) := (mem_filter.mp hg).2
  have sub (w : ℤ) (hw : w ≠ 0) (hm : ∀ g ∈ R, (g:ℤ)*w ∈ H) :
      (∑ g ∈ R, a (g*w)^2) ≤ ∑ h ∈ returns m r, a h^2 := by
    rw [← sum_image (f := fun h => a h^2) (g := fun g : ℕ => (g:ℤ)*w)
      (fun _ _ _ _ he => Int.ofNat_inj.mp (mul_right_cancel₀ hw he))]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun g hg => hH (hm g hg))
      fun _ _ _ => sq_nonneg _
  have hb := sub u hu fun _ hg => (maps hg).2.1
  have hc := sub v hv fun _ hg => (maps hg).2.2
  have hh : (∑ g ∈ R, a (g*u) * a (g*v) * bCos m r F (g*(u-v))) ≤
      ∑ g ∈ R, (a (g*u)^2 + a (g*v)^2)/2 := by
    apply sum_le_sum
    intro g hg
    apply (mul_le_of_le_one_right (mul_nonneg (a_nonneg (hH (maps hg).2.1))
      (a_nonneg (hH (maps hg).2.2))) (cos_bounds _ _ _).2).trans
    nlinarith [sq_nonneg (a (g*u) - a (g*v))]
  rw [← sum_div, sum_add_distrib] at hh
  change (∑ g ∈ R, _) ≤ ∑ h ∈ returns m r, a h^2
  linarith only [hh, hb, hc]

/-- A finite family of nonzero signed slopes costs at most its cardinality times the diagonal. -/
theorem primitive_slope_family_le_diagonal {m r : ℕ} (F : Finset ℕ) {H : Finset ℤ}
    (hH : H ⊆ returns m r) (S : Finset (ℤ × ℤ)) (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    (∑ p ∈ S, ∑ g ∈ raySet m H p.1 p.2, aWeight m r F (g*p.1) * aWeight m r F (g*p.2) *
      bCos m r F (g*(p.1-p.2))) ≤ S.card * ∑ h ∈ returns m r, aWeight m r F h ^ 2 := by
  simpa using sum_le_sum (s := S) fun p hp =>
    primitive_slope_off_le_diagonal F hH (hS p hp).1 (hS p hp).2

/-! ## The order-one unsigned off-diagonal -/

/-- Quadratic form of the product of squared difference cosines on a finite sample. -/
private noncomputable def cosForm {ι : Type*} (D : Finset ι) (F : Finset ℕ)
    (x : ℕ → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, w d * w e * ∏ j ∈ F, Real.cos (x j d - x j e)^2

private theorem cosForm_lower {ι : Type*} (D : Finset ι) (F : Finset ℕ)
    (x : ℕ → ι → ℝ) (w : ι → ℝ) :
    (2:ℝ)⁻¹ ^ F.card * (∑ d ∈ D, w d)^2 ≤ cosForm D F x w := by
  induction F using Finset.induction_on generalizing w with
  | empty =>
    simp only [cosForm, prod_empty, mul_one, card_empty, pow_zero, one_mul, ← mul_sum,
      ← sum_mul, sq]
    exact le_rfl
  | @insert j F hj ih =>
    let c (d : ι) := w d * Real.cos (2*x j d)
    let s (d : ι) := w d * Real.sin (2*x j d)
    have step : 2 * cosForm D (insert j F) x w =
        cosForm D F x w + cosForm D F x c + cosForm D F x s := by
      simp only [cosForm, mul_sum, ← sum_add_distrib, prod_insert hj]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      have h := Real.cos_two_mul (x j d - x j e)
      rw [mul_sub, Real.cos_sub] at h
      dsimp [c, s]
      linear_combination -(w d * w e * ∏ i ∈ F, Real.cos (x i d - x i e)^2) * h
    have pos (v : ι → ℝ) : 0 ≤ cosForm D F x v :=
      (mul_nonneg (by positivity) (sq_nonneg _)).trans (ih v)
    rw [card_insert_of_notMem hj, pow_succ]
    linarith only [step, ih w, pos c, pos s]

private theorem kernel_lower {ι : Type*} (D : Finset ι) {m : ℕ} (F : Finset ℕ)
    (hF : F ⊆ range m) (z : ι → ℤ) (w : ι → ℝ) (hw : ∀ d ∈ D, 0 ≤ w d) :
    (2:ℝ)⁻¹ ^ F.card * (∑ d ∈ D, w d)^2 ≤
      ∑ d ∈ D, ∑ e ∈ D, w d * w e * freqCosProd m (range m \ F) (residue m (z d-z e)) := by
  let x (j : ℕ) (d : ι) := Real.pi * z d / 2^(m-j)
  refine (cosForm_lower D F x w).trans ?_
  apply sum_le_sum
  intro d hd
  apply sum_le_sum
  intro e he
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw _ hd) (hw _ he))
  have hb := cos_bounds m (residue m (z d-z e)) (range m \ F)
  refine le_trans ?_ (show freqCosProd m (range m \ F) (residue m (z d-z e))^2 ≤ _ by
    nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr hb.2)])
  rw [freq_sq_residue, Finset.sdiff_sdiff_eq_self hF]
  apply le_of_eq
  apply prod_congr rfl
  intro j _
  simp [gridCos, x, mul_sub, sub_div]

private theorem zero_removed_mass (m : ℕ) (F : Finset ℕ) :
    (∑ d ∈ (range (2^m)).erase 0, freqCosProd m F d) =
      (∑ d ∈ range (2^m), freqCosProd m F d) - 1 := by
  rw [eq_sub_iff_add_eq, add_comm, ← add_sum_erase _ _ (mem_range.mpr (by positivity : 0 < 2^m))]
  simp [freqCosProd]

/-- The folded unsigned order-one kernel dominates its constant Fourier contribution. -/
theorem orderOne_folded_lower {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m) :
    ((2:ℝ)^F.card)⁻¹ * ((∑ d ∈ range (2^m), freqCosProd m F d)-1)^2 ≤
      ∑ d ∈ (range (2^m)).erase 0, ∑ e ∈ (range (2^m)).erase 0,
        freqCosProd m F d * freqCosProd m F e *
          freqCosProd m (range m \ F) (residue m ((d:ℤ)-e)) := by
  simpa only [inv_pow, zero_removed_mass] using kernel_lower ((range (2^m)).erase 0) F hF
    (fun d : ℕ => (d:ℤ)) (freqCosProd m F) (fun _ _ => (cos_bounds _ _ _).1)

/-- Equation (4) for the unwrapped order-one sum, with the diagonal removed before folding. -/
theorem orderOne_unsigned_off_lower {m : ℕ} (F : Finset ℕ) (hF : F ⊆ range m) :
    ((2:ℝ)^F.card)⁻¹ * ((∑ d ∈ range (2^m), freqCosProd m F d)-1)^2 - 2^F.card ≤
      ∑ h ∈ returns m 1, ∑ l ∈ (returns m 1).erase h,
        aWeight m 1 F h * aWeight m 1 F l * bCos m 1 F (h-l) := by
  let H := returns m 1
  let a := aWeight m 1 F
  let K (h l : ℤ) := a h * a l * bCos m 1 F (h-l)
  have hmass : (∑ h ∈ H, a h) = (∑ d ∈ range (2^m), freqCosProd m F d)-1 := by
    simpa only [H, a, aWeight, Nat.cast_one, mul_one, ← zero_removed_mass] using
      orderOne_fold m (freqCosProd m F)
  have htot := kernel_lower H F hF id a (fun _ hh => a_nonneg hh)
  have hfull : ((2:ℝ)^F.card)⁻¹ * ((∑ d ∈ range (2^m), freqCosProd m F d)-1)^2 ≤
      ∑ h ∈ H, ∑ l ∈ H, K h l := by
    simpa only [hmass, id_eq, inv_pow, K, bCos, Nat.cast_one, mul_one] using htot
  have hdiag : (∑ h ∈ H, K h h) ≤ 2^F.card := by
    have hb := fold_sq_le (m := m) (r := 1) (by decide) (H := returns m 1) (erase_subset _ _)
      (fun d => freqCosProd m F d ^ 2)
      (fun _ => sq_nonneg _)
    rw [freqCosProd_sq_sum m F hF] at hb
    have hzero : bCos m 1 F 0 = 1 := by simp [bCos, residue, freqCosProd]
    simpa only [H, K, a, sub_self, hzero, mul_one, aWeight, ← sq, mul_pow] using hb
  have he : (∑ h ∈ H, K h h) + (∑ h ∈ H, ∑ l ∈ H.erase h, K h l) =
      ∑ h ∈ H, ∑ l ∈ H, K h l := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun h hh => add_sum_erase H (K h) hh
  change _ ≤ ∑ h ∈ H, ∑ l ∈ H.erase h, K h l
  linarith only [he, hdiag, hfull]

/-- Exact rational rate comparison for the semiprime mask of density one seventh. -/
theorem semiprime_one_seventh_exponent_pos :
    (4849801948 : ℝ)^4 > 2^9 * (10^9 : ℝ)^4 := by norm_num

/-! ## Squared transfer and rational certificates -/

/-- Squared binary transfer operator with both weights clipped at the squared threshold. -/
noncomputable def transferOpSq (τ : ℝ) (v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  max (Real.cos (Real.pi * θ / 2)^2) (τ^2) * v (θ/2) +
    max (Real.sin (Real.pi * θ / 2)^2) (τ^2) * v ((θ+1)/2)

private theorem clip_sq (x : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (max |x| τ)^2 = max (x^2) (τ^2) := by
  rcases le_total |x| τ with h | h
  · rw [max_eq_right h, max_eq_right]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  · rw [max_eq_left h, sq_abs, max_eq_left]
    simpa only [sq_abs] using pow_le_pow_left₀ hτ h 2

open private abs_cos_shift from ShorResearch.ReadoutPhaseTransition

private theorem transfer_sq_sum_le {τ cmin cmax Λ : ℝ} {v : ℝ → ℝ} (hτ : 0 < τ) (hc : 0 < cmin)
    (hv : ∀ θ ∈ Set.Ico (0 : ℝ) 1, cmin ≤ v θ ∧ v θ ≤ cmax)
    (hΛ : 0 ≤ Λ) (hstep : ∀ θ ∈ Set.Ico (0 : ℝ) 1, transferOpSq τ v θ ≤ Λ * v θ)
    (m : ℕ) : (∑ d ∈ range (2 ^ m), ∏ s ∈ Icc 1 m,
      (max |Real.cos (Real.pi * d / 2 ^ s)| τ)^2) ≤ cmax / cmin * Λ ^ m := by
  let W (n d : ℕ) := ∏ s ∈ Icc 1 n, (max |Real.cos (Real.pi * d / 2 ^ s)| τ)^2
  have hW (n d : ℕ) : 0 ≤ W n d := prod_nonneg fun _ _ => sq_nonneg _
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
        prod_congr rfl fun s hs => congrArg (fun x : ℝ => (max x τ)^2) (abs_cos_shift (mem_Icc.mp hs).2 d)
      have hrow (d : ℕ) : W (n+1) d * v (d / 2 ^ (n+1)) +
          W (n+1) (2^n+d) * v (↑(2^n+d : ℕ) / 2 ^ (n+1)) =
          W n d * transferOpSq τ v (d / 2 ^ n) := by
        have hchild : (↑(2^n+d : ℕ) : ℝ) / 2 ^ (n+1) = (d / 2 ^ n + 1) / 2 := by
          push_cast
          rw [pow_succ]
          field_simp
          ring
        have hang : Real.pi * (↑(2^n+d : ℕ) : ℝ) / 2 ^ (n+1) =
            Real.pi * (d / 2 ^ n) / 2 + Real.pi / 2 := by
          rw [mul_div_assoc, hchild]
          ring
        have hw (i : ℕ) : W (n+1) i = W n i * (max |Real.cos (Real.pi * i / 2^(n+1))| τ)^2 :=
          prod_Icc_succ_top (by omega) _
        rw [hw, hw, hshift, hang, Real.cos_add_pi_div_two, abs_neg, hchild]
        simp only [clip_sq _ hτ.le, transferOpSq, pow_succ, ← div_div, mul_div_assoc]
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

/-- A positive super-eigenfunction bounds the second moment of the frequency-wise mask maximum. -/
theorem trimmed_sq_sum_le_of_superEigen {τ cmin cmax Λ : ℝ} {v : ℝ → ℝ}
    (hτ : 0 < τ) (hc : 0 < cmin) (hΛ : 0 ≤ Λ)
    (hv : ∀ θ ∈ Set.Ico (0:ℝ) 1, cmin ≤ v θ ∧ v θ ≤ cmax)
    (hstep : ∀ θ ∈ Set.Ico (0:ℝ) 1, transferOpSq τ v θ ≤ Λ * v θ)
    {m k : ℕ} (hk : k ≤ m) :
    (∑ d ∈ range (2^m), maxFreqCosProd m k d ^ 2) ≤ cmax/cmin * τ⁻¹^(2*k) * Λ^m := by
  have hne : ((range m).powersetCard k).Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  let W (d : ℕ) := ∏ s ∈ Icc 1 m, (max |Real.cos (Real.pi*d/2^s)| τ)^2
  calc
    _ ≤ ∑ d ∈ range (2^m), τ⁻¹^(2*k) * W d := by
      apply sum_le_sum
      intro d _
      have hp : 0 ≤ maxFreqCosProd m k d := by
        rw [maxFreqCosProd, dite_eq_left hne]
        exact (cos_bounds m d _).1.trans (le_sup' (fun F => freqCosProd m F d) hne.choose_spec)
      simpa only [mul_pow, ← pow_mul, ← prod_pow, Nat.mul_comm k 2, W] using
        pow_le_pow_left₀ hp (maxFreqCosProd_le_clipped hτ hk d) 2
    _ = τ⁻¹^(2*k) * ∑ d ∈ range (2^m), W d := (mul_sum ..).symm
    _ ≤ τ⁻¹^(2*k) * (cmax/cmin * Λ^m) := mul_le_mul_of_nonneg_left
      (transfer_sq_sum_le hτ hc hv hΛ hstep m) (by positivity)
    _ = _ := by ring

/-- The rational transfer rate in the report clears density 13/100. -/
theorem sq_transfer_threshold_gt_013 :
    (1169413719 / 10^9 : ℝ)^50 < 2^25 * (483/1000 : ℝ)^13 := by norm_num

/-- Exact integer comparison for density 13059/100000, using bounded-size rational powers. -/
theorem sq_transfer_threshold_beats_013059 :
    (1169413719 : ℝ)^100000 * 1000^26118 <
      2^50000 * (10^9 : ℝ)^100000 * 483^26118 := by
  let a : ℝ := 1169413719/10^9
  let t : ℝ := 483/1000
  let q : ℝ := 45884211/50000000
  let b : ℝ := 423577263/10^9
  have ha : a^100 ≤ (2:ℝ)^50 * t^26 * q := by norm_num [a, t, q]
  have hq : q^10 ≤ b := by norm_num [q, b]
  have hb : b^50 < t^59 := by norm_num [b, t]
  have hsmall : q^500 < t^59 := calc
    _ = (q^10)^50 := pow_mul q 10 50
    _ ≤ b^50 := pow_le_pow_left₀ (by dsimp [q]; positivity) hq _
    _ < _ := hb
  have hlast : q^1000 < t^118 := calc
    _ = (q^500)^2 := pow_mul q 500 2
    _ < (t^59)^2 := pow_lt_pow_left₀ hsmall (by dsimp [q]; positivity) (by decide)
    _ = _ := (pow_mul t 59 2).symm
  have hrate : a^100000 < (2:ℝ)^50000 * t^26118 := calc
    _ = (a^100)^1000 := pow_mul a 100 1000
    _ ≤ ((2:ℝ)^50 * t^26 * q)^1000 := pow_le_pow_left₀ (by dsimp [a]; positivity) ha _
    _ = (2:ℝ)^50000 * t^26000 * q^1000 := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    _ < (2:ℝ)^50000 * t^26000 * t^118 :=
      mul_lt_mul_of_pos_left hlast (by dsimp [t]; positivity)
    _ = _ := by rw [mul_assoc, ← pow_add]
  dsimp only [a, t] at hrate
  rw [div_pow, div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)] at hrate
  exact hrate.trans_eq (by ac_rfl)

open private cosHi endpoint_bounds bin_lt from ShorResearch.ReadoutPhaseTransition

/-- Integer super-eigenvector on the 64 equal half-open bins at threshold 12/25. -/
private def binWeight (j : ℕ) : ℕ :=
  (#[1000000, 999486, 997586, 995026, 990090, 985518, 977988, 971459,
    960476, 952083, 939405, 929244, 913011, 901232, 884093, 870820,
    850362, 835811, 815214, 799513, 784820, 782459, 774185, 771831,
    763964, 762025, 758598, 757067, 754235, 753366, 752134, 751750,
    751750, 752134, 753366, 754235, 757067, 758598, 762025, 763964,
    771831, 774185, 782459, 784820, 799513, 815214, 835811, 850362,
    870820, 884093, 901232, 913011, 929244, 939405, 952083, 960476,
    971459, 977988, 985518, 990090, 995026, 997586, 999486, 1000000] : Array ℕ).getD j 0

private theorem bin_rows : ∀ i : Fin 64, let j := i.val
    751750 ≤ binWeight j ∧ binWeight j ≤ 1000000 ∧
    (max (cosHi j) 480000000000)^2 * binWeight (j/2) +
      (max (cosHi (63-j)) 480000000000)^2 * binWeight ((j+64)/2) ≤
        1174 * 10^21 * binWeight j := by
  intro i
  fin_cases i <;> decide

/-- Piecewise constant test function for the squared operator. -/
private noncomputable def certWeight (θ : ℝ) : ℝ := binWeight ⌊64 * θ⌋₊

private theorem cert_bounds (θ : ℝ) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    751750 ≤ certWeight θ ∧ certWeight θ ≤ 1000000 := by
  obtain ⟨hl, hu, _⟩ := bin_rows ⟨_, bin_lt hθ⟩
  unfold certWeight
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

private theorem cert_step (θ : ℝ) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    transferOpSq (12/25) certWeight θ ≤ (587/500) * certWeight θ := by
  let j := ⌊64 * θ⌋₊
  have hj : j < 64 := bin_lt hθ
  have hleft : (j : ℝ) ≤ 64*θ := Nat.floor_le (by linarith [hθ.1])
  have hright : 64*θ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have angle (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
      Real.cos (Real.pi*y/2) ≤ Real.cos (Real.pi*x/2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le, Real.pi_pos])
      (by nlinarith [mul_le_mul_of_nonneg_left hxy Real.pi_pos.le])
  have nonneg (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) : 0 ≤ Real.cos (Real.pi*x/2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hx],
      by nlinarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]⟩
  have cosBound (i : ℕ) (hi : i ≤ 64) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
      (hb : (i : ℝ) ≤ 64*x) :
      max |Real.cos (Real.pi*x/2)| (12/25) ≤
        (↑(max (cosHi i) 480000000000) : ℝ) / 10^12 := by
    have h₁ := angle (i/64) x (by positivity) hx' (by linarith)
    rw [show Real.pi*(i/64)/2 = Real.pi*i/128 by ring] at h₁
    have h₂ := (endpoint_bounds i hi).2
    rw [abs_of_nonneg (nonneg x hx hx'), Nat.cast_max]
    apply max_le
    · rw [le_div_iff₀ (by norm_num), mul_comm]
      exact ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans h₂).trans (le_max_left _ _)
    · rw [le_div_iff₀ (by norm_num)]
      exact le_trans (by norm_num : (12/25 : ℝ)*10^12 ≤ (↑(480000000000 : ℕ) : ℝ)) (le_max_right _ _)
  have hcos := cosBound j (by omega) θ hθ.1 hθ.2.le hleft
  have hsin := cosBound (63-j) (by omega) (1-θ) (by linarith [hθ.2]) (by linarith [hθ.1])
    (by rw [Nat.cast_sub (by omega : j ≤ 63)]; push_cast; linarith)
  rw [show Real.pi*(1-θ)/2 = Real.pi/2 - Real.pi*θ/2 by ring, Real.cos_pi_div_two_sub] at hsin
  have hchild₀ : ⌊64*(θ/2)⌋₊ = j/2 := by
    apply (Nat.floor_eq_iff (by linarith [hθ.1])).mpr
    have h₁ : 2 * (j/2) ≤ j := by omega
    have h₂ : j+1 ≤ 2*(j/2+1) := by omega
    exact_mod_cast (show ((j/2 : ℕ) : ℝ) ≤ 64*(θ/2) ∧ 64*(θ/2) < ((j/2 : ℕ) : ℝ)+1 by
      constructor <;> linarith [show 2*((j/2 : ℕ) : ℝ) ≤ j by exact_mod_cast h₁,
        show (j : ℝ)+1 ≤ 2*(((j/2 : ℕ) : ℝ)+1) by exact_mod_cast h₂])
  have hchild₁ : ⌊64*((θ+1)/2)⌋₊ = (j+64)/2 := by
    rw [show 64*((θ+1)/2) = 64*(θ/2)+(32 : ℕ) by push_cast; ring,
      Nat.floor_add_natCast (by linarith [hθ.1]), hchild₀]
    omega
  have hr := (bin_rows ⟨j, hj⟩).2.2
  have hr' : (↑(max (cosHi j) 480000000000) : ℝ)^2 * binWeight (j/2) +
      (↑(max (cosHi (63-j)) 480000000000) : ℝ)^2 * binWeight ((j+64)/2) ≤
        1174 * 10^21 * (binWeight j : ℝ) := by exact_mod_cast hr
  unfold transferOpSq certWeight
  rw [hchild₀, hchild₁]
  change _ ≤ (587/500) * (binWeight j : ℝ)
  have hc := pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) hcos 2
  have hs := pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) hsin 2
  rw [clip_sq _ (by norm_num)] at hc hs
  have h₀ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (binWeight (j/2)))
  have h₁ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (binWeight ((j+64)/2)))
  linarith

/-- The 64-bin squared transfer estimate and its strict rate margin at density one eighth. -/
theorem sq_transfer_certified_gt_one_eighth :
    (∀ {m k : ℕ}, k ≤ m → (∑ d ∈ range (2^m), maxFreqCosProd m k d ^ 2) ≤
      (1000000/751750 : ℝ) * (12/25 : ℝ)⁻¹^(2*k) * (587/500 : ℝ)^m) ∧
      (587/500 : ℝ)^8 < 2^4 * (12/25 : ℝ)^2 := by
  refine ⟨fun hk => trimmed_sq_sum_le_of_superEigen (by norm_num) (by norm_num) (by norm_num)
    cert_bounds cert_step hk, ?_⟩
  norm_num

/-! ## Adaptive transcript chi-square -/

/-- Pearson chi-square of the depth-k transcript against the uniform transcript law. -/
noncomputable def _root_.ShorResearch.ScatteredReadout.AdaptiveTree.leafChiSq {m k : ℕ} (T : AdaptiveTree m k) (p : ℕ → ℝ) : ℝ :=
  2^k * ∑ ℓ : Fin k → Bool, (T.leafProb p ℓ - (2:ℝ)⁻¹^k)^2

/-- The set of masks actually completed by leaves of the tree. -/
def _root_.ShorResearch.ScatteredReadout.AdaptiveTree.distinctMasks {m k : ℕ} (T : AdaptiveTree m k) : Finset (Finset ℕ) :=
  univ.image fun ℓ => (T.leafPattern ℓ).1

namespace AdaptiveTree

export ShorResearch.ScatteredReadout.AdaptiveTree (leafChiSq distinctMasks)

end AdaptiveTree

open private AdaptiveTree.leafPattern_card AdaptiveTree.leafPattern_trues_subset
  from ShorResearch.ScatteredReadout

/-- The number of completed masks is bounded by the number of transcripts. -/
theorem distinctMasks_card_le {m k : ℕ} (T : AdaptiveTree m k) :
    T.distinctMasks.card ≤ 2^k := by
  simpa only [AdaptiveTree.distinctMasks, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] using card_image_le (s := univ) (f := fun ℓ => (T.leafPattern ℓ).1)

/-- Grouping by completed mask transfers any uniform marginal chi-square bound to a tree. -/
theorem tree_chiSq_le_distinct_masks_mul_max {m k : ℕ} (T : AdaptiveTree m k) (hT : T.IsDistinct)
    (p : ℕ → ℝ) {M : ℝ} (hM : ∀ F ∈ T.distinctMasks, marginalChiSq m p F ≤ M) :
    T.leafChiSq p ≤ T.distinctMasks.card * M := by
  let mask (ℓ : Fin k → Bool) := (T.leafPattern ℓ).1
  let val (ℓ : Fin k → Bool) := (T.leafPattern ℓ).2
  let loss (ℓ : Fin k → Bool) := (T.leafProb p ℓ - (2:ℝ)⁻¹^k)^2
  have hm (ℓ : Fin k → Bool) (_ : ℓ ∈ univ) : mask ℓ ∈ T.distinctMasks :=
    mem_image_of_mem _ (mem_univ ℓ)
  change 2^k * ∑ ℓ, loss ℓ ≤ _
  rw [← sum_fiberwise_of_maps_to hm loss, mul_sum]
  calc
    _ ≤ ∑ F ∈ T.distinctMasks, marginalChiSq m p F := by
      apply sum_le_sum
      intro F hF
      obtain ⟨leaf, _, hleaf⟩ := mem_image.mp hF
      have hc : F.card = k := hleaf ▸ AdaptiveTree.leafPattern_card T hT leaf
      rw [marginalChiSq, hc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      let fiber := univ.filter fun ℓ => mask ℓ = F
      let L (V : Finset ℕ) := (marginalProb m p F V - (2:ℝ)⁻¹^k)^2
      have hmF {ℓ : Fin k → Bool} (hℓ : ℓ ∈ fiber) : mask ℓ = F := (mem_filter.mp hℓ).2
      calc
        _ = ∑ ℓ ∈ fiber, L (val ℓ) := by
          apply sum_congr rfl
          intro ℓ hℓ
          have hv : val ℓ ⊆ F := hmF hℓ ▸ AdaptiveTree.leafPattern_trues_subset T ℓ
          simp only [loss, L, T.leafProb_eq_cylinder_sum p hT, marginal_cylinder m p hv]
          rw [← hmF hℓ]
        _ = ∑ V ∈ fiber.image val, L V := (sum_image fun i hi j hj h => T.leafPattern_injective hT
          (Prod.ext ((hmF hi).trans (hmF hj).symm) h)).symm
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
          exact image_subset_iff.mpr fun ℓ hℓ =>
            mem_powerset.mpr (hmF hℓ ▸ AdaptiveTree.leafPattern_trues_subset T ℓ)
    _ ≤ _ := by simpa using sum_le_sum hM

#print axioms digitDiff_support_inter_eq_zero
#print axioms cosSq_complement_convolution_eq_one
#print axioms cosSq_pair_kernel_sum_eq_two_pow
#print axioms orderOne_fold
#print axioms return_pair_sq_le_diagonal_on
#print axioms return_pair_sq_le_diagonal
#print axioms mem_raySet_iff
#print axioms primitive_slope_off_le_diagonal
#print axioms primitive_slope_family_le_diagonal
#print axioms orderOne_folded_lower
#print axioms orderOne_unsigned_off_lower
#print axioms semiprime_one_seventh_exponent_pos
#print axioms trimmed_sq_sum_le_of_superEigen
#print axioms sq_transfer_threshold_gt_013
#print axioms sq_transfer_threshold_beats_013059
#print axioms sq_transfer_certified_gt_one_eighth
#print axioms distinctMasks_card_le
#print axioms tree_chiSq_le_distinct_masks_mul_max

end ShorResearch.OffDiagonalStructure
