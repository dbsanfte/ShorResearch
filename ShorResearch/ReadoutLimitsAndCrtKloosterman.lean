import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Scattered readout, CRT divisor counts and factor-pair obstructions

The Fourier convention uses the positive exponential for both the unit graph and
the box indicators. Evaluating the indicators at negative frequencies gives the
count in the original box.
-/

namespace ShorResearch.ReadoutLimitsAndCrtKloosterman

open Finset

/-- The two queried branches retain total squared amplitude one for every shift. -/
theorem shifted_queried_branch_sq_sum_one (x d : ℝ) :
    Real.cos (Real.pi * (x - d)) ^ 2 + Real.cos (Real.pi * (x - d + 1/2)) ^ 2 = 1 := by
  rw [show Real.pi * (x - d + 1/2) = Real.pi * (x - d) + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, neg_sq, add_comm, Real.sin_sq_add_cos_sq]

/-- Pairing a decreasing nonnegative vector with the reciprocal square roots of
the ranks bounds its Euclidean norm from below. -/
theorem sorted_decreasing_harmonic_ge_l2 {M : ℕ} (u : Fin M → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hs : Antitone u) :
    Real.sqrt (∑ j, u j ^ 2) ≤ ∑ j, u j / Real.sqrt ((j.val : ℝ) + 1) := by
  let L := Real.sqrt (∑ j, u j ^ 2)
  have hL : L ^ 2 = ∑ j, u j ^ 2 := Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg (u j))
  have bound (j : Fin M) : u j * Real.sqrt ((j.val : ℝ) + 1) ≤ L := by
    have prefixBound : ((j.val : ℝ) + 1) * u j ^ 2 ≤ ∑ i, u i ^ 2 := calc
      _ = ∑ _i ∈ Iic j, u j ^ 2 := by simp [Fin.card_Iic]
      _ ≤ ∑ i ∈ Iic j, u i ^ 2 := sum_le_sum fun i hi =>
        pow_le_pow_left₀ (hu j) (hs (mem_Iic.mp hi)) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg (u i)
    apply (sq_le_sq₀ (mul_nonneg (hu j) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), hL, mul_comm]
    exact prefixBound
  by_cases hz : L = 0
  · change L ≤ _
    rw [hz]
    exact sum_nonneg fun j _ => div_nonneg (hu j) (Real.sqrt_nonneg _)
  have hp : 0 < L := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
  change L ≤ _
  apply le_of_mul_le_mul_left _ hp
  rw [← sq, hL, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  simpa only [sq, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left (bound j) (hu j)

/-- Cauchy–Schwarz with the harmonic weights bounds the sum of all pairings
in a family of decreasing, nonnegative rows. -/
theorem sorted_pairing_matrix_harmonic_lower {K M : ℕ} (u : Fin K → Fin M → ℝ)
    (hu : ∀ z j, 0 ≤ u z j) (hs : ∀ z, Antitone (u z)) :
    (∑ z, Real.sqrt (∑ j, u z j ^ 2)) ^ 2 ≤
      (∑ j : Fin M, 1 / ((j.val : ℝ) + 1)) * ∑ z, ∑ w, ∑ j, u z j * u w j := by
  let v (j : Fin M) := (Real.sqrt ((j.val : ℝ) + 1))⁻¹
  have hv (j : Fin M) : v j ^ 2 = 1 / ((j.val : ℝ) + 1) := by
    simp [v, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (j.val : ℝ) + 1)]
  have rows : (∑ z, Real.sqrt (∑ j, u z j ^ 2)) ≤ ∑ j, v j * ∑ z, u z j := calc
    _ ≤ ∑ z, ∑ j, u z j / Real.sqrt ((j.val : ℝ) + 1) :=
      sum_le_sum fun z _ => sorted_decreasing_harmonic_ge_l2 _ (hu z) (hs z)
    _ = _ := by rw [sum_comm]; simp [v, mul_sum, div_eq_inv_mul]
  have gram : (∑ j, (∑ z, u z j) ^ 2) = ∑ z, ∑ w, ∑ j, u z j * u w j := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have cs := sum_mul_sq_le_sq_mul_sq univ v (fun j => ∑ z, u z j)
  simp only [hv, gram] at cs
  exact (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) rows 2).trans cs

/-- Jensen's inequality for the logarithm gives an affine lower bound in the
Rényi exponent, valid for any strictly positive trial distribution. -/
theorem renyi_gibbs_affine_lower {ι : Type*} [Fintype ι] (ν P : ι → ℝ)
    (hν : ∀ j, 0 < ν j) (hprob : ∑ j, ν j = 1) (hP : ∀ j, 0 < P j) (s : ℝ) :
    -(∑ j, ν j * Real.log (ν j)) + s * ∑ j, ν j * Real.log (P j) ≤
      Real.log (∑ j, P j ^ s) := by
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun j _ => (hν j).le) hprob (p := fun j => P j ^ s / ν j)
    (fun j _ => div_pos (Real.rpow_pos_of_pos (hP j) s) (hν j))
  simp only [smul_eq_mul, mul_div_cancel₀ _ (hν _).ne', Real.log_div
    (Real.rpow_pos_of_pos (hP _) s).ne' (hν _).ne', Real.log_rpow (hP _)] at hj
  convert hj using 1
  rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Directed one-block potential bounds telescope along a word in execution order.
The empty word ends at its initial block. Positivity of the potentials is unnecessary. -/
theorem directed_potential_telescope {α ι : Type*} (len : α → ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (U : α → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hU : ∀ b, Monotone (U b))
    (f : α → ι → ℝ) (hstep : ∀ a b, U b (f a) ≤ ρ ^ len b • f b)
    (a₀ : α) (w : List α) :
    w.foldl (fun g b => U b g) (f a₀) ≤ ρ ^ (w.map len).sum • f (w.getLastD a₀) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
      List.getLastD_concat, pow_add, mul_smul]
    exact ((hU b ih).trans_eq ((U b).map_smul _ _)).trans
      (smul_le_smul_of_nonneg_left (hstep _ b) (pow_nonneg hρ.le _))

/-! ## Fourier counting on the unit graph -/

/-- The additive character sending the residue of one to the positive complex
exponential of angle `2π/P`. -/
noncomputable def residuePhase (P : ℕ) [NeZero P] : AddChar (ZMod P) ℂ :=
  AddChar.zmodChar P (Complex.isPrimitiveRoot_exp P (NeZero.ne P)).pow_eq_one

/-- The unnormalized Kloosterman sum over the invertible residue classes. -/
noncomputable def kloostermanSum (P : ℕ) [NeZero P] (a b : ZMod P) : ℂ :=
  ∑ x : (ZMod P)ˣ, residuePhase P (a * (x : ZMod P) + b * (↑x⁻¹ : ZMod P))

/-- The positive-frequency, unnormalized transform of a finite set indicator. -/
noncomputable def indicatorDft (P : ℕ) [NeZero P] (S : Finset (ZMod P)) (u : ZMod P) : ℂ :=
  ∑ x ∈ S, residuePhase P (u * x)

/-- Number of pairs in the box whose product is the target and whose first
coordinate is invertible modulo the modulus. -/
noncomputable def unitDivisorCount {P : ℕ} [NeZero P] (N : ZMod P) (I J : Finset (ZMod P)) : ℕ :=
  ((I ×ˢ J).filter (fun xy => IsUnit xy.1 ∧ xy.1 * xy.2 = N)).card

/-- Displacement from a box point to a point on the modular unit graph. -/
def graphBoxOffset {P : ℕ} (N : ZMod P) (t : (ZMod P)ˣ × (ZMod P × ZMod P)) :
    ZMod P × ZMod P := ((t.1 : ZMod P) - t.2.1, N * (↑t.1⁻¹ : ZMod P) - t.2.2)

private noncomputable def planePhase {P : ℕ} [NeZero P] (k t : ZMod P × ZMod P) : ℂ :=
  residuePhase P (k.1 * t.1 + k.2 * t.2)

private theorem plane_orthogonal {P : ℕ} [NeZero P] (t : ZMod P × ZMod P) :
    ∑ k, planePhase k t = if t = 0 then (P : ℂ) ^ 2 else 0 := by
  have prim := AddChar.zmodChar_primitive_of_primitive_root P
    (Complex.isPrimitiveRoot_exp P (NeZero.ne P))
  change (residuePhase P).IsPrimitive at prim
  rw [Fintype.sum_prod_type]
  simp only [planePhase, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul,
    AddChar.sum_mulShift _ prim, ZMod.card]
  rcases t with ⟨x, y⟩
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, Prod.ext_iff, sq]

private theorem box_spectrum {P : ℕ} [NeZero P] (N : ZMod P) (I J : Finset (ZMod P))
    (k : ZMod P × ZMod P) :
    indicatorDft P I (-k.1) * indicatorDft P J (-k.2) * kloostermanSum P k.1 (k.2 * N) =
      ∑ t ∈ univ ×ˢ (I ×ˢ J), planePhase k (graphBoxOffset N t) := by
  rw [mul_comm _ (kloostermanSum ..)]
  simp only [indicatorDft, kloostermanSum, sum_product]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold planePhase graphBoxOffset
  simp only [← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem zero_offset_count {P : ℕ} [NeZero P] (N : ZMod P) (I J : Finset (ZMod P)) :
    ((univ ×ˢ (I ×ˢ J)).filter (fun t => graphBoxOffset N t = 0)).card =
      unitDivisorCount N I J := by
  classical
  unfold unitDivisorCount
  have mem (x : (ZMod P)ˣ) (v : ZMod P × ZMod P) :
      (x, v) ∈ (univ ×ˢ (I ×ˢ J)).filter (fun t => graphBoxOffset N t = 0) ↔
        v ∈ I ×ˢ J ∧ (x : ZMod P) = v.1 ∧ N * (↑x⁻¹ : ZMod P) = v.2 := by
    simp [graphBoxOffset, Prod.ext_iff, sub_eq_zero, and_assoc]
  apply card_bij (fun t _ => t.2)
  · rintro ⟨x,v⟩ ht
    obtain ⟨hv, hx, hy⟩ := (mem x v).mp ht
    exact mem_filter.mpr ⟨hv, hx ▸ x.isUnit, by rw [← hx, ← hy]; simp [mul_left_comm]⟩
  · rintro ⟨x,v⟩ hx ⟨y,w⟩ hy rfl
    have he := ((mem x v).mp hx).2.1.trans ((mem y v).mp hy).2.1.symm
    exact congrArg (fun u => (u,v)) (Units.ext he)
  · intro v hv
    obtain ⟨hv, hu, hprod⟩ := mem_filter.mp hv
    refine ⟨(hu.unit,v), (mem _ _).mpr ⟨hv, hu.unit_spec, ?_⟩, rfl⟩
    calc
      _ = ((hu.unit : ZMod P) * v.2) * (↑hu.unit⁻¹ : ZMod P) := by rw [hu.unit_spec, hprod]
      _ = _ := by rw [mul_right_comm, Units.mul_inv, one_mul]

/-- Fourier orthogonality counts the intersection of a box with the unit graph.
The modulus may be one, and the target may be a nonunit. -/
theorem crt_kloosterman_divisor_count {P : ℕ} [NeZero P] (N : ZMod P)
    (I J : Finset (ZMod P)) :
    (P : ℂ) ^ 2 * unitDivisorCount N I J =
      ∑ u, ∑ v, indicatorDft P I (-u) * indicatorDft P J (-v) * kloostermanSum P u (v * N) := by
  classical
  rw [← Fintype.sum_prod_type', ← zero_offset_count]
  simp_rw [box_spectrum N I J]
  rw [sum_comm]
  simp only [plane_orthogonal, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

private theorem phase_mul_conj {P : ℕ} [NeZero P] (k x y : ZMod P × ZMod P) :
    planePhase k x * starRingEnd ℂ (planePhase k y) = planePhase k (x - y) := by
  have conj (z : ZMod P) : starRingEnd ℂ (residuePhase P z) = residuePhase P (-z) := by
    rw [AddChar.starComp_apply (by rw [ringChar.eq (ZMod P) P]; exact NeZero.pos P)]
    rfl
  unfold planePhase
  rw [conj, ← AddChar.map_add_eq_mul]
  congr 1
  change _ = k.1 * (x.1 - y.1) + k.2 * (x.2 - y.2)
  ring

private theorem offset_parseval {P : ℕ} [NeZero P] {ι : Type*} (T : Finset ι)
    (δ : ι → ZMod P × ZMod P) :
    (∑ k, ‖∑ t ∈ T, planePhase k (δ t)‖ ^ 2) =
      (P : ℝ) ^ 2 * ((T ×ˢ T).filter (fun a => δ a.1 = δ a.2)).card := by
  have moment (k : ZMod P × ZMod P) :
      ((‖∑ t ∈ T, planePhase k (δ t)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ T ×ˢ T, planePhase k (δ a.1 - δ a.2) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum, sum_product]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => phase_mul_conj _ _ _
  have total : ∑ k, ((‖∑ t ∈ T, planePhase k (δ t)‖ ^ 2 : ℝ) : ℂ) =
      (P : ℂ) ^ 2 * ((T ×ˢ T).filter (fun a => δ a.1 = δ a.2)).card := by
    simp_rw [moment]
    rw [sum_comm]
    simp only [plane_orthogonal, sub_eq_zero, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast total

/-- The complex variance of one uniformly sampled Fourier summand, centered
at the exact unit divisor count. -/
noncomputable def kloostermanSamplingVariance {P : ℕ} [NeZero P] (N : ZMod P)
    (I J : Finset (ZMod P)) : ℝ :=
  (∑ k : ZMod P × ZMod P, ‖indicatorDft P I (-k.1) * indicatorDft P J (-k.2) *
    kloostermanSum P k.1 (k.2 * N) - unitDivisorCount N I J‖ ^ 2) / (P : ℝ) ^ 2

/-- The exact sampling variance counts ordered pairs of graph-to-box
displacements that coincide away from zero. This difference-count formula
holds for arbitrary boxes, including translated intervals. -/
theorem kloosterman_sampling_variance_eq_collisions {P : ℕ} [NeZero P] (N : ZMod P)
    (I J : Finset (ZMod P)) :
    let T := (univ ×ˢ (I ×ˢ J)).filter (fun t => graphBoxOffset N t ≠ 0)
    kloostermanSamplingVariance N I J =
      ((T ×ˢ T).filter (fun a => graphBoxOffset N a.1 = graphBoxOffset N a.2)).card := by
  intro T
  let B := (univ : Finset (ZMod P)ˣ) ×ˢ (I ×ˢ J)
  let δ := graphBoxOffset N
  have centered (k : ZMod P × ZMod P) :
      indicatorDft P I (-k.1) * indicatorDft P J (-k.2) * kloostermanSum P k.1 (k.2 * N)
        - unitDivisorCount N I J = ∑ t ∈ T, planePhase k (δ t) := by
    rw [box_spectrum]
    have zeroSum : ∑ t ∈ B.filter (fun t => δ t = 0), planePhase k (δ t) =
        (unitDivisorCount N I J : ℂ) := calc
      _ = ∑ _t ∈ B.filter (fun t => δ t = 0), (1 : ℂ) := by
        refine sum_congr rfl fun t ht => ?_
        rw [(mem_filter.mp ht).2]
        simp [planePhase]
      _ = _ := by simp [B, δ, zero_offset_count]
    have splitSum := sum_filter_add_sum_filter_not B (fun t => δ t = 0) (fun t => planePhase k (δ t))
    rw [zeroSum] at splitSum
    exact sub_eq_of_eq_add (splitSum.symm.trans (add_comm ..))
  unfold kloostermanSamplingVariance
  simp_rw [centered]
  rw [offset_parseval, mul_div_cancel_left₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne P)))]

/-- Keeping just the diagonal collision for every nonzero displacement gives a
lower bound on the variance in terms of the box size and Euler's totient. -/
theorem kloosterman_sampling_variance_lower {P : ℕ} [NeZero P] (N : ZMod P)
    (I J : Finset (ZMod P)) :
    (P.totient : ℝ) * (I.card * J.card : ℕ) ≤
      kloostermanSamplingVariance N I J + unitDivisorCount N I J := by
  rw [kloosterman_sampling_variance_eq_collisions]
  let B := (univ : Finset (ZMod P)ˣ) ×ˢ (I ×ˢ J)
  let T := B.filter (fun t => graphBoxOffset N t ≠ 0)
  have diag : T.card ≤ ((T ×ˢ T).filter
      (fun a => graphBoxOffset N a.1 = graphBoxOffset N a.2)).card :=
    card_le_card_of_injOn (fun t => (t,t)) (fun _ ht => mem_filter.mpr ⟨mk_mem_product ht ht, rfl⟩)
      (fun _ _ _ _ he => congrArg Prod.fst he)
  have hcard := card_filter_add_card_filter_not (s := B) (fun t => graphBoxOffset N t = 0)
  change _ + T.card = B.card at hcard
  simp only [B, zero_offset_count, card_product, card_univ, ZMod.card_units_eq_totient] at hcard
  have lower := Nat.add_le_add_right diag (unitDivisorCount N I J)
  rw [add_comm T.card, hcard] at lower
  exact_mod_cast lower

private theorem residuePhase_nat {P : ℕ} [NeZero P] (n : ℕ) :
    residuePhase P n = Complex.exp (n * (2 * Real.pi * Complex.I / P)) := by
  rw [residuePhase, AddChar.zmodChar_apply', ← Complex.exp_nat_mul]

private theorem phase_crt {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (z : ZMod (m*n)) :
    let E := ZMod.chineseRemainder hc
    residuePhase (m*n) z =
      residuePhase m ((n : ZMod m)⁻¹ * (E z).1) * residuePhase n ((m : ZMod n)⁻¹ * (E z).2) := by
  intro E
  let r := ((n : ZMod m)⁻¹ * (E z).1).val
  let s := ((m : ZMod n)⁻¹ * (E z).2).val
  have crt : ((n*r + m*s : ℕ) : ZMod (m*n)) = z := by
    apply E.injective
    rw [map_natCast]
    apply Prod.ext
    · change ((n*r + m*s : ℕ) : ZMod m) = _
      simp [r, Nat.cast_add, Nat.cast_mul, ← mul_assoc, ZMod.coe_mul_inv_eq_one n hc.symm]
    · change ((n*r + m*s : ℕ) : ZMod n) = _
      simp [s, Nat.cast_add, Nat.cast_mul, ← mul_assoc, ZMod.coe_mul_inv_eq_one m hc]
  calc
    _ = residuePhase (m*n) ((n*r + m*s : ℕ) : ZMod (m*n)) := congrArg _ crt.symm
    _ = residuePhase m (r : ZMod m) * residuePhase n (s : ZMod n) := by
      rw [residuePhase_nat, residuePhase_nat, residuePhase_nat, ← Complex.exp_add]
      congr 1
      push_cast
      have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      field_simp [hm, hn]
    _ = _ := by simp [r, s]

/-- The Kloosterman sum splits over coprime moduli with both local arguments
twisted by the inverse of the complementary modulus. -/
theorem kloosterman_crt_multiplicative {m n : ℕ} [NeZero m] [NeZero n]
    (hc : m.Coprime n) (a b : ZMod (m*n)) :
    let E := ZMod.chineseRemainder hc
    let h₁ := (n : ZMod m)⁻¹
    let h₂ := (m : ZMod n)⁻¹
    kloostermanSum (m*n) a b =
      kloostermanSum m (h₁ * (E a).1) (h₁ * (E b).1) *
      kloostermanSum n (h₂ * (E a).2) (h₂ * (E b).2) := by
  intro E h₁ h₂
  let U := (Units.mapEquiv E.toMulEquiv).trans MulEquiv.prodUnits
  unfold kloostermanSum
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv U.toEquiv
  intro x
  rw [phase_crt hc]
  change residuePhase m (h₁ * (E _).1) * residuePhase n (h₂ * (E _).2) = _
  simp only [map_add, map_mul, Prod.fst_add, Prod.fst_mul, Prod.snd_add, Prod.snd_mul,
    mul_add, ← mul_assoc]
  rfl

/-! ## The support of a semiprime product matrix -/

private theorem proper_factor_pairs {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : 1 < x) (hy : 1 < y) :
    x * y = p * q ↔ (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  constructor
  · intro h
    have left {r s : ℕ} (hs : 1 < s) (he : r * s = p * q) (hd : p ∣ r) :
        r = p ∧ s = q := by
      obtain ⟨k, rfl⟩ := hd
      rw [mul_assoc, mul_left_cancel_iff_of_pos hp.pos] at he
      have hsq := (Nat.dvd_prime hq).mp (show s ∣ q from he ▸ dvd_mul_left s k)
      have : s = q := hsq.resolve_left (by omega)
      subst s
      have hk : k = 1 := by nlinarith [hq.pos]
      simp [hk]
    rcases hp.dvd_or_dvd (h ▸ dvd_mul_right p q) with hd | hd
    · exact Or.inl (left hy h hd)
    · exact Or.inr (left hx ((mul_comm y x).trans h) hd).symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mul_comm _ _

/-- The fixed-product matrix on the proper factor interval has two supported
ordered pairs, and rank two over every field. -/
theorem divisor_matrix_rank_eq_count (F : Type*) [Field F] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    let S := Ioo 1 (p * q)
    let A : Matrix S S F := fun x y => if x.val * y.val = p * q then 1 else 0
    let support := (S ×ˢ S).filter (fun xy => xy.1 * xy.2 = p * q)
    support = {(p, q), (q, p)} ∧ support.card = 2 ∧ A.rank = 2 := by
  classical
  intro S A support
  have hP : p ∈ S := mem_Ioo.mpr ⟨hp.one_lt, by nlinarith [hp.pos, hq.one_lt]⟩
  have hQ : q ∈ S := mem_Ioo.mpr ⟨hq.one_lt, by nlinarith [hq.pos, hp.one_lt]⟩
  let P : S := ⟨p, hP⟩
  let Q : S := ⟨q, hQ⟩
  have hne : P ≠ Q := fun he => hpq.ne (congrArg Subtype.val he)
  have hsupp : support = {(p, q), (q, p)} := by
    ext ⟨x,y⟩
    simp only [support, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩, he⟩
      exact (proper_factor_pairs hp hq (mem_Ioo.mp hx).1 (mem_Ioo.mp hy).1).mp he
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨⟨hP,hQ⟩, rfl⟩
      · exact ⟨⟨hQ,hP⟩, mul_comm _ _⟩
  refine ⟨hsupp, ?_, ?_⟩
  · rw [hsupp, card_pair (fun he => hpq.ne (congrArg Prod.fst he))]
  · let d (x : S) : F := if x ∈ ({P,Q} : Finset S) then 1 else 0
    have diagonal : A.submatrix (Equiv.refl _) (Equiv.swap P Q) = Matrix.diagonal d := by
      ext x y
      have pairs := proper_factor_pairs hp hq (mem_Ioo.mp x.prop).1
        (mem_Ioo.mp ((Equiv.swap P Q) y).prop).1
      change (if x.val * ((Equiv.swap P Q) y).val = p * q then (1 : F) else 0) = _
      simp only [pairs]
      change (if (x.val = P.val ∧ ((Equiv.swap P Q) y).val = Q.val) ∨
        (x.val = Q.val ∧ ((Equiv.swap P Q) y).val = P.val) then (1 : F) else 0) = _
      simp only [← Subtype.ext_iff, Matrix.diagonal_apply, d, mem_insert, mem_singleton]
      simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, Equiv.swap_apply_left]
      split_ifs <;> grind
    rw [← Matrix.rank_submatrix A (Equiv.refl _) (Equiv.swap P Q), diagonal, Matrix.rank_diagonal]
    have hs : (univ.filter fun x : S => d x ≠ 0) = {P,Q} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, d]
      split_ifs <;> simp_all
    rw [Fintype.card_subtype, hs, card_pair hne]

/-! ## Proper diagonal ambiguous forms -/

/-- The ordered coprime coefficients of a proper diagonal form of discriminant
`-4pq` are exactly the smaller and larger prime, respectively. -/
theorem ambiguous_form_factor_bijection {p q a c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    (1 < a ∧ a < c ∧ a.Coprime c ∧ a * c = p * q) ↔
      (a, c) = (min p q, max p q) := by
  have hcop := (Nat.coprime_primes hp hq).mpr hne
  constructor
  · rintro ⟨ha, hac, _, he⟩
    rcases (proper_factor_pairs hp hq ha (ha.trans hac)).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [min_eq_left hac.le, max_eq_right hac.le]
    · simp [min_eq_right hac.le, max_eq_left hac.le]
  · intro h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [min_eq_left hlt.le, max_eq_right hlt.le, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp.one_lt, hlt, hcop, rfl⟩
    · simp only [min_eq_right hgt.le, max_eq_left hgt.le, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hq.one_lt, hgt, hcop.symm, mul_comm _ _⟩

/-! ## A Boolean multiplier obstruction -/

/-- On two three-bit registers with product 15, no affine multiplier of the
product equation yields the true factor-sum equation on the entire Boolean cube. -/
theorem no_affine_multiplier_fifteen :
    let bit (x : Bool) : ℚ := if x then 1 else 0
    let val (x : Fin 3 → Bool) := ∑ i, (2 : ℚ) ^ i.val * bit (x i)
    ¬ ∃ (c : ℚ) (a b : Fin 3 → ℚ), ∀ x y : Fin 3 → Bool,
      val x + val y - 8 = (val x * val y - 15) *
        (c + ∑ i, a i * bit (x i) + ∑ i, b i * bit (y i)) := by
  intro bit val
  rintro ⟨c, a, b, h⟩
  let z : Fin 3 → Bool := fun _ => false
  let e : Fin 3 → Bool := fun i => decide (i = 0)
  have h00 := h z z
  have h01 := h z e
  have h10 := h e z
  have h11 := h e e
  norm_num [z, e, val, bit, Fin.sum_univ_succ] at h00 h01 h10 h11
  linarith

#print axioms shifted_queried_branch_sq_sum_one
#print axioms sorted_decreasing_harmonic_ge_l2
#print axioms sorted_pairing_matrix_harmonic_lower
#print axioms renyi_gibbs_affine_lower
#print axioms directed_potential_telescope
#print axioms crt_kloosterman_divisor_count
#print axioms kloosterman_sampling_variance_eq_collisions
#print axioms kloosterman_sampling_variance_lower
#print axioms kloosterman_crt_multiplicative
#print axioms divisor_matrix_rank_eq_count
#print axioms ambiguous_form_factor_bijection
#print axioms no_affine_multiplier_fifteen

end ShorResearch.ReadoutLimitsAndCrtKloosterman
