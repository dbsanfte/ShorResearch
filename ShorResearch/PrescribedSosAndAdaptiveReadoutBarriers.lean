import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Prescribed-target SOS and adaptive readout bounds

The Boolean slice uses squarefree monomials indexed by subsets of four variables.
Union of supports implements multiplication under the relations `zᵢ² = zᵢ`.
-/

namespace ShorResearch

open Finset

/-! ## Prefix motion, binary carries and signed certificates -/

theorem sos_tangent_grid_identity (a b h X α s j : ℚ) :
    (a + j * s) * (b - α * j * s + h) - X =
      a * (b + h) - X + j * s * (b + h - α * a) - α * (j * s) ^ 2 := by
  ring

theorem sos_binary_branch_dichotomy {t W p u v : ℚ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hv : 0 ≤ v)
    (hu : u ≤ (W - 1) * (1 - p)) (he0 : u = t * (1 - p))
    (he1 : W * p + v = t * p) : p = 0 ∨ p = 1 := by
  by_cases h : t < W
  · left
    by_contra hn
    have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hn)
    nlinarith [mul_pos (sub_pos.mpr h) hp']
  · right
    by_contra hn
    have hp' : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hn)
    have h' : 0 < t - (W - 1) := by linarith
    nlinarith [mul_pos h' hp']

theorem sos_endpoint_product_identity (m u v δ : ℚ) :
    (u + v) * ((m + u) * (m + v) - (m ^ 2 + δ)) =
      m * ((u + v) * (u + v - 2)) + (2 * m - δ) * (u + v) + u ^ 2 * v + u * v ^ 2 := by
  ring

theorem sos_signed_walsh_certificate_refutation {ι : Type*} (s : Finset ι) (r y : ι → ℚ)
    (c v : ℚ) (hy : ∀ i ∈ s, |y i| ≤ 1) (hv : 0 ≤ v)
    (he : c = v + ∑ i ∈ s, r i * y i) (hr : (∑ i ∈ s, |r i|) < -c) : False := by
  have h := sum_le_sum (s := s) (fun i hi =>
    show -(r i * y i) ≤ |r i| from
      (neg_le_abs _).trans (by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_left (hy i hi) (abs_nonneg (r i))))
  rw [sum_neg_distrib] at h
  linarith

theorem sos_collision_lane_span_bound (m L k d : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hmarks : (2 * d - 2) * k + 1 ≤ m) (hspan : m * (m - 1) ≤ 2 * L * k) :
    (2 * d - 2) ^ 2 * k ≤ 2 * L := by
  let b := 2 * d - 2
  change b * k + 1 ≤ m at hmarks
  have hb : 0 < b := by dsimp [b]; omega
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    b ^ 2 * k * k = (b * k) * (b * k) := by ring
    _ ≤ m * (b * k) := (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hb hk)).le
    _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
    _ ≤ 2 * L * k := hspan

theorem sos_prescribed_margin_pos (a M G sSq : ℚ) (hM : 0 < M)
    (ha : (1 + G ^ 2) * M < a) (hs : 0 < sSq) :
    0 < (1 / M - G ^ 2 / (a - M)) * sSq := by
  have hgap : 0 < a - M := by nlinarith [mul_nonneg (sq_nonneg G) hM.le]
  apply mul_pos (sub_pos.mpr ((div_lt_div_iff₀ hgap hM).mpr ?_)) hs
  linarith

/-! ## Degree-four pseudoexpectation for the slice of weight 3/2 -/

/-- The moment of a squarefree monomial depends only on its cardinality. -/
def sosLocalSliceFourMoment (s : Finset (Fin 4)) : ℚ :=
  match s.card with
  | 0 => 1
  | 1 => 3 / 8
  | 2 => 1 / 16
  | 3 => -1 / 64
  | _ => 3 / 128

/-- Linear extension of the moments to Boolean multilinear polynomials. -/
noncomputable def sosLocalSliceFourExpectation : (Finset (Fin 4) →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ sosLocalSliceFourMoment

theorem sos_local_slice_four_moments (s : Finset (Fin 4)) :
    sosLocalSliceFourExpectation (Finsupp.single s 1) = sosLocalSliceFourMoment s := by
  simp [sosLocalSliceFourExpectation]

/-- The product of the monomial on `s` with the equation `2 * ∑ zᵢ - 3`. -/
noncomputable def sosLocalSliceFourLocalizer (s : Finset (Fin 4)) : Finset (Fin 4) →₀ ℚ :=
  (2 : ℚ) • (∑ i : Fin 4, Finsupp.single (insert i s) 1) - (3 : ℚ) • Finsupp.single s 1

/-- All monomial multiples of the slice equation through total degree four vanish.
The empty support, singletons and pairs give the constant, linear and quadratic tests. -/
theorem sos_local_slice_four_eq_zero (s : Finset (Fin 4)) (hs : s.card ≤ 3) :
    sosLocalSliceFourExpectation (sosLocalSliceFourLocalizer s) = 0 := by
  simp only [sosLocalSliceFourLocalizer, map_sub, map_smul, map_sum,
    sos_local_slice_four_moments, smul_eq_mul]
  exact (by decide +kernel : ∀ t : Finset (Fin 4), t.card ≤ 3 →
    2 * (∑ i : Fin 4, sosLocalSliceFourMoment (insert i t)) - 3 * sosLocalSliceFourMoment t = 0) s hs

/-- Supports in degree order, with the six quadratic monomials in lexicographic order. -/
def sosLocalSliceFourBasis : Fin 11 → Finset (Fin 4) :=
  ![∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]

/-- Each entry is the pseudoexpectation of the product of its two basis monomials. -/
def sosLocalSliceFourMatrix (p q : Fin 11) : ℚ :=
  sosLocalSliceFourMoment (sosLocalSliceFourBasis p ∪ sosLocalSliceFourBasis q)

-- Columns are the constant, the three balanced singleton contrasts, and two
-- contrasts among the three ways of partitioning the variables into opposite pairs.
private def sliceContrast : Fin 11 → Fin 6 → ℚ :=
  ![![16, 0, 0, 0, 0, 0],
    ![6, 2, 2, 2, 0, 0], ![6, 2, -2, -2, 0, 0],
    ![6, -2, 2, -2, 0, 0], ![6, -2, -2, 2, 0, 0],
    ![1, 1, 0, 0, 1, 1], ![1, 0, 1, 0, -1, 1], ![1, 0, 0, 1, 0, -2],
    ![1, 0, 0, -1, 0, -2], ![1, 0, -1, 0, -1, 1], ![1, -1, 0, 0, 1, 1]]

private def sliceWeight (j : Fin 6) : ℚ :=
  (![2, 10, 10, 10, 15, 5] j : ℚ) / 512

private theorem sliceGramEntry : ∀ p q : Fin 11, sosLocalSliceFourMatrix p q =
    ∑ j, sliceWeight j * sliceContrast p j * sliceContrast q j := by
  decide +kernel

private theorem sliceSixSquares (c : Fin 11 → ℚ) :
    ∑ p, ∑ q, c p * sosLocalSliceFourMatrix p q * c q =
      ∑ j, sliceWeight j * (∑ p, c p * sliceContrast p j) ^ 2 := by
  calc
    _ = ∑ p, ∑ q, ∑ j, sliceWeight j * (c p * sliceContrast p j) * (c q * sliceContrast q j) := by
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      rw [sliceGramEntry, mul_sum, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ p, ∑ q, sliceWeight j * (c p * sliceContrast p j) * (c q * sliceContrast q j) := by
      simp_rw [sum_comm (s := (univ : Finset (Fin 11))) (t := (univ : Finset (Fin 6)))]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      simp_rw [← mul_sum, ← sum_mul, ← mul_sum, pow_two, mul_assoc]

theorem sos_local_slice_four_psd (c : Fin 11 → ℚ) :
    0 ≤ ∑ p, ∑ q, c p * sosLocalSliceFourMatrix p q * c q := by
  rw [sliceSixSquares]
  exact sum_nonneg fun j _ =>
    mul_nonneg ((by decide +kernel : ∀ k, 0 ≤ sliceWeight k) j) (sq_nonneg _)

/-! ## Readout margins, covering and adaptive measurements -/

theorem wave15_unrestricted_row_margin :
    (0 : ℚ) < 15 / 16 - (1774436236925 / 549755813888) / 9 -
      (9156523153 / 100000000000) * (13902066900585 / 2199023255552) := by
  norm_num

/-- Weighted quadratic covering objective `∑ z, (a z)^2 / w z` for Wave 15 minimax duality. -/
noncomputable def wave15CoveringObjective {Z : Type*} [Fintype Z] (a w : Z → ℝ) : ℝ :=
  ∑ z, (a z) ^ 2 / w z

theorem wave15_covering_minimax {Z : Type*} [Fintype Z] (a q : Z → ℝ)
    (C : Set (Z → ℝ)) (Γ : (Z → ℝ) → ℝ)
    (hq : ∀ z, 0 < q z) (hqΓ : Γ q = 1)
    (opt : ∀ v ∈ C, (∀ z, 0 < v z) → wave15CoveringObjective a q ≤ wave15CoveringObjective a v)
    (dual : ∀ w : Z → ℝ, (∀ z, 0 < w z) →
      0 < Γ w ∧ ∃ v ∈ C, ∀ z, w z / Γ w ≤ v z) :
    IsLeast ((fun w => Γ w * wave15CoveringObjective a w) '' {w | ∀ z, 0 < w z})
      (wave15CoveringObjective a q) := by
  constructor
  · exact ⟨q, hq, by simp [hqΓ]⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hp, v, hv, hd⟩ := dual w hw
    have hpos (z : Z) := div_pos (hw z) hp
    refine (opt v hv (fun z => (hpos z).trans_le (hd z))).trans ?_
    change wave15CoveringObjective a v ≤ Γ w * wave15CoveringObjective a w
    unfold wave15CoveringObjective
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    calc
      _ ≤ (a z) ^ 2 / (w z / Γ w) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (hpos z) (hd z)
      _ = _ := by rw [div_div_eq_mul_div]; ring

theorem wave15_bellman_cycle_sum {E V : Type*} [Fintype E] (src dst : E → V)
    (u : V → ℚ) (cost charge : E → ℚ) (s R : ℚ)
    (h : ∀ e, cost e ≤ u (dst e) - u (src e) + s * (charge e - R))
    (cycle : ∑ e, (u (dst e) - u (src e)) = 0) :
    ∑ e, cost e ≤ s * ∑ e, (charge e - R) := by
  have H := sum_le_sum (s := (univ : Finset E)) (fun e _ => h e)
  simpa only [sum_add_distrib, cycle, zero_add, mul_sum] using H

theorem adaptive_tree_variance_split (q x y : ℝ) :
    q * x ^ 2 + (1 - q) * y ^ 2 - (q * x + (1 - q) * y) ^ 2 = q * (1 - q) * (x - y) ^ 2 := by
  ring

theorem adaptive_decoder_leaf_cap {R L : Type*} [Fintype L]
    (p : R → L → ℝ) (g : L → R) (c : ℝ) (h : ∀ r l, p r l ≤ c) :
    ∑ l, p (g l) l ≤ Fintype.card L * c := by
  simpa using sum_le_sum (s := (univ : Finset L)) (fun l _ => h (g l) l)

theorem adaptive_mutual_information_split {R L : Type*} [Fintype R] [Fintype L]
    (π : R → ℝ) (p : R → L → ℝ) (q u : L → ℝ)
    (mix : ∀ l, ∑ r, π r * p r l = q l) :
    (∑ l, ∑ r, π r * p r l * (Real.log (p r l) - Real.log (u l))) =
      (∑ l, ∑ r, π r * p r l * (Real.log (p r l) - Real.log (q l))) +
      ∑ l, q l * (Real.log (q l) - Real.log (u l)) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← mix l, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by ring

theorem adaptive_dictionary_trace_bound {ι : Type*} [Fintype ι] (e w : ι → ℝ)
    (b d : ℝ) (he : ∀ i, e i ≤ b) (hw : ∀ i, 0 ≤ w i) (tr : ∑ i, w i = d) :
    ∑ i, e i * w i ≤ b * d := by
  rw [← tr, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i) (hw i)

private theorem offStripGap (x u v : ℤ) (hx : 0 ≤ x) (hv : 0 < |v|) (hsmall : 4 * |v| ≤ x) :
    x < |u * (x ^ 2 + x + 1) - v * (3 * x ^ 2 + x + 1)| := by
  let h := x ^ 2 + x + 1
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hid : u * (x ^ 2 + x + 1) - v * (3 * x ^ 2 + x + 1) =
      (u - 3 * v) * h + 2 * v * (x + 1) := by dsimp [h]; ring
  have hcorr : |2 * v * (x + 1)| = 2 * |v| * (x + 1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by omega : 0 ≤ x + 1)]
    rfl
  rw [hid]
  by_cases he : u - 3 * v = 0
  · rw [he, zero_mul, zero_add, hcorr]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ |v| by omega) hx]
  · have hlarge : h ≤ |(u - 3 * v) * h| := by
      rw [abs_mul, abs_of_nonneg hh]
      exact le_mul_of_one_le_left hh (by have := abs_pos.mpr he; omega)
    have htri := abs_sub ((u - 3 * v) * h + 2 * v * (x + 1)) (2 * v * (x + 1))
    rw [add_sub_cancel_right, hcorr] at htri
    have hbound := hlarge.trans htri
    dsimp [h] at hbound ⊢
    nlinarith [mul_le_mul_of_nonneg_right hsmall (by omega : 0 ≤ x + 1), sq_nonneg (x - 1)]

theorem wave15_off_strip_coprime_and_gap (a : ℕ) (ha : 4 ≤ a) :
    let X : ℕ := 2 ^ a
    let h := X ^ 2 + X + 1
    let l := 3 * X ^ 2 + X + 1
    Nat.Coprime h l ∧ ∀ u v : ℤ, 0 < |v| → 4 * |v| ≤ (X : ℤ) →
      (X : ℤ) < |u * (h : ℤ) - v * (l : ℤ)| := by
  intro X h l
  constructor
  · have hX : Nat.Coprime h X := by
      rw [show h = 1 + (X + 1) * X by dsimp [h]; ring]
      simp
    have htwo : Nat.Coprime h 2 := hX.of_dvd_right (dvd_pow_self 2 (by omega : a ≠ 0))
    rw [show l = 2 * X ^ 2 + h by dsimp [h, l]; ring, Nat.coprime_add_self_right]
    exact htwo.mul_right (hX.pow_right 2)
  · intro u v hv hsmall
    dsimp only [h, l]
    push_cast
    exact offStripGap X u v (by positivity) hv hsmall

theorem griffiths_niu_entropy_floor_margin :
    267 / 512 < (17 : ℝ) / 32 - (5 / 2) * (Real.pi / 1024) := by
  linarith [Real.pi_lt_four]

theorem half_sub_griffiths_niu_bound : (1 : ℝ) / 2 - (1 - 267 / 512) = 11 / 512 := by
  norm_num

theorem wave15_zero_zero_one_rate_bracket :
    (413 : ℚ) / 1250 < 33318 / 100000 ∧ (33318 : ℚ) / 100000 < 1 / 3 := by
  norm_num

theorem wave15_young_loop_mixture_bound :
    let x := (-492720759864539 : ℚ) / 3210577
    let y := (1181053026638950 : ℚ) / 3210577
    (y - 9 * x) / (3 * y - 23 * x) = 5615539865419801 / 14875736556801247 ∧
      (37749 : ℚ) / 100000 < (y - 9 * x) / (3 * y - 23 * x) ∧
      (y - 9 * x) / (3 * y - 23 * x) < 39 / 100 := by
  norm_num

end ShorResearch
