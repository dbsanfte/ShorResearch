import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Average-entropy wire bounds and annealing crossing barriers

For a uniform edge of a finite bipartite graph, reciprocal endpoint degrees bound
the entropy available to a rectangle cover. H66 applies this estimate to cuts of
multiplication circuits. Its four-cut inequality for disjoint parallel bundles gives
a normalized internal wire coefficient of at least `0.47116`.

H68 compares second-order energy shifts of true and competing factor pairs. The
results below give the scalar crossing scale, the separation estimate for higher
residuals, and the parity constraint on these residuals. The transfer estimates
compare squared undithered and dithered weights and convert a certified transfer
parameter interval to a binary symmetric channel noise interval.
-/

namespace ShorResearch.AverageEntropyWireAndAnnealingCrossingBarriers

open Finset

section RectangleCover

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Number of right neighbors of row `x` in the bipartite graph `G`. -/
def rowDegree (G : Finset (X × Y)) (x : X) : ℕ :=
  (univ.filter fun y => (x, y) ∈ G).card

/-- Number of left neighbors of column `y` in the bipartite graph `G`. -/
def colDegree (G : Finset (X × Y)) (y : Y) : ℕ :=
  (univ.filter fun x => (x, y) ∈ G).card

/-- The reciprocal of the product of the two endpoint degrees of an edge. -/
noncomputable def recipEndpointWeight (G : Finset (X × Y)) (e : X × Y) : ℝ :=
  1 / ((rowDegree G e.1 : ℝ) * colDegree G e.2)

/-- A rectangle contained in the graph carries at most one unit of reciprocal weight. -/
theorem recipEndpointWeight_sum_le_one_of_rect (G : Finset (X × Y)) (U : Finset X)
    (V : Finset Y) (h : U ×ˢ V ⊆ G) : ∑ e ∈ U ×ˢ V, recipEndpointWeight G e ≤ 1 := by
  by_cases hn : (U ×ˢ V).Nonempty
  · have hp : 0 < ((U ×ˢ V).card : ℝ) := by exact_mod_cast hn.card_pos
    calc
      _ ≤ ∑ _e ∈ U ×ˢ V, 1 / ((U ×ˢ V).card : ℝ) := by
        apply sum_le_sum
        intro e he
        obtain ⟨hu, hv⟩ := mem_product.mp he
        have hl : V.card ≤ rowDegree G e.1 := card_le_card fun y hy =>
          mem_filter.mpr ⟨mem_univ _, h (mem_product.mpr ⟨hu, hy⟩)⟩
        have hr : U.card ≤ colDegree G e.2 := card_le_card fun x hx =>
          mem_filter.mpr ⟨mem_univ _, h (mem_product.mpr ⟨hx, hv⟩)⟩
        apply one_div_le_one_div_of_le hp
        rw [card_product, Nat.cast_mul, mul_comm]
        exact_mod_cast Nat.mul_le_mul hl hr
      _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hp.ne']
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- A cover by `2 ^ b` possibly overlapping rectangles bounds the total reciprocal weight. -/
theorem recipEndpointWeight_sum_le_pow_of_cover (G : Finset (X × Y)) (b : ℕ)
    (U : Fin (2 ^ b) → Finset X) (V : Fin (2 ^ b) → Finset Y)
    (sound : ∀ j, U j ×ˢ V j ⊆ G)
    (complete : ∀ e ∈ G, ∃ j, e ∈ U j ×ˢ V j) :
    ∑ e ∈ G, recipEndpointWeight G e ≤ (2 : ℝ) ^ b := by
  classical
  let label (e : X × Y) := if he : e ∈ G then (complete e he).choose else 0
  calc
    _ = ∑ j, ∑ e ∈ G with label e = j, recipEndpointWeight G e :=
      (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    _ ≤ ∑ _j : Fin (2 ^ b), (1 : ℝ) := by
      apply sum_le_sum
      intro j _
      apply le_trans _ (recipEndpointWeight_sum_le_one_of_rect G _ _ (sound j))
      apply sum_le_sum_of_subset_of_nonneg
      · intro e he
        obtain ⟨hg, hj⟩ := mem_filter.mp he
        rw [← hj]
        simpa [label, hg] using (complete e hg).choose_spec
      · intro e _ _
        unfold recipEndpointWeight
        positivity
    _ = _ := by simp

/-- For a uniform edge, subtracting the average log endpoint degrees from the log edge
count gives mutual information in nats. A reciprocal-weight budget of `2 ^ b` bounds
this information by `b * Real.log 2`. -/
theorem uniform_edge_entropy_le_bits (G : Finset (X × Y)) (b : ℕ) (hg : G.Nonempty)
    (hw : ∑ e ∈ G, recipEndpointWeight G e ≤ (2 : ℝ) ^ b) :
    Real.log G.card -
      (∑ e ∈ G, (Real.log (rowDegree G e.1) + Real.log (colDegree G e.2))) / G.card
      ≤ b * Real.log 2 := by
  have hn : 0 < (G.card : ℝ) := by exact_mod_cast hg.card_pos
  have hk : 0 < (2 : ℝ) ^ b := by positivity
  let c := (G.card : ℝ) / (2 : ℝ) ^ b
  have hc : 0 < c := div_pos hn hk
  have hedge (e : X × Y) (h : e ∈ G) :
      Real.log G.card - (Real.log (rowDegree G e.1) + Real.log (colDegree G e.2))
        - b * Real.log 2 ≤ c * recipEndpointWeight G e - 1 := by
    have hl : 0 < (rowDegree G e.1 : ℝ) := by
      exact_mod_cast (show (univ.filter fun y => (e.1, y) ∈ G).Nonempty from
        ⟨e.2, mem_filter.mpr ⟨mem_univ _, h⟩⟩).card_pos
    have hr : 0 < (colDegree G e.2 : ℝ) := by
      exact_mod_cast (show (univ.filter fun x => (x, e.2) ∈ G).Nonempty from
        ⟨e.1, mem_filter.mpr ⟨mem_univ _, h⟩⟩).card_pos
    have hp : 0 < recipEndpointWeight G e := by unfold recipEndpointWeight; positivity
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hc hp)
    rw [Real.log_mul hc.ne' hp.ne', show c = _ from rfl, Real.log_div hn.ne' hk.ne',
      Real.log_pow, recipEndpointWeight, Real.log_div one_ne_zero (mul_pos hl hr).ne',
      Real.log_one, Real.log_mul hl.ne' hr.ne'] at hlog
    unfold recipEndpointWeight
    linarith
  have hsum := sum_le_sum hedge
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  have htotal := mul_le_mul_of_nonneg_left hw hc.le
  have hcancel : c * (2 : ℝ) ^ b = G.card := div_mul_cancel₀ _ hk.ne'
  rw [hcancel] at htotal
  apply (sub_le_iff_le_add).mpr
  rw [← sub_le_iff_le_add', le_div_iff₀ hn]
  linarith

/-- A common upper bound also bounds an average with nonnegative weights summing to one. -/
theorem weighted_average_le_bound {J : Type*} [Fintype J] (w x : J → ℝ) (b : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1) (h : ∀ j, x j ≤ b) :
    ∑ j, w j * x j ≤ b := by
  calc
    _ ≤ ∑ j, w j * b := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hw j)
    _ = b := by rw [← sum_mul, hn, one_mul]

/-- Conditioning on public pins preserves the bit bound when each pinned graph has a
uniform edge distribution and a cover by `2 ^ b` rectangles. -/
theorem conditional_uniform_edge_entropy_le_bits {J : Type*} [Fintype J] (w : J → ℝ) (b : ℕ)
    (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1)
    (G : J → Finset (X × Y)) (hg : ∀ j, (G j).Nonempty)
    (U : J → Fin (2 ^ b) → Finset X) (V : J → Fin (2 ^ b) → Finset Y)
    (hs : ∀ j k, U j k ×ˢ V j k ⊆ G j)
    (hc : ∀ j, ∀ e ∈ G j, ∃ k, e ∈ U j k ×ˢ V j k) :
    ∑ j, w j * (Real.log (G j).card -
      (∑ e ∈ G j, (Real.log (rowDegree (G j) e.1) + Real.log (colDegree (G j) e.2))) /
        (G j).card) ≤ b * Real.log 2 :=
  weighted_average_le_bound w _ _ hw hn fun j =>
    uniform_edge_entropy_le_bits _ b (hg j)
      (recipEndpointWeight_sum_le_pow_of_cover _ b (U j) (V j) (hs j) (hc j))

end RectangleCover

section WireBounds

/-- Equality of the two spliced product sums forces the mixed bilinear term to vanish. -/
theorem bilinear_splice_orthogonality {R : Type*} [CommRing R] (a b x y u v s t : R)
    (h : (a + u) * (b + v) + (x + s) * (y + t) = (a + s) * (b + t) + (x + u) * (y + v)) :
    (a - x) * (v - t) + (b - y) * (u - s) = 0 := by
  linear_combination h

/-- Division by the crossing probability turns the entropy gap into a total wire bound. -/
theorem wire_lower_bound_curve_of_entropy_gap (p e i : ℝ) (hp : 0 < p) (hp' : p < 1)
    (h : 2 - 4 * (2 * p * (1 - p)) - e ≤ (2 * p * (1 - p)) * i) :
    (2 - e) / (2 * p * (1 - p)) ≤ 4 + i := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * p * (1 - p))).mpr
  linarith

/-- At the critical bias, an entropy loss below `3 - 2 * √2` gives an internal
coefficient above `√2 - 1` and hence a total coefficient above `3 + √2`. -/
theorem critical_bias_beats_three_plus_sqrt_two (e i : ℝ)
    (h : 2 - 4 * (Real.sqrt 2 - 1) - e ≤ (Real.sqrt 2 - 1) * i)
    (he : e < 3 - 2 * Real.sqrt 2) : Real.sqrt 2 - 1 < i := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have ht : 0 < Real.sqrt 2 - 1 := by nlinarith [Real.sqrt_nonneg 2]
  by_contra! hn
  have hc := mul_le_mul_of_nonneg_left hn ht.le
  nlinarith

/-- Four successive entropy increments telescope against the sum of their cut weights. -/
theorem four_cut_telescoping_entropy_bound (I a b c d f g h k l : ℝ)
    (h₁ : b - a ≤ f * I) (h₂ : c - b ≤ g * I) (h₃ : d - c ≤ h * I) (h₄ : l - d ≤ k * I) :
    l - a ≤ (f + g + h + k) * I := by
  linarith

/-- The four rational biases for disjoint parallel bundles certify a normalized internal
coefficient of at least `0.47116`, giving the total wire bound `4.47116 m - o(m)`. -/
theorem four_cut_bundled_internal_wires_ge_47116 (I : ℝ)
    (h : 2 - 4 * (2 * 0.19640 * (1 - 0.19640)) ≤
      (2 * 0.19640 * (1 - 0.19640) + 2 * 0.23001 * (1 - 0.23001) +
       2 * 0.28449 * (1 - 0.28449) + 2 * 0.42265 * (1 - 0.42265)) * I) :
    0.47116 ≤ I := by
  linarith

/-- Each incident-mask retention probability covers the next crossing probability,
and the fourth reaches the saturation threshold of two thirds. -/
theorem four_cut_rational_mask_links :
    (2 * (0.23001 : ℝ) * (1 - 0.23001) ≤ 1 - (1 - 0.19640) ^ 2) ∧
    (2 * (0.28449 : ℝ) * (1 - 0.28449) ≤ 1 - (1 - 0.23001) ^ 2) ∧
    (2 * (0.42265 : ℝ) * (1 - 0.42265) ≤ 1 - (1 - 0.28449) ^ 2) ∧
    ((2 : ℝ) / 3 ≤ 1 - (1 - 0.42265) ^ 2) := by
  norm_num

/-- On a two-edge star carrying copies of one fair bit, the critical left-incident
mask misses both edges more often than the half-bias straddling mask. Its expected
retained entropy is therefore strictly below three quarters of a bit. -/
theorem two_edge_star_mask_entropy_counterexample :
    (1 : ℝ) / 4 < 1 / (2 * Real.sqrt 2) ∧ 1 - 1 / (2 * Real.sqrt 2) < 3 / 4 := by
  have hmiss : (1 : ℝ) / 4 < 1 / (2 * Real.sqrt 2) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_nonneg (Real.sqrt 2 - 1)]
  exact ⟨hmiss, by linarith⟩

/-- At every bias up to one half, the full-input cardinality ledger gives an internal
wire coefficient of at most `2 * (√2 - 1)`. -/
theorem full_input_cardinality_ledger_ceiling (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1 / 2) :
    min (2 * p / (1 - p)) (2 / (2 * p * (1 - p)) - 4) ≤ 2 * (Real.sqrt 2 - 1) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have sr := Real.sqrt_nonneg 2
  have ht : 0 < 1 - p := by linarith
  let a := 1 - Real.sqrt 2 / 2
  by_cases hh : p ≤ a
  · apply (min_le_left _ _).trans
    apply (div_le_iff₀ ht).mpr
    have hz := mul_nonneg (sub_nonneg.mpr hh) sr
    dsimp [a] at hz
    nlinarith
  · apply (min_le_right _ _).trans
    have hpa : 0 ≤ p - a := by linarith
    have hb : 0 ≤ 1 - p - a := by dsimp [a]; nlinarith
    have hz := mul_nonneg hpa hb
    dsimp [a] at hz
    have hq : Real.sqrt 2 - 1 ≤ 2 * p * (1 - p) := by nlinarith
    have hz' := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 2 + 2 * Real.sqrt 2)
    have hd : 0 < 2 * p * (1 - p) := by positivity
    have he : 2 / (2 * p * (1 - p)) ≤ 2 + 2 * Real.sqrt 2 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith
    linarith

/-- For active output width `r` times the input width, the fixed-multiplier
single-register ledger is bounded by its value at `r = 1` throughout `1 ≤ r`. -/
theorem fixed_multiplier_single_register_ledger_ceiling (r : ℝ) (hr : 1 ≤ r) :
    ((1 + r) / 2) * (Real.sqrt (1 + 1 / r) - 1) ≤ Real.sqrt 2 - 1 := by
  have hr' : 0 < r := by linarith
  let s := Real.sqrt (1 + 1 / r)
  have hs : s ^ 2 = 1 + 1 / r := Real.sq_sqrt (by positivity)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith [(div_le_one hr').mpr hr])
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hscale : (1 + r) * (s - 1) * (s + 1) = s ^ 2 := calc
    _ = (1 + r) * (s ^ 2 - 1) := by ring
    _ = s ^ 2 := by rw [hs]; field_simp; ring
  have hfactor : 0 ≤ (Real.sqrt 2 - s) * (s + 2 - Real.sqrt 2) :=
    mul_nonneg (sub_nonneg.mpr hs₂) (by nlinarith [sq_nonneg (Real.sqrt 2 - 1)])
  change (1 + r) / 2 * (s - 1) ≤ Real.sqrt 2 - 1
  apply (mul_le_mul_iff_left₀ (show 0 < s + 1 by linarith)).mp
  linarith

end WireBounds

section Annealing

/-- Summing the quarter powers for `k` flippable bits gives the geometric shift factor. -/
theorem geom_quarter_shift_sum (k : ℕ) :
    ∑ j ∈ range k, (1 / 4 : ℝ) ^ (j + 1) = (1 - (1 / 4 : ℝ) ^ k) / 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

/-- The two registers' shift contributions factor into a geometric sum and the sum
of the inverse squared factors. -/
theorem true_well_shift_sum_formula (n : ℕ) (p q : ℝ) :
    (∑ j ∈ range (n - 2), ((1 / 4 : ℝ) ^ (j + 1) / p ^ 2 + (1 / 4 : ℝ) ^ (j + 1) / q ^ 2)) =
      ((1 - (1 / 4 : ℝ) ^ (n - 2)) / 3) * (1 / p ^ 2 + 1 / q ^ 2) := by
  rw [sum_add_distrib, ← sum_div, ← sum_div, geom_quarter_shift_sum]
  ring

/-- At a true factor pair, flipping an interior bit gives a squared product residual
of the form `(2 ^ (j + 1) * p) ^ 2` or `(2 ^ (j + 1) * q) ^ 2`. Their reciprocals
sum to the exact second-order shift before normalization by the target integer. -/
theorem true_well_neighbor_denominator_sum (n : ℕ) (p q : ℝ) :
    (∑ j ∈ range (n - 2), (1 / ((2 : ℝ) ^ (j + 1) * p) ^ 2 +
      1 / ((2 : ℝ) ^ (j + 1) * q) ^ 2)) =
      ((1 - (1 / 4 : ℝ) ^ (n - 2)) / 3) * (1 / p ^ 2 + 1 / q ^ 2) := by
  rw [← true_well_shift_sum_formula n p q]
  apply sum_congr rfl
  intro j _
  have h : ((2 : ℝ) ^ (j + 1)) ^ 2 = (4 : ℝ) ^ (j + 1) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simp [mul_pow, h, div_eq_mul_inv, mul_comm]

/-- The inverse-square shift plus a nonnegatively scaled square is strictly convex
on positive factor values. -/
theorem strictConvexOn_inverse_sq_plus_scaled_sq (N : ℝ) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => 1 / x ^ 2 + (1 / N ^ 2) * x ^ 2) := by
  have h := strictConvexOn_zpow (m := -2) (by decide) (by decide)
  have k := strictConvexOn_zpow (m := 2) (by decide) (by decide)
  have hc : 0 ≤ 1 / N ^ 2 := by positivity
  simpa [Pi.add_def, one_div, smul_eq_mul] using h.add_convexOn (k.convexOn.smul hc)

/-- At equal product, moving the smaller factor strictly farther below the balanced
pair strictly increases the sum of the inverse squares. -/
theorem unbalanced_fake_beats_balanced_true_shift {x y p q : ℝ} (hx : 0 < x) (h : x < p)
    (hpq : p ≤ q) (he : x * y = p * q) : 1 / p ^ 2 + 1 / q ^ 2 < 1 / x ^ 2 + 1 / y ^ 2 := by
  have hp : 0 < p := hx.trans h
  have hq : 0 < q := hp.trans_le hpq
  have hy : y = p * q / x := (eq_div_iff hx.ne').mpr (by rwa [mul_comm])
  rw [hy]
  have hd : 0 < x ^ 2 * p ^ 2 * q ^ 2 := by positivity
  have hdiff : 0 < (p ^ 2 - x ^ 2) * (q ^ 2 - x ^ 2) :=
    mul_pos (sub_pos.mpr (sq_lt_sq' (by linarith) h))
      (sub_pos.mpr (sq_lt_sq' (by linarith) (h.trans_le hpq)))
  apply sub_pos.mp
  calc
    0 < (p ^ 2 - x ^ 2) * (q ^ 2 - x ^ 2) / (x ^ 2 * p ^ 2 * q ^ 2) := div_pos hdiff hd
    _ = 1 / x ^ 2 + 1 / (p * q / x) ^ 2 - (1 / p ^ 2 + 1 / q ^ 2) := by
      field_simp
      ring

/-- The true and residual-two scalar energies coincide at the field determined by
their positive shift-coefficient difference. -/
theorem residual_two_avoided_crossing_scale {N c₁ c₂ g : ℝ} (hN : 0 < N) (hc : c₁ < c₂)
    (hg : g ^ 2 = 4 / (N * (c₂ - c₁))) : -c₁ * g ^ 2 = 4 / N - c₂ * g ^ 2 := by
  rw [hg]
  field_simp [hN.ne', (sub_pos.mpr hc).ne']
  ring

/-- A residual-four energy with shift coefficient at most that of the residual-two
well lies at least `12 / N` above its scalar energy. -/
theorem higher_residual_wells_separated_from_crossing {N c c₂ g E : ℝ} (hc : c ≤ c₂)
    (he : E = 4 / N - c₂ * g ^ 2) : E + 12 / N ≤ 16 / N - c * g ^ 2 := by
  rw [he]
  have hshift := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg g)
  simp only [div_eq_mul_inv]
  linarith

/-- For odd factors and an odd target the product residual is even, so every
nonzero residual has magnitude at least two. -/
theorem odd_product_residual_even_and_ge_two {x y N : ℤ} (hx : Odd x) (hy : Odd y)
    (hn : Odd N) : 2 ∣ x * y - N ∧ (x * y ≠ N → 2 ≤ |x * y - N|) := by
  obtain ⟨a, ha⟩ := hx.mul hy
  obtain ⟨b, hb⟩ := hn
  constructor
  · exact ⟨a - b, by omega⟩
  · intro h
    by_cases hz : 0 ≤ x * y - N
    · rw [abs_of_nonneg hz]
      omega
    · rw [abs_of_neg (lt_of_not_ge hz)]
      omega

end Annealing

section Transfer

/-- The exact gap between the squared two-half RMS and dithered transfer weights
factors into three squares. -/
theorem two_half_rms_sq_sub_dithered_sq (θ t : ℝ) :
    (Real.cos θ ^ 2 + t ^ 2 * Real.sin θ ^ 2) - (Real.cos θ ^ 2 + t * Real.sin θ ^ 2) ^ 2 =
      (1 - t) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by
  linear_combination -(Real.cos θ ^ 2 + t ^ 2 * Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The squared two-half root-mean-square transfer weight dominates the squared
dithered transfer weight at each angle. -/
theorem two_half_rms_dominates_dithered_transfer (θ t : ℝ) :
    (Real.cos θ ^ 2 + t * Real.sin θ ^ 2) ^ 2 ≤ Real.cos θ ^ 2 + t ^ 2 * Real.sin θ ^ 2 := by
  apply sub_nonneg.mp
  rw [two_half_rms_sq_sub_dithered_sq]
  positivity

/-- A signed residual stays strictly positive when its certified margin exceeds
the sum of the tail and approximation errors. -/
theorem certified_residual_sign_of_margin {sg d tail err v : ℝ} (hs : |sg| = 1)
    (h : |v - d| ≤ tail + err) (hm : tail + err < sg * d) : 0 < sg * v := by
  have hh := neg_abs_le (sg * (v - d))
  rw [abs_mul, hs, one_mul] at hh
  linarith

/-- The transfer-parameter enclosure maps under the binary symmetric channel noise
conversion to an open interval of width `2 / 10 ^ 24`. -/
theorem undithered_bsc_threshold_enclosure_24digits {t : ℝ}
    (lo : 359328977831161372024058 / 10 ^ 24 < t)
    (hi : t < 359328977831161372024059 / 10 ^ 24) :
    200279722978590681061000 / 10 ^ 24 < (1 - Real.sqrt t) / 2 ∧
    (1 - Real.sqrt t) / 2 < 200279722978590681061002 / 10 ^ 24 := by
  have ht : 0 ≤ t := by linarith
  have hs := Real.sq_sqrt ht
  have hr := Real.sqrt_nonneg t
  constructor <;> nlinarith

end Transfer

end ShorResearch.AverageEntropyWireAndAnnealingCrossingBarriers
