import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Communication and wire bounds for multiplication

The divisibility and fixed-product matrices give exact ranks over arbitrary fields.
A rectangle argument bounds the number of labels on a cut, and counting shifted
copies bounds the size of a cut that splits either operand.
-/

namespace ShorResearch.CommunicationAndWireLowerBounds

open Finset

/-- The divisibility table with row labels from two to `M` and column labels from two to `M²`. -/
def divisibilityMatrix (K : Type*) [Semiring K] (M : ℕ) :
    Matrix (Fin (M - 1)) (Fin (M ^ 2 - 1)) K :=
  Matrix.of fun i j => if i.val + 2 ∣ j.val + 2 then 1 else 0

/-- The first `M - 1` columns give a unit upper triangular minor over every field. -/
theorem divisibility_matrix_full_rank (K : Type*) [Field K] {M : ℕ} (hM : 2 ≤ M) :
    (divisibilityMatrix K M).rank = M - 1 := by
  let cols := Fin.castLE (show M - 1 ≤ M ^ 2 - 1 by
    have : M ≤ M ^ 2 := by nlinarith [Nat.mul_le_mul_right M hM]
    omega)
  let D := (divisibilityMatrix K M).submatrix id cols
  have htri : D.IsUpperTriangular := by
    intro i j hij
    change (if i.val + 2 ∣ j.val + 2 then (1 : K) else 0) = 0
    apply ite_eq_right
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < j.val + 2) hd
    exact (show j.val < i.val from hij).not_ge (by omega)
  have hdet : D.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    apply prod_eq_one
    intro i _
    change (if i.val + 2 ∣ i.val + 2 then (1 : K) else 0) = 1
    simp
  have hr := (divisibilityMatrix K M).rank_submatrix_le id cols
  change D.rank ≤ _ at hr
  rw [Matrix.rank_of_det_ne_zero (hdet ▸ one_ne_zero), Fintype.card_fin] at hr
  exact le_antisymm (Matrix.rank_le_height _) hr

/-- The indicator matrix for ordered pairs of indices whose product equals `N`. -/
def fixedProductMatrix (K : Type*) [Semiring K] (M N : ℕ) : Matrix (Fin M) (Fin M) K :=
  Matrix.of fun x y => if x.val * y.val = N then 1 else 0

/-- Row indices admitting a cofactor that fits in the same index range. -/
def fittingDivisors (M N : ℕ) : Finset (Fin M) :=
  univ.filter fun x => ∃ y : Fin M, x.val * y.val = N

/-- For a positive product the active rows and their matching columns form an identity minor. -/
theorem fixed_product_matrix_rank_eq (K : Type*) [Field K] (M : ℕ) {N : ℕ} (hN : 0 < N) :
    (fixedProductMatrix K M N).rank = (fittingDivisors M N).card := by
  classical
  let P := fixedProductMatrix K M N
  apply le_antisymm
  · apply P.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro x hx
    have hn : ¬ ∃ y : Fin M, x.val * y.val = N := by simpa [fittingDivisors] using hx
    funext y
    exact ite_eq_right (fun he => hn ⟨y, he⟩)
  · have fit (x : fittingDivisors M N) : ∃ y : Fin M, x.val.val * y.val = N :=
      (mem_filter.mp x.property).2
    choose col hcol using fit
    have minor : P.submatrix (fun x : fittingDivisors M N => x.val) col = 1 := by
      ext x y
      rw [Matrix.one_apply]
      change (if x.val.val * (col y).val = N then (1 : K) else 0) = _
      by_cases hxy : x = y
      · simp [hxy, hcol]
      · have hy : 0 < (col y).val := by
          by_contra! hz
          have := hcol y
          rw [show (col y).val = 0 by omega, Nat.mul_zero] at this
          omega
        apply (ite_eq_right ?_).trans (ite_eq_right hxy).symm
        intro he
        apply hxy
        exact Subtype.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hy (he.trans (hcol y).symm)))
    have hr := P.rank_submatrix_le (fun x : fittingDivisors M N => x.val) col
    simpa only [minor, Matrix.rank_one, Fintype.card_coe] using hr

/-- A rectangle cover of the graph of a function needs a distinct cut label for each output. -/
theorem cut_capacity_ge_range_card {U V σ : Type*} [Fintype U] [DecidableEq V]
    (f : U → V) (S : Finset σ) (A : U → σ → Prop) (B : V → σ → Prop)
    (h : ∀ u v, (∃ s ∈ S, A u s ∧ B v s) ↔ f u = v) :
    (univ.image f).card ≤ S.card := by
  classical
  have output (v : univ.image f) : ∃ u, f u = v.val :=
    (mem_image.mp v.property).imp fun _ hu => hu.2
  choose rep hrep using output
  have label (v : univ.image f) := (h (rep v) v.val).2 (hrep v)
  choose tag hmem hA hB using label
  let encode (v : univ.image f) : S := ⟨tag v, hmem v⟩
  apply card_le_card_of_injective (f := encode)
  intro v w he
  have heq : tag v = tag w := congrArg Subtype.val he
  exact Subtype.ext ((hrep v).symm.trans ((h _ _).1 ⟨tag v, hmem v, hA v, heq ▸ hB w⟩))

/-- Four disjoint groups of `m` interface edges occupy exactly `4 * m` edges. -/
theorem distinct_interface_edges_ge_four_m {E : Type*} [DecidableEq E] {m : ℕ}
    (inX inY outLo outHi : Finset E)
    (hxy : Disjoint inX inY) (hxl : Disjoint inX outLo) (hxh : Disjoint inX outHi)
    (hyl : Disjoint inY outLo) (hyh : Disjoint inY outHi) (hlh : Disjoint outLo outHi)
    (hx : inX.card = m) (hy : inY.card = m) (hl : outLo.card = m) (hh : outHi.card = m) :
    (inX ∪ inY ∪ outLo ∪ outHi).card = 4 * m := by
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hxh, hyh⟩, hlh⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨hxl, hyl⟩), card_union_of_disjoint hxy,
    hx, hy, hl, hh]
  omega

/-- The output position receiving input bit `i` when multiplication shifts by `j`. -/
def shiftIndex {m : ℕ} (i j : Fin m) : Fin (2 * m - 1) :=
  ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

/-- Input indices whose shifted output position lies on the opposite side of the cut. -/
def shiftCrossings {m : ℕ} (A : Finset (Fin m)) (Z : Finset (Fin (2 * m - 1)))
    (j : Fin m) : Finset (Fin m) :=
  univ.filter fun i => ¬ (i ∈ A ↔ shiftIndex i j ∈ Z)

/-- A shift copies at least `⌈t²/m⌉` bits across any cut with at least `t` inputs per side. -/
theorem operand_split_shift_cut_ge {m t : ℕ} (hm : 0 < m) (A : Finset (Fin m))
    (Z : Finset (Fin (2 * m - 1))) (ha : t ≤ A.card) (hc : t ≤ Aᶜ.card) :
    ∃ j : Fin m, t ^ 2 ≤ m * (shiftCrossings A Z j).card := by
  -- Both orientations of a pair reach the same output. Choose the crossing orientation.
  let orient (p : Fin m × Fin m) : (_ : Fin m) × Fin m :=
    if shiftIndex p.1 p.2 ∈ Z then ⟨p.1, p.2⟩ else ⟨p.2, p.1⟩
  let recover (p : (_ : Fin m) × Fin m) : Fin m × Fin m :=
    if p.2 ∈ A then (p.2, p.1) else (p.1, p.2)
  have leftInv (p : Fin m × Fin m) (hp : p ∈ A ×ˢ Aᶜ) : recover (orient p) = p := by
    obtain ⟨hi, hj⟩ := mem_product.mp hp
    have hj' := mem_compl.mp hj
    by_cases hz : shiftIndex p.1 p.2 ∈ Z <;> simp [orient, recover, hz, hi, hj']
  have maps (p : Fin m × Fin m) (hp : p ∈ A ×ˢ Aᶜ) :
      orient p ∈ univ.sigma (shiftCrossings A Z) := by
    obtain ⟨hi, hj⟩ := mem_product.mp hp
    have hj' := mem_compl.mp hj
    have swap : shiftIndex p.2 p.1 = shiftIndex p.1 p.2 := Fin.ext (Nat.add_comm ..)
    by_cases hz : shiftIndex p.1 p.2 ∈ Z <;> simp [orient, hz, shiftCrossings, hi, hj', swap]
  have count := card_le_card_of_injOn orient maps (fun p hp q hq he =>
    (leftInv p hp).symm.trans ((congrArg recover he).trans (leftInv q hq)))
  rw [card_product, card_sigma] at count
  obtain ⟨j, _, hmax⟩ := univ.exists_max_image (fun j => (shiftCrossings A Z j).card)
    ⟨⟨0, hm⟩, mem_univ _⟩
  refine ⟨j, (pow_two t ▸ Nat.mul_le_mul ha hc).trans (count.trans ?_)⟩
  calc
    ∑ k : Fin m, (shiftCrossings A Z k).card ≤ ∑ _k : Fin m, (shiftCrossings A Z j).card :=
      sum_le_sum hmax
    _ = _ := by simp

private theorem rounded_multiple_lt {h : ℕ} (hh : 0 < h) (n : ℕ) :
    h * ((n + h - 1) / h) < n + h := by
  have := Nat.div_mul_le_self (n + h - 1) h
  rw [Nat.mul_comm] at this
  omega

private theorem log_overhead_le {t : ℕ} (ht : 2 ≤ t) : t + 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t _ ih => rw [pow_succ]; omega

/-- At the largest admissible transform length the coefficient bound fits in the Fermat
exponent, and twice the Boolean edge count is strictly below `73 * m`. -/
theorem tight_fermat_wire_bound {m : ℕ} (hm : 1024 ≤ m) :
    let ℓ := Nat.log 2 (m.sqrt / 4)
    let L := 2 ^ ℓ
    let h := L / 2
    let b := (m + h - 1) / h
    let t := ℓ - 1
    let K := h * ((2 * b + t + h - 1) / h)
    let w := K + 1
    h * 2 ^ (2 * b) ≤ 2 ^ K ∧ 2 * (4 * m + (8 * L - 1) * w) < 73 * m := by
  intro ℓ L h b t K w
  have hs : 32 ≤ m.sqrt := Nat.le_sqrt.mpr hm
  have hn : m.sqrt / 4 ≠ 0 := by omega
  have hℓ : 3 ≤ ℓ := (Nat.le_log_iff_pow_le (by decide) hn).2 (by omega)
  have hL : L ≤ m.sqrt / 4 := Nat.pow_log_le_self 2 hn
  have hsq : 16 * L ^ 2 ≤ m := by
    have h4 : 4 * L ≤ m.sqrt := by omega
    nlinarith only [Nat.mul_le_mul h4 h4, Nat.sqrt_le m]
  have hsuc : t + 1 = ℓ := by dsimp [t]; omega
  have hdbl : L = 2 ^ t * 2 := by rw [← pow_succ, hsuc]
  have hh : h = 2 ^ t := by simp [h, hdbl]
  have hhpos : 0 < h := hh ▸ Nat.two_pow_pos t
  have hLh : L = 2 * h := by rw [hh, hdbl, Nat.mul_comm]
  have hov : t + 2 ≤ h := hh ▸ log_overhead_le (by omega)
  have hfit : 2 * b + t ≤ K := by
    have := Nat.mod_add_div (2 * b + t + h - 1) h
    have := Nat.mod_lt (2 * b + t + h - 1) hhpos
    dsimp only [K]
    omega
  constructor
  · rw [hh, ← pow_add, Nat.add_comm t]
    exact Nat.pow_le_pow_right (by decide) hfit
  · have hb : h * b < m + h := rounded_multiple_lt hhpos m
    have hw : w ≤ 2 * b + t + h := by
      have hk : K < 2 * b + t + h := rounded_multiple_lt hhpos (2 * b + t)
      exact hk
    have hword : L * w < 4 * m + L ^ 2 := by
      rw [hLh]
      nlinarith only [hb, Nat.mul_le_mul_left h hw, Nat.mul_le_mul_left h hov]
    have hbudget : (8 * L - 1) * w ≤ (8 * L) * w :=
      Nat.mul_le_mul_right w (Nat.sub_le ..)
    nlinarith only [hsq, hword, hbudget]

/-- The compositeness indicator of the number with high half `i` and low half `j`. -/
def compositenessMatrix (K : Type*) [Semiring K] (M : ℕ) : Matrix (Fin M) (Fin M) K :=
  Matrix.of fun i j =>
    if ¬ Nat.Prime (i.val * M + j.val) ∧ 2 ≤ i.val * M + j.val then 1 else 0

private theorem even_composite_iff {n : ℕ} (hn : n % 2 = 0) :
    (¬ Nat.Prime n ∧ 2 ≤ n) ↔ 4 ≤ n := by
  constructor
  · rintro ⟨hp, hlo⟩
    have hne : n ≠ 2 := fun e => hp (e ▸ Nat.prime_two)
    omega
  · intro hlo
    exact ⟨fun hp => by have := hp.eq_two_or_odd; omega, by omega⟩

/-- Even columns from four onwards are constant one. The even columns have at most two
patterns in total, giving the same upper bound `M / 2 + 2` on distinct columns and rank. -/
theorem compositeness_even_columns_at_most_two_types (K : Type*) [Field K] {m : ℕ} (hm : 2 ≤ m) :
    let M := 2 ^ m
    let C := compositenessMatrix K M
    (∀ j : Fin M, j.val % 2 = 0 → 4 ≤ j.val → ∀ i, C i j = 1) ∧
      (C.col '' {j : Fin M | j.val % 2 = 0}).ncard ≤ 2 ∧
      (Set.range C.col).ncard ≤ M / 2 + 2 ∧ C.rank ≤ M / 2 + 2 := by
  classical
  intro M C
  have hM : 4 ≤ M := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hMeven : M % 2 = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [M, hr, pow_succ]
  have entry (i j : Fin M) (hj : j.val % 2 = 0) :
      C i j = if 4 ≤ i.val * M + j.val then 1 else 0 := by
    have hn : (i.val * M + j.val) % 2 = 0 := by simp [Nat.add_mod, Nat.mul_mod, hMeven, hj]
    simp only [C, compositenessMatrix, Matrix.of_apply, even_composite_iff hn]
  have ones (j : Fin M) (hj : j.val % 2 = 0) (h4 : 4 ≤ j.val) (i : Fin M) : C i j = 1 := by
    rw [entry i j hj, ite_eq_left (by omega)]
  let small (i : Fin M) : K := if i.val = 0 then 0 else 1
  let patterns : Finset (Fin M → K) := {small, fun _ => 1}
  have evenMem (j : Fin M) (hj : j.val % 2 = 0) : C.col j ∈ patterns := by
    by_cases h4 : 4 ≤ j.val
    · exact mem_insert_of_mem (mem_singleton.mpr (funext (ones j hj h4)))
    · apply mem_insert.mpr (Or.inl ?_)
      funext i
      change C i j = small i
      rw [entry i j hj]
      by_cases hi : i.val = 0
      · simp only [small, hi, Nat.zero_mul, Nat.zero_add, h4, ite_false, ite_true]
      · have hprod : M ≤ i.val * M := by
          simpa using Nat.mul_le_mul_right M (show 1 ≤ i.val by omega)
        simp only [small, hi, ite_false, show 4 ≤ i.val * M + j.val by omega, ite_true]
  have hpatterns : patterns.card ≤ 2 := card_le_two
  have heven : C.col '' {j : Fin M | j.val % 2 = 0} ⊆ (patterns : Set (Fin M → K)) := by
    rintro _ ⟨j, hj, rfl⟩
    exact evenMem j hj
  refine ⟨ones, (Set.ncard_le_ncard heven).trans (by simpa using hpatterns), ?_⟩
  let oddIndex (r : Fin (M / 2)) : Fin M := ⟨2 * r.val + 1, by have := r.isLt; omega⟩
  let odds := univ.image fun r => C.col (oddIndex r)
  have cover : Set.range C.col ⊆ ((odds ∪ patterns : Finset _) : Set (Fin M → K)) := by
    rintro _ ⟨j, rfl⟩
    by_cases hj : j.val % 2 = 0
    · exact mem_union_right _ (evenMem j hj)
    · apply mem_union_left
      let r : Fin (M / 2) := ⟨j.val / 2, by have := j.isLt; omega⟩
      have hr : oddIndex r = j := Fin.ext (by change 2 * (j.val / 2) + 1 = j.val; omega)
      exact mem_image.mpr ⟨r, mem_univ _, congrArg C.col hr⟩
  have hodd : odds.card ≤ M / 2 := by
    simpa using (card_image_le (s := univ) (f := fun r => C.col (oddIndex r)))
  have hcols : (Set.range C.col).ncard ≤ M / 2 + 2 := by
    refine (Set.ncard_le_ncard cover).trans ?_
    rw [Set.ncard_coe_finset]
    exact (card_union_le ..).trans (Nat.add_le_add hodd hpatterns)
  refine ⟨hcols, ?_⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (finrank_span_le_card _).trans (by rwa [← Set.ncard_eq_toFinset_card'])

/-- Rounding logarithmic capacities up to whole bits costs strictly less than a factor
of two over a nonempty set of wires with at least two symbols apiece. -/
theorem alphabet_bit_capacity_bounds {E : Type*} (wires : Finset E) (hw : wires.Nonempty)
    (q : E → ℕ) (hq : ∀ e ∈ wires, 2 ≤ q e) :
    (∑ e ∈ wires, Real.logb 2 (q e)) ≤ ∑ e ∈ wires, (⌈Real.logb 2 (q e)⌉₊ : ℝ) ∧
      (∑ e ∈ wires, (⌈Real.logb 2 (q e)⌉₊ : ℝ)) < 2 * ∑ e ∈ wires, Real.logb 2 (q e) := by
  refine ⟨sum_le_sum (fun _ _ => Nat.le_ceil _), ?_⟩
  rw [mul_sum]
  apply sum_lt_sum_of_nonempty hw
  intro e he
  have hlo : 1 ≤ Real.logb 2 (q e) := by
    rw [← Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hq e he)
  linarith only [hlo, Nat.ceil_lt_add_one (zero_le_one.trans hlo)]

#print axioms divisibility_matrix_full_rank
#print axioms fixed_product_matrix_rank_eq
#print axioms cut_capacity_ge_range_card
#print axioms distinct_interface_edges_ge_four_m
#print axioms operand_split_shift_cut_ge
#print axioms tight_fermat_wire_bound
#print axioms compositeness_even_columns_at_most_two_types
#print axioms alphabet_bit_capacity_bounds

end ShorResearch.CommunicationAndWireLowerBounds
