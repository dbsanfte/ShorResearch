import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
Formalization of the adaptive Pauli coset dephasing total-variation bound and
exact rejection-sampling identities from `pauli_cosets.py`.

Let `X` be a finite control-register label set of cardinality `Q = |X|`,
`f : X → Y` the work-register label map (e.g., `x ↦ a^x mod N`), and
`coset : X → C` a partition of `X` into cosets (e.g., cosets `x + V_t` of a
transcript's realized Pauli shift span `V_t`).

Main results in `ShorResearch.PauliDephasing`:
1. `idealLeafMass_eq_workFiber_sum`: for any coset-block-diagonal effect `E`,
   the coset-fiber ideal leaf mass equals the Shor control-state Born
   probability `Re (∑ x y, (if f x = f y then 1 else 0) * E x y) / Q`.
2. `dephased_good_le_ideal`: for every positive semidefinite effect `E`,
   `dephasedGoodMass coset f E ≤ idealLeafMass coset f E`.
3. `sum_idealLeafMass_eq_one`, `sum_dephasedLeafMass_eq_one`, and
   `tv_ideal_dephased_le_bad`: for any adaptive family of coset-block-diagonal
   POVM effects `E : T → Matrix X X ℂ` summing to `1` (with coset partitions
   `coset t : X → C t` allowed to vary across transcripts `t`), both laws sum
   to `1` and `(1/2) * ∑ t, |ideal(t) - dephased(t)| ≤ ∑ t, dephasedBad(t)`.
4. `pauli_rejection_weight_le_card`, `rejectionWeight_le_card`,
   `rejectionWeight_le_two_pow`, `pauli_rejection_unbiased`, and
   `pauli_rejection_expected_weight_eq_one`: Cauchy-Schwarz bounds the
   likelihood ratio `L ≤ |S| ≤ 2^D`, and weighting baseline proposals by `L`
   reproduces the exact ideal leaf mass (with expected weight `1`).
5. `contiguous_block_maximally_mixed` and `contiguous_bitBlock_maximally_mixed`:
   when `f` is injective on every coset (in particular, on a contiguous block
   of `d` control bits starting at bit `j` whenever `2^d ≤ r / gcd(2^j, r)`),
   `dephasedBadMass = 0` and `idealLeafMass = dephasedLeafMass` identically.
-/

open Matrix
open scoped ComplexOrder

namespace ShorResearch.PauliDephasing

section CoreDefs

variable {X Y C Z : Type*}

/-- A matrix `E` is coset-block-diagonal with respect to `coset : X → C` if
every entry connecting two distinct cosets vanishes. -/
def IsCosetBlockDiag (coset : X → C) (E : Matrix X X ℂ) : Prop :=
  ∀ x y : X, coset x ≠ coset y → E x y = 0

/-- The coset-fiber `S(c, y) = {x ∈ X | coset x = c ∧ f x = y}`. -/
noncomputable def cosetFiber [Fintype X] (coset : X → C) (f : X → Y) (c : C) (y : Y) :
    Finset X :=
  @Finset.filter X (fun x => coset x = c ∧ f x = y) (Classical.decPred _) Finset.univ

/-- Indicator vector `1_S : X → ℂ` of a finite subset `S : Finset X`. -/
noncomputable def indicatorVec (S : Finset X) : X → ℂ :=
  fun x => @ite ℂ (x ∈ S) (Classical.propDecidable _) 1 0

/-- Computational-basis vector `e_x : X → ℂ` supported on `{x}`. -/
noncomputable def basisVec (x : X) : X → ℂ :=
  indicatorVec {x}

/-- Indicator vector `1_{S(c, y)} : X → ℂ` of the coset-fiber `(c, y)`. -/
noncomputable def fiberVec (coset : X → C) (f : X → Y) (c : C) (y : Y) : X → ℂ :=
  fun x => @ite ℂ (coset x = c ∧ f x = y) (Classical.propDecidable _) 1 0

/-- Ideal leaf mass obtained by summing the fiber quadratic forms
`Re (1_{S(c,y)}^* E 1_{S(c,y)})` over all cosets `c` and work labels `y`,
normalized by `Q = |X|`. -/
noncomputable def idealLeafMass [Fintype X] [Fintype C] [Fintype Y]
    (coset : X → C) (f : X → Y) (E : Matrix X X ℂ) : ℝ :=
  (∑ c : C, ∑ y : Y,
    (star (fiberVec coset f c y) ⬝ᵥ (E *ᵥ fiberVec coset f c y)).re) / (Fintype.card X : ℝ)

/-- Good computational-basis inputs: states `x` whose coset-fiber
`S(coset x, f x)` is a singleton `{x}` (cardinality `1`). -/
noncomputable def goodInputs [Fintype X] (coset : X → C) (f : X → Y) : Finset X :=
  Finset.univ.filter fun x => (cosetFiber coset f (coset x) (f x)).card = 1

/-- Bad computational-basis inputs: states `x` whose coset-fiber
`S(coset x, f x)` has cardinality at least `2` (a coset collision with the
same work label). -/
noncomputable def badInputs [Fintype X] (coset : X → C) (f : X → Y) : Finset X :=
  Finset.univ.filter fun x => 2 ≤ (cosetFiber coset f (coset x) (f x)).card

/-- Dephased (computational-basis) leaf mass `(∑ x, Re (E x x)) / |X|`. -/
noncomputable def dephasedLeafMass [Fintype X] (E : Matrix X X ℂ) : ℝ :=
  (∑ x : X, (E x x).re) / (Fintype.card X : ℝ)

/-- Good portion of the dephased leaf mass: sum of `Re (E x x) / |X|` over
inputs `x` whose coset-fiber `S(coset x, f x)` is a singleton `{x}`. -/
noncomputable def dephasedGoodMass [Fintype X] (coset : X → C) (f : X → Y)
    (E : Matrix X X ℂ) : ℝ :=
  (∑ x ∈ goodInputs coset f, (E x x).re) / (Fintype.card X : ℝ)

/-- Bad portion of the dephased leaf mass: sum of `Re (E x x) / |X|` over
inputs `x` whose coset-fiber `S(coset x, f x)` has cardinality at least `2`. -/
noncomputable def dephasedBadMass [Fintype X] (coset : X → C) (f : X → Y)
    (E : Matrix X X ℂ) : ℝ :=
  (∑ x ∈ badInputs coset f, (E x x).re) / (Fintype.card X : ℝ)

/-- Squared Euclidean (`ℓ²`) norm `∑ z, ‖v z‖^2` of a complex state vector. -/
noncomputable def normSq [Fintype Z] (v : Z → ℂ) : ℝ :=
  ∑ z : Z, ‖v z‖ ^ 2

/-- Exact rejection-sampling likelihood ratio
`L(K, S) = ‖K *ᵥ 1_S‖² / ∑ x ∈ S, ‖K *ᵥ e_x‖²` for a Kraus operator `K` and
coset-fiber `S`. -/
noncomputable def rejectionWeight [Fintype Z] [Fintype X]
    (K : Matrix Z X ℂ) (S : Finset X) : ℝ :=
  normSq (K *ᵥ indicatorVec S) / ∑ x ∈ S, normSq (K *ᵥ basisVec x)

end CoreDefs

section BasicHelpers

variable {X Y C Z : Type*}

private theorem mem_cosetFiber [Fintype X] {coset : X → C} {f : X → Y}
    {c : C} {y : Y} {x : X} :
    x ∈ cosetFiber coset f c y ↔ coset x = c ∧ f x = y := by
  simp [cosetFiber]

private theorem self_mem_cosetFiber [Fintype X] (coset : X → C) (f : X → Y) (x : X) :
    x ∈ cosetFiber coset f (coset x) (f x) :=
  mem_cosetFiber.mpr ⟨rfl, rfl⟩

private theorem indicatorVec_of_mem {S : Finset X} {x : X} (hx : x ∈ S) :
    indicatorVec S x = 1 := by
  simp [indicatorVec, hx]

private theorem indicatorVec_of_not_mem {S : Finset X} {x : X} (hx : x ∉ S) :
    indicatorVec S x = 0 := by
  simp [indicatorVec, hx]

private theorem fiberVec_eq_indicatorVec [Fintype X] (coset : X → C) (f : X → Y)
    (c : C) (y : Y) :
    fiberVec coset f c y = indicatorVec (cosetFiber coset f c y) := by
  funext x
  by_cases h : coset x = c ∧ f x = y
  · have hm : x ∈ cosetFiber coset f c y := mem_cosetFiber.mpr h
    simp [fiberVec, indicatorVec, h, hm]
  · have hm : x ∉ cosetFiber coset f c y := fun hx => h (mem_cosetFiber.mp hx)
    simp [fiberVec, indicatorVec, h, hm]

private theorem star_indicatorVec (S : Finset X) :
    star (indicatorVec S) = indicatorVec S := by
  funext x
  simp only [Pi.star_apply, indicatorVec]
  split_ifs <;> simp

private theorem sum_indicatorVec_mul [Fintype X] (S : Finset X) (g : X → ℂ) :
    ∑ x : X, indicatorVec S x * g x = ∑ x ∈ S, g x := by
  symm
  calc
    ∑ x ∈ S, g x = ∑ x ∈ S, indicatorVec S x * g x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [indicatorVec_of_mem hx]
    _ = ∑ x : X, indicatorVec S x * g x := by
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
      simp [indicatorVec_of_not_mem hx]

private theorem sum_mul_indicatorVec [Fintype X] (S : Finset X) (g : X → ℂ) :
    ∑ x : X, g x * indicatorVec S x = ∑ x ∈ S, g x := by
  simp_rw [mul_comm (g _) (indicatorVec S _)]
  exact sum_indicatorVec_mul S g

private theorem mulVec_indicatorVec [Fintype X] (K : Matrix Z X ℂ) (S : Finset X) (z : Z) :
    (K *ᵥ indicatorVec S) z = ∑ x ∈ S, K z x := by
  simpa [mulVec, dotProduct] using sum_mul_indicatorVec S (fun x => K z x)

private theorem mulVec_basisVec [Fintype X] (K : Matrix Z X ℂ) (x : X) (z : Z) :
    (K *ᵥ basisVec x) z = K z x := by
  simp [basisVec, mulVec_indicatorVec]

private theorem indicatorVec_quadForm [Fintype X] (E : Matrix X X ℂ) (S : Finset X) :
    star (indicatorVec S) ⬝ᵥ (E *ᵥ indicatorVec S) = ∑ x ∈ S, ∑ y ∈ S, E x y := by
  rw [star_indicatorVec]
  calc
    indicatorVec S ⬝ᵥ (E *ᵥ indicatorVec S)
      = ∑ x : X, indicatorVec S x * (E *ᵥ indicatorVec S) x := rfl
    _ = ∑ x ∈ S, (E *ᵥ indicatorVec S) x := sum_indicatorVec_mul S _
    _ = ∑ x ∈ S, ∑ y ∈ S, E x y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact mulVec_indicatorVec E S x

private theorem sum_univ_eq_sum_cosetFiber [Fintype X] [Fintype C] [Fintype Y]
    {M : Type*} [AddCommMonoid M] (coset : X → C) (f : X → Y) (g : X → M) :
    ∑ x : X, g x = ∑ c : C, ∑ y : Y, ∑ x ∈ cosetFiber coset f c y, g x := by
  classical
  symm
  rw [← Fintype.sum_prod_type']
  have hfilter : ∀ p : C × Y,
      cosetFiber coset f p.1 p.2 = Finset.univ.filter (fun x : X => (coset x, f x) = p) := by
    intro p
    ext x
    simp [mem_cosetFiber, Prod.ext_iff]
  simp_rw [hfilter]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) g

private theorem sum_fiber_quadForm [Fintype X] [Fintype C] [Fintype Y]
    (coset : X → C) (f : X → Y) (E : Matrix X X ℂ) :
    (∑ c : C, ∑ y : Y, star (fiberVec coset f c y) ⬝ᵥ (E *ᵥ fiberVec coset f c y)) =
      ∑ x : X, ∑ x' ∈ cosetFiber coset f (coset x) (f x), E x x' := by
  simp_rw [fiberVec_eq_indicatorVec, indicatorVec_quadForm]
  calc
    (∑ c : C, ∑ y : Y, ∑ x ∈ cosetFiber coset f c y, ∑ x' ∈ cosetFiber coset f c y, E x x')
      = ∑ c : C, ∑ y : Y, ∑ x ∈ cosetFiber coset f c y,
          ∑ x' ∈ cosetFiber coset f (coset x) (f x), E x x' := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
        refine Finset.sum_congr rfl fun x hx => ?_
        rcases mem_cosetFiber.mp hx with ⟨hc, hy⟩
        rw [hc, hy]
    _ = ∑ x : X, ∑ x' ∈ cosetFiber coset f (coset x) (f x), E x x' :=
        (sum_univ_eq_sum_cosetFiber coset f
          (fun x => ∑ x' ∈ cosetFiber coset f (coset x) (f x), E x x')).symm

private theorem posSemidef_re_quadForm_nonneg [Fintype X] {E : Matrix X X ℂ}
    (hE : E.PosSemidef) (v : X → ℂ) :
    0 ≤ (star v ⬝ᵥ (E *ᵥ v)).re :=
  (Complex.nonneg_iff.mp (hE.dotProduct_mulVec_nonneg v)).1

private theorem posSemidef_re_diag_nonneg {E : Matrix X X ℂ}
    (hE : E.PosSemidef) (x : X) :
    0 ≤ (E x x).re :=
  (Complex.nonneg_iff.mp (hE.diag_nonneg)).1

end BasicHelpers

section DephasingBounds

variable {X Y C : Type*}

/-- Membership in `goodInputs` is equivalent to `cosetFiber coset f (coset x) (f x) = {x}`. -/
theorem mem_goodInputs_iff_eq_singleton [Fintype X] {coset : X → C} {f : X → Y} {x : X} :
    x ∈ goodInputs coset f ↔ cosetFiber coset f (coset x) (f x) = {x} := by
  simp only [goodInputs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hcard
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    have hx : x ∈ ({a} : Finset X) := ha ▸ self_mem_cosetFiber coset f x
    have hxa : x = a := Finset.mem_singleton.mp hx
    rwa [← hxa] at ha
  · intro hsing
    simp [hsing]

/-- Membership in `badInputs` is equivalent to the existence of a distinct partner `x'`
in the same coset with the same work label. -/
theorem mem_badInputs_iff_exists_collision [Fintype X] {coset : X → C} {f : X → Y} {x : X} :
    x ∈ badInputs coset f ↔ ∃ x' : X, x' ≠ x ∧ coset x' = coset x ∧ f x' = f x := by
  classical
  simp only [badInputs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hcard
    have hgt : 1 < (cosetFiber coset f (coset x) (f x)).card := by omega
    rcases Finset.one_lt_card.mp hgt with ⟨a, ha, b, hb, hab⟩
    by_cases hax : a = x
    · refine ⟨b, ?_, (mem_cosetFiber.mp hb).1, (mem_cosetFiber.mp hb).2⟩
      intro hbx
      exact hab (hax.trans hbx.symm)
    · exact ⟨a, hax, (mem_cosetFiber.mp ha).1, (mem_cosetFiber.mp ha).2⟩
  · rintro ⟨x', hne, hc, hf⟩
    have hpair : ({x, x'} : Finset X) ⊆ cosetFiber coset f (coset x) (f x) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact self_mem_cosetFiber coset f u
      · rw [Finset.mem_singleton.mp hu']
        exact mem_cosetFiber.mpr ⟨hc, hf⟩
    have h2 : ({x, x'} : Finset X).card = 2 := Finset.card_pair hne.symm
    exact h2 ▸ Finset.card_le_card hpair

/-- Every computational-basis input is either good (singleton coset-fiber) or
bad (coset-fiber of size at least `2`), and the two sets are disjoint. -/
theorem dephasedLeafMass_eq_good_add_bad [Fintype X] (coset : X → C) (f : X → Y)
    (E : Matrix X X ℂ) :
    dephasedLeafMass E = dephasedGoodMass coset f E + dephasedBadMass coset f E := by
  classical
  have hdisj : Disjoint (goodInputs coset f) (badInputs coset f) := by
    rw [Finset.disjoint_left]
    intro x hgood hbad
    simp only [goodInputs, badInputs, Finset.mem_filter, Finset.mem_univ, true_and] at hgood hbad
    omega
  have hunion : goodInputs coset f ∪ badInputs coset f = Finset.univ := by
    ext x
    simp only [goodInputs, badInputs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have hpos : 1 ≤ (cosetFiber coset f (coset x) (f x)).card :=
      Finset.one_le_card.mpr ⟨x, self_mem_cosetFiber coset f x⟩
    omega
  simp only [dephasedLeafMass, dephasedGoodMass, dephasedBadMass]
  rw [← add_div, ← Finset.sum_union hdisj, hunion]

/-- For a coset-block-diagonal effect `E`, the coset-decomposed ideal leaf mass
equals the Shor control-state Born probability
`Re (∑ x, ∑ y, (if f x = f y then 1 else 0) * E x y) / |X|`. -/
theorem idealLeafMass_eq_workFiber_sum [Fintype X] [Fintype C] [Fintype Y] [DecidableEq Y]
    {coset : X → C} {f : X → Y} {E : Matrix X X ℂ}
    (hdiag : IsCosetBlockDiag coset E) :
    idealLeafMass coset f E =
      (∑ x : X, ∑ x' : X, (if f x = f x' then (1 : ℂ) else 0) * E x x').re /
        (Fintype.card X : ℝ) := by
  unfold idealLeafMass
  congr 1
  have hre : (∑ c : C, ∑ y : Y, (star (fiberVec coset f c y) ⬝ᵥ
      (E *ᵥ fiberVec coset f c y)).re) =
      (∑ c : C, ∑ y : Y, star (fiberVec coset f c y) ⬝ᵥ (E *ᵥ fiberVec coset f c y)).re := by
    simp [Complex.re_sum]
  rw [hre, sum_fiber_quadForm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    ∑ x' ∈ cosetFiber coset f (coset x) (f x), E x x'
      = ∑ x' ∈ cosetFiber coset f (coset x) (f x),
          (if f x = f x' then (1 : ℂ) else 0) * E x x' := by
        refine Finset.sum_congr rfl fun x' hx' => ?_
        have hf : f x' = f x := (mem_cosetFiber.mp hx').2
        simp [hf]
    _ = ∑ x' : X, (if f x = f x' then (1 : ℂ) else 0) * E x x' := by
        refine Finset.sum_subset (Finset.subset_univ _) fun x' _ hx' => ?_
        by_cases hfx : f x = f x'
        · have hc : coset x ≠ coset x' := by
            intro hceq
            exact hx' (mem_cosetFiber.mpr ⟨hceq.symm, hfx.symm⟩)
          simp [hdiag x x' hc]
        · simp [hfx]

/-- Pointwise dephasing lower bound: for every positive semidefinite effect `E`,
the good dephased leaf mass is at most the ideal leaf mass. -/
theorem dephased_good_le_ideal [Fintype X] [Fintype C] [Fintype Y]
    {coset : X → C} {f : X → Y} {E : Matrix X X ℂ}
    (hE : E.PosSemidef) :
    dephasedGoodMass coset f E ≤ idealLeafMass coset f E := by
  classical
  unfold dephasedGoodMass idealLeafMass
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let φ : X → C × Y := fun x => (coset x, f x)
  let g : C × Y → ℝ := fun p =>
    (star (fiberVec coset f p.1 p.2) ⬝ᵥ (E *ᵥ fiberVec coset f p.1 p.2)).re
  have hg_nonneg : ∀ p : C × Y, 0 ≤ g p := fun p =>
    posSemidef_re_quadForm_nonneg hE (fiberVec coset f p.1 p.2)
  have hterm : ∀ x ∈ goodInputs coset f, (E x x).re = g (φ x) := by
    intro x hx
    have hsing : cosetFiber coset f (coset x) (f x) = {x} :=
      mem_goodInputs_iff_eq_singleton.mp hx
    simp only [g, φ, fiberVec_eq_indicatorVec, hsing, indicatorVec_quadForm, Finset.sum_singleton]
  have hinj : Set.InjOn φ (goodInputs coset f : Set X) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hsing : cosetFiber coset f (coset x₁) (f x₁) = {x₁} :=
      mem_goodInputs_iff_eq_singleton.mp hx₁
    have hmem : x₂ ∈ cosetFiber coset f (coset x₁) (f x₁) := by
      rw [mem_cosetFiber]
      exact ⟨(Prod.mk.inj hEq).1.symm, (Prod.mk.inj hEq).2.symm⟩
    rw [hsing, Finset.mem_singleton] at hmem
    exact hmem.symm
  calc
    ∑ x ∈ goodInputs coset f, (E x x).re
      = ∑ x ∈ goodInputs coset f, g (φ x) := Finset.sum_congr rfl hterm
    _ = ∑ p ∈ (goodInputs coset f).image φ, g p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p : C × Y, g p :=
        Finset.sum_le_univ_sum_of_nonneg hg_nonneg
    _ = ∑ c : C, ∑ y : Y,
          (star (fiberVec coset f c y) ⬝ᵥ (E *ᵥ fiberVec coset f c y)).re :=
        Fintype.sum_prod_type g

/-- For a positive semidefinite effect `E`, the bad dephased mass is nonnegative. -/
theorem dephasedBadMass_nonneg [Fintype X] {coset : X → C} {f : X → Y} {E : Matrix X X ℂ}
    (hE : E.PosSemidef) :
    0 ≤ dephasedBadMass coset f E := by
  unfold dephasedBadMass
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun x _ => posSemidef_re_diag_nonneg hE x

end DephasingBounds

section POVMBounds

variable {T X Y : Type*}

/-- For any POVM family summing to `1` on a nonempty register `X`, the dephased
leaf masses sum to `1`. -/
theorem sum_dephasedLeafMass_eq_one [Fintype T] [Fintype X] [DecidableEq X] [Nonempty X]
    {E : T → Matrix X X ℂ} (hsum : ∑ t : T, E t = 1) :
    (∑ t : T, dephasedLeafMass (E t)) = 1 := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dephasedLeafMass]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hdiag_sum : ∀ x : X, (∑ t : T, (E t x x).re) = 1 := by
    intro x
    rw [← Complex.re_sum]
    have hentry : (∑ t : T, E t x x) = (∑ t : T, E t) x x := by
      simp [Matrix.sum_apply]
    rw [hentry, hsum]
    simp
  simp_rw [hdiag_sum]
  simp [hcard]

/-- For any adaptive POVM family whose leaf effects `E t` are coset-block-diagonal
with respect to transcript-dependent coset partitions `coset t : X → C t` and sum
to `1`, the ideal leaf masses sum to `1`. -/
theorem sum_idealLeafMass_eq_one [Fintype T] [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y]
    {C : T → Type*} [∀ t, Fintype (C t)]
    {coset : ∀ t, X → C t} {f : X → Y} {E : T → Matrix X X ℂ}
    (hdiag : ∀ t : T, IsCosetBlockDiag (coset t) (E t))
    (hsum : ∑ t : T, E t = 1) :
    (∑ t : T, idealLeafMass (coset t) f (E t)) = 1 := by
  classical
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ t : T, idealLeafMass (coset t) f (E t) =
      (∑ x : X, ∑ x' : X, (if f x = f x' then (1 : ℂ) else 0) * E t x x').re /
        (Fintype.card X : ℝ) := fun t => idealLeafMass_eq_workFiber_sum (hdiag t)
  simp_rw [hterm]
  rw [← Finset.sum_div, ← Complex.re_sum]
  have hdouble :
      (∑ t : T, ∑ x : X, ∑ x' : X, (if f x = f x' then (1 : ℂ) else 0) * E t x x') =
        (Fintype.card X : ℂ) := by
    rw [Finset.sum_comm]
    calc
      (∑ x : X, ∑ t : T, ∑ x' : X, (if f x = f x' then (1 : ℂ) else 0) * E t x x')
        = ∑ x : X, ∑ x' : X, ∑ t : T, (if f x = f x' then (1 : ℂ) else 0) * E t x x' := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : X, ∑ x' : X, (if f x = f x' then (1 : ℂ) else 0) * (∑ t : T, E t x x') := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ x : X, ∑ x' : X, (if f x = f x' then (1 : ℂ) else 0) * (1 : Matrix X X ℂ) x x' := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
          have hentry : (∑ t : T, E t x x') = (∑ t : T, E t) x x' := by
            simp [Matrix.sum_apply]
          rw [hentry, hsum]
      _ = ∑ x : X, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [Matrix.one_apply]
      _ = (Fintype.card X : ℂ) := by simp
  rw [hdouble]
  simp [hcard]

/-- Adaptive Pauli coset dephasing TV bound (`pauli_cosets.py`): for any finite
family of coset-block-diagonal POVM leaf effects `E : T → Matrix X X ℂ` (with
coset partitions `coset t : X → C t` allowed to depend on the transcript `t`),
the total variation distance between the ideal and dephased transcript laws is
at most the total bad dephased probability. -/
theorem tv_ideal_dephased_le_bad [Fintype T] [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y]
    {C : T → Type*} [∀ t, Fintype (C t)]
    {coset : ∀ t, X → C t} {f : X → Y} {E : T → Matrix X X ℂ}
    (hpsd : ∀ t : T, (E t).PosSemidef)
    (hdiag : ∀ t : T, IsCosetBlockDiag (coset t) (E t))
    (hsum : ∑ t : T, E t = 1) :
    (1 / 2 : ℝ) * ∑ t : T, |idealLeafMass (coset t) f (E t) - dephasedLeafMass (E t)| ≤
      ∑ t : T, dephasedBadMass (coset t) f (E t) := by
  let p : T → ℝ := fun t => idealLeafMass (coset t) f (E t)
  let q : T → ℝ := fun t => dephasedLeafMass (E t)
  let g : T → ℝ := fun t => dephasedGoodMass (coset t) f (E t)
  let b : T → ℝ := fun t => dephasedBadMass (coset t) f (E t)
  have hp : ∑ t : T, p t = 1 := sum_idealLeafMass_eq_one hdiag hsum
  have hq : ∑ t : T, q t = 1 := sum_dephasedLeafMass_eq_one hsum
  have hsplit : ∀ t : T, |p t - q t| = (p t - q t) + 2 * max 0 (q t - p t) := by
    intro t
    rcases le_total (p t) (q t) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
      ring
  have htv : (1 / 2 : ℝ) * ∑ t : T, |p t - q t| = ∑ t : T, max 0 (q t - p t) := by
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp, hq, sub_self, zero_add,
      ← Finset.mul_sum]
    ring
  rw [show (1 / 2 : ℝ) * ∑ t : T, |idealLeafMass (coset t) f (E t) - dephasedLeafMass (E t)| =
      ∑ t : T, max 0 (q t - p t) from htv]
  refine Finset.sum_le_sum fun t _ => ?_
  have hgood_le : g t ≤ p t := dephased_good_le_ideal (hpsd t)
  have hdecomp : q t = g t + b t := dephasedLeafMass_eq_good_add_bad (coset t) f (E t)
  have hb_nonneg : 0 ≤ b t := dephasedBadMass_nonneg (hpsd t)
  exact max_le hb_nonneg (by linarith)

end POVMBounds

section RejectionSampling

variable {T X Y C Z : Type*}

/-- The squared `ℓ²` norm of `K *ᵥ v` equals the real part of the quadratic
form of the effect `E = Kᴴ * K` evaluated at `v`. -/
theorem normSq_mulVec_eq_re_quadForm [Fintype Z] [Fintype X]
    (K : Matrix Z X ℂ) (v : X → ℂ) :
    normSq (K *ᵥ v) = (star v ⬝ᵥ ((Kᴴ * K) *ᵥ v)).re := by
  have hform : star v ⬝ᵥ ((Kᴴ * K) *ᵥ v) = star (K *ᵥ v) ⬝ᵥ (K *ᵥ v) := by
    simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  rw [hform, dotProduct, Complex.re_sum]
  unfold normSq
  refine Finset.sum_congr rfl fun z _ => ?_
  have hmul : star ((K *ᵥ v) z) * (K *ᵥ v) z = ((‖(K *ᵥ v) z‖ ^ 2 : ℝ) : ℂ) := by
    simpa [RCLike.star_def, Complex.ofReal_pow] using Complex.conj_mul' ((K *ᵥ v) z)
  rw [Pi.star_apply, hmul, Complex.ofReal_re]

/-- Cauchy-Schwarz fiber energy bound (`pauli_cosets.py`): for any Kraus
operator `K : Matrix Z X ℂ` and finite fiber `S : Finset X`,
`‖K *ᵥ 1_S‖² ≤ |S| * ∑ x ∈ S, ‖K *ᵥ e_x‖²`. -/
theorem pauli_rejection_weight_le_card [Fintype Z] [Fintype X]
    (K : Matrix Z X ℂ) (S : Finset X) :
    normSq (K *ᵥ indicatorVec S) ≤ (S.card : ℝ) * ∑ x ∈ S, normSq (K *ᵥ basisVec x) := by
  unfold normSq
  simp_rw [mulVec_indicatorVec, mulVec_basisVec]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have htri : ‖∑ x ∈ S, K z x‖ ≤ ∑ x ∈ S, ‖K z x‖ := norm_sum_le S (fun x => K z x)
  calc
    ‖∑ x ∈ S, K z x‖ ^ 2
      ≤ (∑ x ∈ S, ‖K z x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (S.card : ℝ) * ∑ x ∈ S, ‖K z x‖ ^ 2 := sq_sum_le_card_mul_sum_sq

/-- The rejection-sampling likelihood ratio is always nonnegative. -/
theorem rejectionWeight_nonneg [Fintype Z] [Fintype X]
    (K : Matrix Z X ℂ) (S : Finset X) :
    0 ≤ rejectionWeight K S := by
  unfold rejectionWeight normSq
  refine div_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The rejection-sampling likelihood ratio satisfies `L(K, S) ≤ |S|`. -/
theorem rejectionWeight_le_card [Fintype Z] [Fintype X]
    (K : Matrix Z X ℂ) (S : Finset X) :
    rejectionWeight K S ≤ (S.card : ℝ) := by
  unfold rejectionWeight
  set denom : ℝ := ∑ x ∈ S, normSq (K *ᵥ basisVec x)
  have hdenom_nonneg : 0 ≤ denom :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hdenom_nonneg with h0 | hpos
  · rw [← h0, div_zero]
    exact Nat.cast_nonneg _
  · exact (div_le_iff₀ hpos).mpr (pauli_rejection_weight_le_card K S)

/-- When a fiber `S` lies inside a coset of cardinality at most `2^D` (e.g., a
coset of a binary subspace of rank at most `D`), the likelihood ratio satisfies
`L(K, S) ≤ 2^D`. -/
theorem rejectionWeight_le_two_pow [Fintype Z] [Fintype X]
    (K : Matrix Z X ℂ) {S coset : Finset X} {D : ℕ}
    (hsub : S ⊆ coset) (hcard : coset.card ≤ 2 ^ D) :
    rejectionWeight K S ≤ (2 : ℝ) ^ D := by
  calc
    rejectionWeight K S ≤ (S.card : ℝ) := rejectionWeight_le_card K S
    _ ≤ (coset.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((2 ^ D : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (2 : ℝ) ^ D := by push_cast; rfl

/-- Fiber-level unbiasedness: weighting the baseline fiber mass
`∑ x ∈ S, ‖K *ᵥ e_x‖²` by `L(K, S)` reproduces `‖K *ᵥ 1_S‖²` identically
(even when the baseline denominator vanishes). -/
theorem pauli_rejection_fiber_unbiased [Fintype Z] [Fintype X]
    (K : Matrix Z X ℂ) (S : Finset X) :
    ∑ x ∈ S, normSq (K *ᵥ basisVec x) * rejectionWeight K S =
      normSq (K *ᵥ indicatorVec S) := by
  rw [← Finset.sum_mul]
  unfold rejectionWeight
  set denom : ℝ := ∑ x ∈ S, normSq (K *ᵥ basisVec x)
  by_cases h0 : denom = 0
  · have hle : normSq (K *ᵥ indicatorVec S) ≤ 0 := by
      have h := pauli_rejection_weight_le_card K S
      simpa [denom, h0] using h
    have hge : 0 ≤ normSq (K *ᵥ indicatorVec S) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnum : normSq (K *ᵥ indicatorVec S) = 0 := le_antisymm hle hge
    simp [h0, hnum]
  · exact mul_div_cancel₀ _ h0

/-- Exact rejection-sampling unbiasedness (`pauli_cosets.py`): weighting each
baseline proposal `(x, t)` by its coset-fiber likelihood ratio `L(K, S(x))`
reproduces the exact ideal leaf probability of the effect `E = Kᴴ * K`. -/
theorem pauli_rejection_unbiased [Fintype Z] [Fintype X] [Fintype C] [Fintype Y]
    (coset : X → C) (f : X → Y) (K : Matrix Z X ℂ) :
    (∑ x : X, normSq (K *ᵥ basisVec x) *
      rejectionWeight K (cosetFiber coset f (coset x) (f x))) / (Fintype.card X : ℝ) =
      idealLeafMass coset f (Kᴴ * K) := by
  unfold idealLeafMass
  congr 1
  rw [sum_univ_eq_sum_cosetFiber coset f]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
  calc
    ∑ x ∈ cosetFiber coset f c y,
        normSq (K *ᵥ basisVec x) * rejectionWeight K (cosetFiber coset f (coset x) (f x))
      = ∑ x ∈ cosetFiber coset f c y,
          normSq (K *ᵥ basisVec x) * rejectionWeight K (cosetFiber coset f c y) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rcases mem_cosetFiber.mp hx with ⟨hc, hy⟩
        rw [hc, hy]
    _ = normSq (K *ᵥ indicatorVec (cosetFiber coset f c y)) :=
        pauli_rejection_fiber_unbiased K (cosetFiber coset f c y)
    _ = (star (fiberVec coset f c y) ⬝ᵥ ((Kᴴ * K) *ᵥ fiberVec coset f c y)).re := by
        rw [fiberVec_eq_indicatorVec, normSq_mulVec_eq_re_quadForm]

/-- For a complete adaptive Kraus family whose leaf effects `(K t)ᴴ * K t` are
coset-block-diagonal and sum to `1`, the expected likelihood weight under the
baseline distribution is `E[L] = 1`. -/
theorem pauli_rejection_expected_weight_eq_one [Fintype T] [Fintype Z] [Fintype X]
    [DecidableEq X] [Nonempty X] {C : T → Type*}
    {coset : ∀ t, X → C t} {f : X → Y} {K : T → Matrix Z X ℂ}
    (hdiag : ∀ t : T, IsCosetBlockDiag (coset t) ((K t)ᴴ * K t))
    (hsum : ∑ t : T, (K t)ᴴ * K t = 1) :
    (∑ t : T, (∑ x : X, normSq (K t *ᵥ basisVec x) *
      rejectionWeight (K t) (cosetFiber (coset t) f (coset t x) (f x))) /
        (Fintype.card X : ℝ)) = 1 := by
  let f' : X → Set.range f := fun x => ⟨f x, ⟨x, rfl⟩⟩
  let coset' : ∀ t, X → Set.range (coset t) := fun t x => ⟨coset t x, ⟨x, rfl⟩⟩
  let _ : Fintype (Set.range f) := Fintype.ofFinite _
  let _ : ∀ t, Fintype (Set.range (coset t)) := fun t => Fintype.ofFinite _
  have hfib : ∀ t x, cosetFiber (coset t) f (coset t x) (f x) =
      cosetFiber (coset' t) f' (coset' t x) (f' x) := by
    intro t x
    ext x'
    simp [mem_cosetFiber, coset', f', Subtype.ext_iff]
  have hdiag' : ∀ t, IsCosetBlockDiag (coset' t) ((K t)ᴴ * K t) := by
    intro t x₁ x₂ hne
    apply hdiag t x₁ x₂
    intro heq
    exact hne (Subtype.ext heq)
  simp_rw [hfib, pauli_rejection_unbiased]
  exact sum_idealLeafMass_eq_one hdiag' hsum

end RejectionSampling

section ContiguousBlock

variable {X Y C : Type*}

/-- If every coset has all distinct work labels (`f` is injective on each
coset), then the bad dephased mass vanishes and the ideal leaf mass equals the
dephased (maximally mixed) leaf mass identically. -/
theorem contiguous_block_maximally_mixed [Fintype X] [Fintype C] [Fintype Y]
    {coset : X → C} {f : X → Y} (E : Matrix X X ℂ)
    (hinj : ∀ x y : X, coset x = coset y → f x = f y → x = y) :
    dephasedBadMass coset f E = 0 ∧ idealLeafMass coset f E = dephasedLeafMass E := by
  have hsing : ∀ x : X, cosetFiber coset f (coset x) (f x) = {x} := by
    intro x
    ext x'
    rw [mem_cosetFiber, Finset.mem_singleton]
    exact ⟨fun ⟨hc, hf⟩ => hinj x' x hc hf, fun h => h ▸ ⟨rfl, rfl⟩⟩
  constructor
  · have hbad : badInputs coset f = ∅ := by
      ext x
      simp only [badInputs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le, hsing x, Finset.card_singleton]
      omega
    simp [dephasedBadMass, hbad]
  · unfold idealLeafMass dephasedLeafMass
    congr 1
    have hre : (∑ c : C, ∑ y : Y,
        (star (fiberVec coset f c y) ⬝ᵥ (E *ᵥ fiberVec coset f c y)).re) =
        (∑ c : C, ∑ y : Y,
          star (fiberVec coset f c y) ⬝ᵥ (E *ᵥ fiberVec coset f c y)).re := by
      simp [Complex.re_sum]
    rw [hre, sum_fiber_quadForm, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hsing x]

/-- Coset label of `x : Fin Q` for a contiguous block of `d` control bits
starting at bit `j`: records all bits strictly below `j` and all bits at or
above `j + d`. -/
def contiguousBlockCoset (j d Q : ℕ) (x : Fin Q) : Fin (2 ^ j) × Fin Q :=
  (⟨x.val % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩,
   ⟨x.val / 2 ^ (j + d), (Nat.div_le_self x.val _).trans_lt x.isLt⟩)

/-- Arithmetic criterion from `pauli_cosets.py`: on a contiguous block of `d`
control bits starting at bit `j`, any work-label function `f` whose collisions
satisfy `r ∣ (y - x)` (for `x ≤ y`) is injective on every coset whenever
`2^d ≤ r / gcd(2^j, r)`. -/
theorem contiguous_bitBlock_injective {Y : Type*} {j d Q r : ℕ} {f : Fin Q → Y}
    (hperiod : ∀ x y : Fin Q, x.val ≤ y.val → f x = f y → r ∣ (y.val - x.val))
    (hbound : 2 ^ d ≤ r / Nat.gcd (2 ^ j) r) :
    ∀ x y : Fin Q,
      contiguousBlockCoset j d Q x = contiguousBlockCoset j d Q y → f x = f y → x = y := by
  have hdecomp : ∀ n : ℕ,
      n = n % 2 ^ j + 2 ^ j * ((n / 2 ^ j) % 2 ^ d) + 2 ^ (j + d) * (n / 2 ^ (j + d)) := by
    intro n
    have h1 : n % 2 ^ j + 2 ^ j * (n / 2 ^ j) = n := Nat.mod_add_div n (2 ^ j)
    have h2 : (n / 2 ^ j) % 2 ^ d + 2 ^ d * ((n / 2 ^ j) / 2 ^ d) = n / 2 ^ j :=
      Nat.mod_add_div (n / 2 ^ j) (2 ^ d)
    have h3 : (n / 2 ^ j) / 2 ^ d = n / 2 ^ (j + d) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    calc
      n = n % 2 ^ j + 2 ^ j * (n / 2 ^ j) := h1.symm
      _ = n % 2 ^ j + 2 ^ j * ((n / 2 ^ j) % 2 ^ d + 2 ^ d * (n / 2 ^ (j + d))) := by
        rw [← h3, h2]
      _ = n % 2 ^ j + 2 ^ j * ((n / 2 ^ j) % 2 ^ d) + 2 ^ (j + d) * (n / 2 ^ (j + d)) := by
        rw [pow_add]
        ring
  have haux : ∀ x y : Fin Q, x.val ≤ y.val →
      contiguousBlockCoset j d Q x = contiguousBlockCoset j d Q y → f x = f y → x = y := by
    intro x y hle hcos hf
    have hmod : x.val % 2 ^ j = y.val % 2 ^ j := by
      simpa [contiguousBlockCoset] using congrArg (fun p => p.1.val) hcos
    have hdiv : x.val / 2 ^ (j + d) = y.val / 2 ^ (j + d) := by
      simpa [contiguousBlockCoset] using congrArg (fun p => p.2.val) hcos
    set mx := (x.val / 2 ^ j) % 2 ^ d
    set my := (y.val / 2 ^ j) % 2 ^ d
    have hx : x.val = y.val % 2 ^ j + 2 ^ j * mx + 2 ^ (j + d) * (y.val / 2 ^ (j + d)) := by
      simpa [mx, hmod, hdiv] using hdecomp x.val
    have hy : y.val = y.val % 2 ^ j + 2 ^ j * my + 2 ^ (j + d) * (y.val / 2 ^ (j + d)) := by
      simpa [my] using hdecomp y.val
    have hmx_le : mx ≤ my := by
      have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
      have hmul : 2 ^ j * mx ≤ 2 ^ j * my := by omega
      exact Nat.le_of_mul_le_mul_left hmul hpos
    have hdiff : y.val - x.val = 2 ^ j * (my - mx) := by
      have hmul : 2 ^ j * (my - mx) = 2 ^ j * my - 2 ^ j * mx := Nat.mul_sub_left_distrib _ _ _
      omega
    have hdvd : r ∣ 2 ^ j * (my - mx) := hdiff ▸ hperiod x y hle hf
    set g := Nat.gcd (2 ^ j) r
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r (Nat.two_pow_pos j)
    have hcop : Nat.Coprime (r / g) (2 ^ j / g) :=
      (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have hdvd' : r / g ∣ (2 ^ j / g) * (my - mx) := by
      have hr_eq : g * (r / g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right (2 ^ j) r)
      have h2_eq : g * (2 ^ j / g) = 2 ^ j := Nat.mul_div_cancel' (Nat.gcd_dvd_left (2 ^ j) r)
      have hdvd_g : g * (r / g) ∣ g * ((2 ^ j / g) * (my - mx)) := by
        rw [hr_eq, ← mul_assoc, h2_eq]
        exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd_g
    have hdvd_diff : r / g ∣ my - mx := hcop.dvd_of_dvd_mul_left hdvd'
    have hlt : my - mx < r / g := by
      have hmy_lt : my < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      omega
    have hzero : my - mx = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt
    rw [hzero, mul_zero] at hdiff
    have hval : x.val = y.val := by omega
    exact Fin.ext hval
  intro x y hcos hf
  rcases le_total x.val y.val with hle | hle
  · exact haux x y hle hcos hf
  · exact (haux y x hle hcos.symm hf.symm).symm

/-- Any effect block-diagonal on a contiguous block of `d` control bits starting
at bit `j` has zero bad mass and maximally mixed readout whenever
`2^d ≤ r / gcd(2^j, r)`. -/
theorem contiguous_bitBlock_maximally_mixed {Y : Type*} [Fintype Y]
    {j d Q r : ℕ} {f : Fin Q → Y} (E : Matrix (Fin Q) (Fin Q) ℂ)
    (hperiod : ∀ x y : Fin Q, x.val ≤ y.val → f x = f y → r ∣ (y.val - x.val))
    (hbound : 2 ^ d ≤ r / Nat.gcd (2 ^ j) r) :
    dephasedBadMass (contiguousBlockCoset j d Q) f E = 0 ∧
      idealLeafMass (contiguousBlockCoset j d Q) f E = dephasedLeafMass E :=
  contiguous_block_maximally_mixed E (contiguous_bitBlock_injective hperiod hbound)

end ContiguousBlock

#print axioms idealLeafMass_eq_workFiber_sum
#print axioms dephased_good_le_ideal
#print axioms sum_dephasedLeafMass_eq_one
#print axioms sum_idealLeafMass_eq_one
#print axioms tv_ideal_dephased_le_bad
#print axioms pauli_rejection_weight_le_card
#print axioms rejectionWeight_le_card
#print axioms rejectionWeight_le_two_pow
#print axioms pauli_rejection_unbiased
#print axioms pauli_rejection_expected_weight_eq_one
#print axioms contiguous_block_maximally_mixed
#print axioms contiguous_bitBlock_maximally_mixed

end ShorResearch.PauliDephasing
