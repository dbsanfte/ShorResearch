import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators

/-!
# Planar Hamming yokes and extended BCH codes

On the binary cube of dimension at least three, degree-one Reed–Muller checks are
mutually orthogonal.
Their common kernel is the extended Hamming code. Its weight-four words are counted
by completing each three-site support with the sum of its labels. On a square grid,
the check count and payload give a strict comparison of patch sites per encoded qubit.

For extended BCH checks, a support has even weight and vanishing linear and cubic sums.
A collision between two triples gives a weight-six word. An affine image intersects it
in exactly one site, certifying a pair of anticommuting logical operators. At length
128 the syndrome rank, Gram matrix and distance give the CSS parameters `[[128, 98, 6]]`.
-/

namespace ShorResearch.PlanarYokedHammingAndBchCodes

open Finset
open scoped CharTwo

section Hamming

/-- Fixing at most two binary coordinates leaves a subcube of even cardinality when `3 ≤ r`. -/
theorem rm1_orthogonal_in_F2 {r : ℕ} (hr : 3 ≤ r) (s : Finset (Fin r))
    (hs : s.card ≤ 2) (v : Fin r → ZMod 2) :
    Even ((univ : Finset (Fin r → ZMod 2)).filter
      (fun x => ∀ i ∈ s, x i = v i)).card := by
  classical
  let f := fun i => if i ∈ s then ({v i} : Finset (ZMod 2)) else univ
  have E : (univ.filter (fun x : Fin r → ZMod 2 => ∀ i ∈ s, x i = v i)) =
      Fintype.piFinset f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ s <;> simp [f, hi, h]
    · intro h i hi
      simpa [f, hi] using h i
  obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
    by_contra! h
    have h' : s = univ := eq_univ_of_forall h
    simp [h'] at hs
    omega
  rw [E, Fintype.card_piFinset, even_iff_two_dvd]
  simpa [f, hj, ZMod.card] using
    dvd_prod_of_mem (fun i => (f i).card) (mem_univ j)

/-- The binary monomial indexed by `s`, equal to one when every coordinate in `s` is one.
The empty set gives the constant check, and singletons give coordinate checks. -/
def coordinateMonomial {r : ℕ} (s : Finset (Fin r)) (x : Fin r → ZMod 2) : ZMod 2 :=
  if ∀ i ∈ s, x i = 1 then 1 else 0

/-- Any two affine check words on the binary cube have zero inner product when `3 ≤ r`.
This is the CSS Gram identity for the degree-one Reed–Muller checks. -/
theorem affine_orthogonal {r : ℕ} (hr : 3 ≤ r) (p q : Finset (Finset (Fin r)))
    (hp : ∀ s ∈ p, s.card ≤ 1) (hq : ∀ t ∈ q, t.card ≤ 1) :
    ∑ x, (∑ s ∈ p, coordinateMonomial s x) * (∑ t ∈ q, coordinateMonomial t x) = 0 := by
  have prod (s t : Finset (Fin r)) (x : Fin r → ZMod 2) :
      coordinateMonomial s x * coordinateMonomial t x = coordinateMonomial (s ∪ t) x := by
    simp only [coordinateMonomial, forall_mem_union]
    split_ifs <;> simp_all
  have inner (s t : Finset (Fin r)) (hs : s ∈ p) (ht : t ∈ q) :
      ∑ x, coordinateMonomial s x * coordinateMonomial t x = 0 := by
    have hcard : (s ∪ t).card ≤ 2 :=
      (card_union_le _ _).trans (Nat.add_le_add (hp s hs) (hq t ht))
    have h := rm1_orthogonal_in_F2 hr (s ∪ t) hcard (fun _ => 1)
    simp_rw [prod, coordinateMonomial]
    simp [CharTwo.natCast_eq_ite]
    simpa only [mem_union] using h
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro s hs
  rw [sum_comm]
  exact sum_eq_zero fun t ht => inner s t hs ht

variable {R : Type*} [CommRing R] [CharP R 2]

/-- Every nonempty support passing the extended Hamming parity checks has weight at least four. -/
theorem ext_hamming_dist_ge_four (s : Finset R) (hn : s.Nonempty)
    (he : Even s.card) (hz : ∑ x ∈ s, x = 0) : 4 ≤ s.card := by
  classical
  by_contra! h
  obtain ⟨j, hj⟩ := he
  have hp := hn.card_pos
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (show s.card = 2 by omega)
  simp [hxy] at hz
  exact hxy (by simpa using eq_neg_of_add_eq_zero_left hz)

/-- In characteristic two the sum of three distinct labels is a fourth, distinct label. -/
private theorem sum_notMem_of_card_three (s : Finset R) (hs : s.card = 3) :
    (∑ x ∈ s, x) ∉ s := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hs
  simp [hab, hac, hbc]
  grind [CharTwo.add_self_eq_zero]

/-- Four-site supports whose labels sum to zero. On the binary cube these pass every
extended Hamming parity check. -/
def weightFourParitySupports (R : Type*) [CommRing R] [DecidableEq R] [Fintype R] :
    Finset (Finset R) :=
  ((univ : Finset R).powersetCard 4).filter (fun s => ∑ x ∈ s, x = 0)

/-- Each ordered triple of distinct labels completes to a weight-four support, and every
such support occurs in exactly 24 ordered triples. -/
theorem weightFourParitySupports_card [DecidableEq R] [Fintype R] :
    24 * (weightFourParitySupports R).card =
      Fintype.card R * (Fintype.card R - 1) * (Fintype.card R - 2) := by
  classical
  let ts := (univ : Finset R).powersetCard 3
  let f := fun (t : Finset R) => insert (∑ x ∈ t, x) t
  have maps (t) (ht : t ∈ ts) : f t ∈ weightFourParitySupports R := by
    have h := (mem_powersetCard.mp ht).2
    simp [weightFourParitySupports, f, sum_notMem_of_card_three t h, h]
  have fiber (s) (hs : s ∈ weightFourParitySupports R) :
      ts.filter (fun t => f t = s) = s.powersetCard 3 := by
    obtain ⟨hs4, hz⟩ := mem_filter.mp hs
    have h4 := (mem_powersetCard.mp hs4).2
    ext t
    constructor
    · intro ht
      obtain ⟨hts, eq⟩ := mem_filter.mp ht
      subst s
      exact mem_powersetCard.mpr ⟨subset_insert _ _, (mem_powersetCard.mp hts).2⟩
    · intro ht
      obtain ⟨hsub, h3⟩ := mem_powersetCard.mp ht
      obtain ⟨a, ha, rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub, by omega⟩
      rw [sum_insert ha] at hz
      have e : a = ∑ x ∈ t, x := by simpa using eq_neg_of_add_eq_zero_left hz
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h3⟩, by rw [e]⟩
  have H := card_eq_sum_card_fiberwise maps
  have H' : (Fintype.card R).choose 3 = (weightFourParitySupports R).card * 4 := by
    change ((univ : Finset R).powersetCard 3).card = _ at H
    rw [card_powersetCard, card_univ] at H
    rw [H]
    calc
      _ = ∑ _s ∈ weightFourParitySupports R, 4 := by
        apply sum_congr rfl
        intro s hs
        rw [fiber s hs, card_powersetCard, (mem_powersetCard.mp (mem_filter.mp hs).1).2]
        decide
      _ = _ := by simp
  have h := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card R) 3
  rw [H'] at h
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  nlinarith only [h]

/-- The binary cube of positive dimension has `2^r * (2^r - 1) * (2^r - 2) / 24`
extended Hamming supports of weight four. -/
theorem hypercube_weight_four_count (r : ℕ) [NeZero r] :
    24 * (weightFourParitySupports (Fin r → ZMod 2)).card =
      2 ^ r * (2 ^ r - 1) * (2 ^ r - 2) := by
  let _ : CharP (Fin r → ZMod 2) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero
    one_ne_zero (by funext i; change (2 : ZMod 2) = 0; decide)
  simpa [Fintype.card_fun, ZMod.card] using (weightFourParitySupports_card (R := Fin r → ZMod 2))

/-- On a square of side `L = 2^a` with `3 ≤ a`, the hyperplane yoke has higher payload
and fewer independent checks than the row–column yoke. With one workspace row and column
it also uses strictly fewer patch sites per encoded qubit. -/
theorem hyperplane_yoke_footprint_advantage (a : ℕ) (ha : 3 ≤ a) :
    let L := 2 ^ a
    L ^ 2 - 4 * L + 2 < L ^ 2 - 2 * (2 * a + 1) ∧
      2 * (2 * a + 1) < 4 * L - 2 ∧
      ((L + 1 : ℕ) : ℚ) ^ 2 / (L ^ 2 - 4 * a - 2 : ℚ) <
        ((L + 1 : ℕ) : ℚ) ^ 2 / (L ^ 2 - 4 * L + 2 : ℚ) := by
  dsimp
  have hl : 8 ≤ 2 ^ a := (Nat.pow_le_pow_right (by decide : 0 < 2) ha : 2 ^ 3 ≤ 2 ^ a)
  have ht : a + 1 < 2 ^ a := by
    cases a with
    | zero => omega
    | succ b =>
      rw [pow_succ]
      have : b < 2 ^ b := Nat.lt_two_pow_self
      have : 4 ≤ 2 ^ b :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ b) : 2 ^ 2 ≤ 2 ^ b)
      omega
  have h4 : 4 * 2 ^ a ≤ (2 ^ a) ^ 2 := by nlinarith
  refine ⟨by omega, by omega, ?_⟩
  push_cast
  have hq : (8 : ℚ) ≤ 2 ^ a := by exact_mod_cast hl
  have hq' : (a : ℚ) + 1 < 2 ^ a := by exact_mod_cast ht
  apply div_lt_div_of_pos_left (by positivity) (by nlinarith) (by linarith)

-- The 16-by-16 layout has 289 patch sites and payloads 238 and 194.
example : (289 / 238 : ℚ) < 289 / 194 := by norm_num

end Hamming

section BCH

variable {K : Type*} [Field K] [CharP K 2]

/-- The linear and cubic checks exclude weight four, so a nonempty even BCH support
has at least six sites. -/
private theorem six_le_bch_support_card (s : Finset K) (hn : s.Nonempty) (he : Even s.card)
    (h : ∑ x ∈ s, x = 0) (q : ∑ x ∈ s, x ^ 3 = 0) : 6 ≤ s.card := by
  classical
  have h4 := ext_hamming_dist_ge_four s hn he h
  by_contra! h6
  obtain ⟨j, hj⟩ := he
  obtain ⟨a, b, c, e, ab, ac, ae, bc, be, ce, rfl⟩ :=
    card_eq_four.mp (show s.card = 4 by omega)
  simp [ab, ac, ae, bc, be, ce] at h q
  have e' : e = a + b + c := by grind [CharTwo.add_self_eq_zero]
  subst e
  have p : (a + b) * (a + c) * (b + c) = 0 := by
    linear_combination q -
      (a ^ 3 + b ^ 3 + c ^ 3 + a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c +
        c ^ 2 * a + c ^ 2 * b + 2 * a * b * c) * (CharTwo.two_eq_zero (R := K))
  rcases mul_eq_zero.mp p with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ab (by simpa using eq_neg_of_add_eq_zero_left h)
    · exact ac (by simpa using eq_neg_of_add_eq_zero_left h)
  · exact bc (by simpa using eq_neg_of_add_eq_zero_left h)

/-- If there are more triples than pairs of field elements, the least nonzero extended BCH
weight is six. Two triples with the same linear and cubic sums yield a minimum word. -/
theorem extended_bch_distance [Fintype K]
    (size : (Fintype.card K) ^ 2 < (Fintype.card K).choose 3) :
    IsLeast {n | ∃ s : Finset K, s.Nonempty ∧ Even s.card ∧
      (∑ x ∈ s, x) = 0 ∧ (∑ x ∈ s, x ^ 3) = 0 ∧ s.card = n} 6 := by
  classical
  refine ⟨?_, ?_⟩
  · let f := fun (s : Finset K) => ((∑ x ∈ s, x), (∑ x ∈ s, x ^ 3))
    have less : (univ : Finset (K × K)).card <
        ((univ : Finset K).powersetCard 3).card := by
      simpa [card_powersetCard, pow_two] using size
    obtain ⟨a, ha, b, hb, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (f := f) less (fun _ _ => mem_univ _)
    let u := (a \ b) ∪ (b \ a)
    have hp : u.Nonempty := by
      by_contra! H
      apply ne
      ext x
      have hx : x ∉ u := by rw [H]; simp
      simp only [u, mem_union, mem_sdiff] at hx
      tauto
    have cancel (g : K → K) (h : ∑ x ∈ a, g x = ∑ x ∈ b, g x) :
        ∑ x ∈ u, g x = 0 := by
      rw [sum_union disjoint_sdiff_sdiff]
      have A := sum_sdiff_eq_sub (f := g) (inter_subset_left : a ∩ b ⊆ a)
      have B := sum_sdiff_eq_sub (f := g) (inter_subset_right : a ∩ b ⊆ b)
      have i : a \ (a ∩ b) = a \ b := by ext; simp
      have j : b \ (a ∩ b) = b \ a := by ext; simp
      rw [i] at A
      rw [j] at B
      rw [A, B, h, CharTwo.add_self_eq_zero]
    have e1 := cancel id (congrArg Prod.fst eq)
    have e3 := cancel (· ^ 3) (congrArg Prod.snd eq)
    have A := card_sdiff_add_card_inter a b
    have B := card_sdiff_add_card_inter b a
    rw [inter_comm b a] at B
    rw [(mem_powersetCard.mp ha).2] at A
    rw [(mem_powersetCard.mp hb).2] at B
    have U : u.card = (a \ b).card + (b \ a).card :=
      card_union_of_disjoint disjoint_sdiff_sdiff
    have even : Even u.card := ⟨(a \ b).card, by omega⟩
    exact ⟨u, hp, even, e1, e3, le_antisymm (by omega) (six_le_bch_support_card u hp even e1 e3)⟩
  · rintro n ⟨s, hn, he, h, q, rfl⟩
    exact six_le_bch_support_card s hn he h q

/-- A support passes the extended BCH checks if it has even cardinality and its labels
have vanishing sum and vanishing sum of cubes. -/
def IsExtendedBchSupport (s : Finset K) : Prop :=
  Even s.card ∧ (∑ x ∈ s, x) = 0 ∧ (∑ x ∈ s, x ^ 3) = 0

/-- An invertible affine change of site labels preserves all three extended BCH checks. -/
private theorem isExtendedBchSupport_affine_image [DecidableEq K] {s : Finset K}
    (h : IsExtendedBchSupport s) (a b : K) (ha : a ≠ 0) :
    IsExtendedBchSupport (s.image (fun x => a * x + b)) := by
  obtain ⟨he, h1, h3⟩ := h
  have inj : Function.Injective (fun x : K => a * x + b) := by
    intro x y e
    exact mul_left_cancel₀ ha (add_right_cancel e)
  have hc : (s.card : K) = 0 := by simp [CharTwo.natCast_eq_ite, he]
  have h2 : (∑ x ∈ s, x ^ 2) = 0 := by
    rw [← sum_pow_char]; simp [h1]
  have exp (x : K) : (a * x + b) ^ 3 =
      a ^ 3 * x ^ 3 + (3 * a ^ 2 * b) * x ^ 2 + (3 * a * b ^ 2) * x + b ^ 3 := by ring
  simp [IsExtendedBchSupport, card_image_of_injective _ inj, sum_image inj.injOn, he,
    exp, sum_add_distrib, ← mul_sum, h2, h3, nsmul_eq_mul, hc]
  constructor <;> rw [← mul_sum, h1, mul_zero]

variable [Fintype K]

/-- Under the triple-count bound and with more than 26 sites, six is the least weight of a
BCH support with an anticommuting partner. A suitable affine image meets it in one site. -/
theorem bch_quantum_distance [DecidableEq K] (hc : 26 < Fintype.card K)
    (hs : (Fintype.card K) ^ 2 < (Fintype.card K).choose 3) :
    IsLeast {n | ∃ s t : Finset K, IsExtendedBchSupport s ∧ IsExtendedBchSupport t ∧
      Odd (s ∩ t).card ∧ s.card = n} 6 := by
  classical
  obtain ⟨s, hn, he, h1, h3, h6⟩ := (extended_bch_distance hs).1
  obtain ⟨a, ha⟩ := hn
  let z := s.erase a
  let bad := (z ×ˢ z).image (fun p : K × K => (p.1 - a) / (p.2 - a))
  have cz : z.card = 5 := by simp [z, card_erase_of_mem ha, h6]
  have small : (insert 0 bad).card < Fintype.card K := by
    have h := card_image_le (f := fun p : K × K => (p.1 - a) / (p.2 - a)) (s := z ×ˢ z)
    rw [card_product, cz] at h
    have j := card_insert_le 0 bad
    change bad.card ≤ 5 * 5 at h
    omega
  obtain ⟨c, hc'⟩ : ∃ c, c ∉ insert 0 bad := by
    by_contra! h
    rw [eq_univ_of_forall h, card_univ] at small
    omega
  have c0 : c ≠ 0 := by intro q; apply hc'; simp [q]
  let f := fun x : K => c * x + (a - c * a)
  have fa : f a = a := by dsimp [f]; ring
  have E : s ∩ s.image f = {a} := by
    ext x
    simp only [mem_inter, mem_image, mem_singleton]
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      by_contra hy'
      have ya : y ≠ a := by rintro rfl; exact hy' fa
      apply hc'
      apply mem_insert_of_mem
      apply mem_image.mpr
      refine ⟨(f y, y), mem_product.mpr ⟨mem_erase.mpr ⟨hy', hx⟩,
        mem_erase.mpr ⟨ya, hy⟩⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr ya)).2
      dsimp [f]
      ring
    · intro eq
      subst x
      exact ⟨ha, a, ha, fa⟩
  have hsValid : IsExtendedBchSupport s := ⟨he, h1, h3⟩
  refine ⟨⟨s, s.image f, hsValid, isExtendedBchSupport_affine_image hsValid _ _ c0,
    by simp [E], h6⟩, ?_⟩
  rintro _ ⟨s, t, h, _, ho, rfl⟩
  apply six_le_bch_support_card s _ h.1 h.2.1 h.2.2
  by_contra! e
  simp [e] at ho

/-- The additive subgroup generated by the parity, linear and cubic syndrome columns. -/
def extendedBchSyndromes (K : Type*) [Field K] : AddSubgroup (ZMod 2 × K × K) :=
  AddSubgroup.closure (Set.range (fun x : K => ((1 : ZMod 2), x, x ^ 3)))

/-- At length 128 the syndrome columns span all parity, linear and cubic syndromes.
The syndrome group has `2^15` elements, giving 15 checks per sector and payload 98. -/
theorem bch128_syndrome_rank (hK : Fintype.card K = 128) :
    extendedBchSyndromes K = ⊤ ∧ Fintype.card (ZMod 2 × K × K) = 2 ^ 15 ∧
      128 - 2 * 15 = (98 : ℕ) := by
  classical
  refine ⟨?_, by simp [hK, ZMod.card], rfl⟩
  let S := extendedBchSyndromes K
  have col (x : K) : ((1 : ZMod 2), x, x ^ 3) ∈ S :=
    AddSubgroup.subset_closure ⟨x, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : K, t ∉ ({0, 1} : Finset K) := by
    by_contra! h
    have H := card_insert_le (0 : K) ({1} : Finset K)
    rw [eq_univ_of_forall h, card_univ, hK] at H
    simp at H
  have ht' : t * (1 + t) ≠ 0 := by
    simp only [mem_insert, mem_singleton, not_or] at ht
    apply mul_ne_zero ht.1
    intro h
    exact ht.2 (by grind [CharTwo.add_self_eq_zero])
  have cube (x : K) : (x ^ 85) ^ 3 = x := by
    by_cases h : x = 0
    · simp [h]
    have e := FiniteField.pow_card_sub_one_eq_one x h
    rw [hK] at e
    change x ^ 127 = 1 at e
    rw [← pow_mul, show 85 * 3 = 127 * 2 + 1 by decide, pow_succ, pow_mul, e]
    simp
  have last (v : K) : ((0 : ZMod 2), (0 : K), v) ∈ S := by
    let a := (v / (t * (1 + t))) ^ 85
    let b := a * t
    have h := S.add_mem (S.add_mem (col 0) (col a)) (S.add_mem (col b) (col (a + b)))
    have E : a ^ 3 + b ^ 3 + (a + b) ^ 3 = a ^ 3 * (t * (1 + t)) := by
      dsimp [b]
      linear_combination
        (a ^ 3 + a ^ 3 * t ^ 3 + a ^ 3 * t + a ^ 3 * t ^ 2) * (CharTwo.two_eq_zero (R := K))
    have V : a ^ 3 * (t * (1 + t)) = v :=
      (congrArg (· * (t * (1 + t))) (cube _)).trans (div_mul_cancel₀ _ ht')
    convert h using 1
    ext <;> simp <;> grind [CharTwo.add_self_eq_zero]
  apply top_unique
  rintro ⟨p, x, y⟩ _
  have h := S.add_mem (col x) (last (y - x ^ 3))
  have H : ((1 : ZMod 2), x, y) ∈ S := by simpa [add_left_comm] using h
  change (p, x, y) ∈ S
  have P : p = 0 ∨ p = 1 := by fin_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases P with rfl | rfl
  · simpa using S.add_mem (col 0) H
  · exact H

/-- The constant exponent and the two Frobenius orbits of 1 and 3 modulo 127. -/
def bch128CheckExponents : Finset ℕ := {0, 1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 65}

omit [CharP K 2] in
/-- Over a field of order 128 the inner product of any two Frobenius check rows vanishes. -/
theorem bch128_frobenius_gram_zero (hk : Fintype.card K = 128) {i j : ℕ}
    (hi : i ∈ bch128CheckExponents) (hj : j ∈ bch128CheckExponents) :
    ∑ x : K, x ^ i * x ^ j = 0 := by
  have good : ∀ i ∈ bch128CheckExponents, ∀ j ∈ bch128CheckExponents,
      i + j < 127 ∨ (127 < i + j ∧ i + j < 254) := by decide
  simp_rw [← pow_add]
  rcases good i hi j hj with h | ⟨h, H⟩
  · apply FiniteField.sum_pow_lt_card_sub_one; omega
  · let e := i + j - 127
    have he : 0 < e := by dsimp [e]; omega
    have changePow (x : K) : x ^ (i + j) = x ^ e := by
      by_cases hx : x = 0
      · simp [hx, zero_pow (by omega : i + j ≠ 0), zero_pow he.ne']
      have q := FiniteField.pow_card_sub_one_eq_one x hx
      rw [hk] at q
      rw [show i + j = 127 + e by dsimp [e]; omega, pow_add, show x ^ 127 = 1 from q, one_mul]
    simp_rw [changePow]
    apply FiniteField.sum_pow_lt_card_sub_one
    dsimp [e]; omega

end BCH

/-- For the `[[128, 98, 6]]` CSS code the minimum weight of a valid support with an
odd-overlap valid partner is exactly six. -/
theorem bch128_quantum_distance_six {K : Type*} [Field K] [CharP K 2] [DecidableEq K]
    [Fintype K] (h : Fintype.card K = 128) :
    IsLeast {n | ∃ s t : Finset K, IsExtendedBchSupport s ∧ IsExtendedBchSupport t ∧
      Odd (s ∩ t).card ∧ s.card = n} 6 := by
  apply bch_quantum_distance <;> rw [h] <;>
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]

end ShorResearch.PlanarYokedHammingAndBchCodes
