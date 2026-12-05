import ShorResearch.StabilizerExtentAndRegevRankBarriers
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Arbitrary cuts, binary separators, and Gaussian character atoms

Residue fibers determine the rank and purity of a coset across a bit cut.
Binary tree separators and the Plotkin bound control cut sizes and code sizes.
A Pfaffian expansion splits each modular character into its two parity sectors.
-/

namespace ShorResearch

open Finset
noncomputable section

section Cuts

variable {m r : ℕ}

/-- An assignment to the coordinates on one side of a cut. -/
abbrev CutWord (A : Finset (Fin m)) := A → Bool

/-- The residue contributed by the selected set bits in their original positions. -/
def cutResidue (A : Finset (Fin m)) (x : CutWord A) : ZMod r :=
  ∑ i : A, if x i then 2 ^ i.val.val else 0

/-- The residue in the group notation of the coset kernel. -/
def cutLabel (A : Finset (Fin m)) (x : CutWord A) : Multiplicative (ZMod r) :=
  Multiplicative.ofAdd (cutResidue A x)

/-- The coefficient matrix of the unnormalized residue indicator across a cut. -/
def cutKernel (A : Finset (Fin m)) (h : ZMod r) : Matrix (CutWord A) (CutWord Aᶜ) ℂ :=
  Matrix.of fun x y => if cutLabel A x * cutLabel Aᶜ y = Multiplicative.ofAdd h then 1 else 0

/-- The number of words on a side of the cut with the given residue. -/
def cutFiberCount (A : Finset (Fin m)) (s : ZMod r) : ℕ :=
  (univ.filter fun x => cutResidue A x = s).card

/-- The number of compatible pairs whose first word has residue `s`. -/
def cutWeight (A : Finset (Fin m)) (h s : ZMod r) : ℕ :=
  cutFiberCount A s * cutFiberCount Aᶜ (h - s)

/-- Each pair of compatible, nonempty residue fibers contributes one to the rank. -/
theorem arbitrary_cut_schmidt_rank (A : Finset (Fin m)) (h : ZMod r) :
    (cutKernel A h).rank = (univ.image (cutLabel A) ∩ univ.image
      (fun y => Multiplicative.ofAdd h * (cutLabel Aᶜ y)⁻¹)).card := by
  simpa only [cutKernel, one_mul] using
    regev_coset_kernel_schmidt_rank (cutLabel A) (cutLabel Aᶜ)
      (Multiplicative.ofAdd h) (fun _ => 1) (fun _ => 1)
      (fun _ => one_ne_zero) (fun _ => one_ne_zero)

private theorem sum_cut_fibers [NeZero r] (A : Finset (Fin m)) (f : ZMod r → ℂ) :
    ∑ x : CutWord A, f (cutResidue A x) = ∑ s, (cutFiberCount A s : ℂ) * f s := by
  rw [← sum_fiberwise univ (cutResidue (r := r) A) (fun x => f (cutResidue A x))]
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ _x ∈ univ.filter (fun x => cutResidue A x = s), f s :=
      sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
    _ = _ := by simp [cutFiberCount]

private theorem cutKernel_entry (A : Finset (Fin m)) (h : ZMod r)
    (x : CutWord A) (y : CutWord Aᶜ) :
    cutKernel A h x y = if cutResidue Aᶜ y = h - cutResidue A x then 1 else 0 := by
  change (if cutResidue A x + cutResidue Aᶜ y = h then (1 : ℂ) else 0) = _
  simp only [eq_sub_iff_add_eq']

private theorem cutGram_entry [NeZero r] (A : Finset (Fin m)) (h : ZMod r)
    (x y : CutWord A) :
    (cutKernel A h * (cutKernel A h).conjTranspose) x y =
      if (cutResidue A x : ZMod r) = cutResidue A y then
        (cutFiberCount Aᶜ (h - cutResidue A x) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, cutKernel_entry, apply_ite (star : ℂ → ℂ),
    star_one, star_zero]
  rw [sum_cut_fibers Aᶜ (fun s =>
    (if s = h - cutResidue A x then 1 else 0) * (if s = h - cutResidue A y then 1 else 0))]
  by_cases he : (cutResidue A x : ZMod r) = cutResidue A y
  · simp [mul_ite, he]
  · simp [mul_ite, he, Ne.symm he]

/-- The trace of the squared reduced matrix is the sum of squared normalized fiber weights. -/
theorem arbitrary_cut_renyi2_purity [NeZero r] (A : Finset (Fin m)) (h : ZMod r) :
    let N : ℂ := ∑ s : ZMod r, (cutWeight A h s : ℂ)
    let ρ := N⁻¹ • (cutKernel A h * (cutKernel A h).conjTranspose)
    (ρ * ρ).trace = (∑ s : ZMod r, (cutWeight A h s : ℂ) ^ 2) / N ^ 2 := by
  let G := cutKernel A h * (cutKernel A h).conjTranspose
  have diag (x : CutWord A) : (G * G) x x =
      (cutFiberCount A (cutResidue A x : ZMod r) : ℂ) *
        (cutFiberCount Aᶜ (h - cutResidue A x) : ℂ) ^ 2 := by
    rw [Matrix.mul_apply]
    simp only [G, cutGram_entry]
    rw [sum_cut_fibers A (fun s =>
      (if cutResidue A x = s then (cutFiberCount Aᶜ (h - cutResidue A x) : ℂ) else 0) *
      (if s = cutResidue A x then (cutFiberCount Aᶜ (h - s) : ℂ) else 0))]
    simp [ite_mul, mul_ite, sq]
  have tr : (G * G).trace = ∑ s : ZMod r, (cutWeight A h s : ℂ) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, diag]
    rw [sum_cut_fibers A (fun s => (cutFiberCount A s : ℂ) * (cutFiberCount Aᶜ (h - s) : ℂ) ^ 2)]
    apply sum_congr rfl
    intro s _
    simp only [cutWeight, Nat.cast_mul]
    ring
  dsimp only
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, tr]
  rw [div_eq_mul_inv, ← inv_pow]
  simp only [smul_eq_mul]
  ring

end Cuts

/-- A rooted binary tree with a leaf at each terminal vertex. -/
inductive BinaryTree where
  | leaf
  | fork (left right : BinaryTree)

/-- The number of leaves below the root. -/
def BinaryTree.leafCount : BinaryTree → ℕ
  | .leaf => 1
  | .fork l r => l.leafCount + r.leafCount

/-- A strict subtree lies at or below one of the root's two children. -/
def BinaryTree.StrictSubtree (u : BinaryTree) : BinaryTree → Prop
  | .leaf => False
  | .fork l r => u = l ∨ u = r ∨ u.StrictSubtree l ∨ u.StrictSubtree r

private theorem subtree_separator {n : ℕ} (hn : 2 ≤ n) (t : BinaryTree)
    (ht : 2 * n < 3 * t.leafCount) :
    ∃ u : BinaryTree, u.StrictSubtree t ∧ n ≤ 3 * u.leafCount ∧ 3 * u.leafCount ≤ 2 * n := by
  induction t with
  | leaf =>
    simp [BinaryTree.leafCount] at ht
    omega
  | fork l r ihl ihr =>
    change 2 * n < 3 * (l.leafCount + r.leafCount) at ht
    by_cases hl : 2 * n < 3 * l.leafCount
    · obtain ⟨u, hu, bounds⟩ := ihl hl
      exact ⟨u, Or.inr (Or.inr (Or.inl hu)), bounds⟩
    by_cases hr : 2 * n < 3 * r.leafCount
    · obtain ⟨u, hu, bounds⟩ := ihr hr
      exact ⟨u, Or.inr (Or.inr (Or.inr hu)), bounds⟩
    by_cases h : n ≤ 3 * l.leafCount
    · exact ⟨l, Or.inl rfl, h, by omega⟩
    · exact ⟨r, Or.inr (Or.inl rfl), by omega, by omega⟩

/-- An edge of a binary tree separates between one third and two thirds of its leaves. -/
theorem binary_tree_balanced_separator (t : BinaryTree) (ht : 2 ≤ t.leafCount) :
    ∃ u : BinaryTree, u.StrictSubtree t ∧ t.leafCount ≤ 3 * u.leafCount ∧
      3 * u.leafCount ≤ 2 * t.leafCount :=
  subtree_separator ht t (by omega)

/-- The number of coordinates on which two binary words differ. -/
def binHamming {q : ℕ} (x y : Fin q → Bool) : ℕ :=
  ∑ i, if x i = y i then 0 else 1

/-- A common reordering of coordinates preserves Hamming distance. -/
theorem hamming_dist_perm_invariant {q : ℕ} (p : Equiv.Perm (Fin q)) (x y : Fin q → Bool) :
    binHamming (x ∘ p) (y ∘ p) = binHamming x y :=
  Equiv.sum_comp p (fun i => if x i = y i then 0 else 1)

/-- All distinct codewords are at distance strictly greater than `k`. -/
def CodeSeparated {q : ℕ} (C : Set (Fin q → Bool)) (k : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → k < binHamming x y

/-- Permuting the coordinates preserves code separation in both directions. -/
theorem code_separation_perm_invariant {q : ℕ} (p : Equiv.Perm (Fin q))
    (C : Set (Fin q → Bool)) (k : ℕ) :
    CodeSeparated ((fun x => x ∘ p) '' C) k ↔ CodeSeparated C k := by
  constructor
  · intro h x hx y hy hne
    simpa only [hamming_dist_perm_invariant] using
      h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ (fun e => hne (p.surjective.injective_comp_right e))
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [hamming_dist_perm_invariant]
    exact h x hx y hy (fun e => hne (congrArg (· ∘ p) e))

/-- Expansion of the Pfaffian along the first index, with recursion bounded by `fuel`. -/
def listPfaffian (K : ℕ → ℕ → ℂ) : (fuel : ℕ) → List ℕ → ℂ
  | 0, xs => if xs.isEmpty then 1 else 0
  | _ + 1, [] => 1
  | k + 1, i :: xs => ∑ j : Fin xs.length, (-1 : ℂ) ^ j.val *
      K i xs[j] * listPfaffian K k (xs.eraseIdx j.val)

/-- The skew kernel with entries `z i * z j` above the diagonal. -/
def pairK (z : ℕ → ℂ) (i j : ℕ) : ℂ :=
  if i < j then z i * z j else if j < i then -(z i * z j) else 0

/-- The even-parity Pfaffian amplitude on the occupied positions. -/
def pfaffianAtom (z : ℕ → ℂ) (xs : List ℕ) : ℂ :=
  listPfaffian (pairK z) xs.length xs

private theorem listPfaffian_product (z : ℕ → ℂ) (k : ℕ) (xs : List ℕ)
    (hk : xs.length ≤ k) (hs : xs.Pairwise (· < ·)) :
    listPfaffian (pairK z) k xs = if Even xs.length then (xs.map z).prod else 0 := by
  induction k generalizing xs with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hx, listPfaffian]
  | succ k ih =>
    cases xs with
    | nil => simp [listPfaffian]
    | cons i xs =>
      obtain ⟨hlt, htail⟩ := List.pairwise_cons.mp hs
      simp only [List.length_cons] at hk ⊢
      have term (j : Fin xs.length) :
          (-1 : ℂ) ^ j.val * pairK z i xs[j] * listPfaffian (pairK z) k (xs.eraseIdx j.val) =
          (-1 : ℂ) ^ j.val * (if Even (xs.length + 1) then z i * (xs.map z).prod else 0) := by
        have hj := j.isLt
        have hlen := List.length_eraseIdx_of_lt hj
        have he : Even (xs.eraseIdx j.val).length ↔ Even (xs.length + 1) := by
          simp only [Nat.even_iff, hlen]
          omega
        have hij : i < xs[j] := hlt _ (List.getElem_mem ..)
        rw [ih _ (by omega) (htail.sublist (xs.eraseIdx_sublist _))]
        simp only [pairK, hij, ite_true, he]
        split_ifs
        · have hp := List.CommMonoid.mul_prod_eraseIdx (l := xs.map z) (i := j.val) (by simp)
          simp only [List.getElem_map, List.eraseIdx_map] at hp
          simp only [Fin.getElem_fin, ← hp, mul_assoc]
        · simp
      simp only [listPfaffian, term, ← sum_mul, Fin.sum_neg_one_pow, List.map_cons, List.prod_cons,
        Nat.even_add_one]
      by_cases he : Even xs.length <;> simp [he]

/-- On increasing indices the Pfaffian equals the coordinate product in even degree. -/
theorem pfaffian_upper_product_identity (z : ℕ → ℂ) (xs : List ℕ) (hs : xs.Pairwise (· < ·)) :
    pfaffianAtom z xs = if Even xs.length then (xs.map z).prod else 0 :=
  listPfaffian_product z xs.length xs le_rfl hs

/-- The character phase of a bit, with unit phase on the extra parity coordinate. -/
def gaussianPhase (m : ℕ) (ζ : ℂ) (t i : ℕ) : ℂ :=
  if i = m then 1 else ζ ^ (t * 2 ^ i)

private theorem phase_product (m : ℕ) (ζ : ℂ) (t : ℕ) (xs : List ℕ) (hm : ∀ i ∈ xs, i < m) :
    (xs.map (gaussianPhase m ζ t)).prod = ζ ^ (t * (xs.map (fun i => 2 ^ i)).sum) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi := hm i (.head ..)
    simp [gaussianPhase, hi.ne, ih (fun j hj => hm j (.tail _ hj)), Nat.mul_add, pow_add]

/-- Each of the `r` Fourier characters is the sum of two Pfaffian atoms, one per parity. -/
theorem fixed_period_gaussian_character_atoms (m r h : ℕ) (hr : 0 < r) (hh : h < r)
    (ζ : ℂ) (hz : IsPrimitiveRoot ζ r) (xs : List ℕ)
    (hs : xs.Pairwise (· < ·)) (hm : ∀ i ∈ xs, i < m) :
    (if (xs.map (fun i => 2 ^ i)).sum % r = h then (1 : ℂ) else 0) =
      (r : ℂ)⁻¹ * ∑ t ∈ range r, ζ ^ (t * (r - h)) *
        (pfaffianAtom (gaussianPhase m ζ t) xs +
          pfaffianAtom (gaussianPhase m ζ t) (xs ++ [m])) := by
  let w := (xs.map (fun i => 2 ^ i)).sum
  have hsorted : (xs ++ [m]).Pairwise (· < ·) := by simpa [List.pairwise_append, hs] using hm
  have term (t : ℕ) : ζ ^ (t * (r - h)) *
      (pfaffianAtom (gaussianPhase m ζ t) xs + pfaffianAtom (gaussianPhase m ζ t) (xs ++ [m])) =
      (ζ ^ (w + (r - h))) ^ t := by
    rw [pfaffian_upper_product_identity _ _ hs, pfaffian_upper_product_identity _ _ hsorted]
    simp only [List.length_append, List.length_singleton, Nat.even_add_one, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, phase_product _ _ _ xs hm]
    rw [show gaussianPhase m ζ t m = 1 by simp [gaussianPhase], mul_one]
    by_cases he : Even xs.length <;> simp [he, ← pow_add, ← pow_mul, w] <;> congr 1 <;> ring
  have hd : r ∣ w + (r - h) ↔ w % r = h := by
    have e := Nat.ModEq.add_iff_right (Nat.ModEq.refl (r - h) : r - h ≡ r - h [MOD r])
      (a := w) (b := h)
    simpa [Nat.ModEq, Nat.add_sub_of_le hh.le, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hh] using e
  simp only [term]
  change (if w % r = h then _ else _) = _
  by_cases hw : w % r = h
  · have hone := (hz.pow_eq_one_iff_dvd _).mpr (hd.mpr hw)
    simp [hw, hone, Nat.ne_of_gt hr]
  · have hne := mt (hz.pow_eq_one_iff_dvd _).mp (mt hd.mp hw)
    have hpow : (ζ ^ (w + (r - h))) ^ r = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    simp [hw, geom_sum_eq hne, hpow]

private theorem plotkin_coordinate_bound {q : ℕ} (C : Finset (Fin q → Bool)) (i : Fin q) :
    2 * (∑ x ∈ C, ∑ y ∈ C, if x i = y i then 0 else 1) ≤ C.card ^ 2 := by
  let a := (C.filter fun x => x i = true).card
  let b := (C.filter fun x => ¬ x i = true).card
  have hab : a + b = C.card := card_filter_add_card_filter_not _
  have splitSum (f : Bool → ℕ) : ∑ x ∈ C, f (x i) = a * f true + b * f false := by
    calc
      _ = ∑ x ∈ C, if x i = true then f true else f false := by
        refine sum_congr rfl fun x _ => ?_
        cases x i <;> rfl
      _ = _ := by simp [sum_ite, a, b]
  have row (x : Fin q → Bool) :
      (∑ y ∈ C, if x i = y i then 0 else 1) =
        a * (if x i = true then 0 else 1) + b * (if x i = false then 0 else 1) :=
    splitSum (fun v => if x i = v then 0 else 1)
  simp_rw [row]
  rw [splitSum (fun v => a * (if v = true then 0 else 1) + b * (if v = false then 0 else 1))]
  rw [← hab]
  simp
  nlinarith only [four_mul_le_sq_add a b]

/-- Counting ordered pairs at each coordinate gives the binary Plotkin inequality. -/
theorem plotkin_binary_code_sum_bound {q : ℕ} (C : Finset (Fin q → Bool)) (d : ℕ)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ binHamming x y) :
    2 * C.card * (C.card - 1) * d ≤ q * C.card ^ 2 := by
  classical
  have row (x) (hx : x ∈ C) : (C.card - 1) * d ≤ ∑ y ∈ C, binHamming x y := calc
    _ = ∑ _y ∈ C.erase x, d := by simp [card_erase_of_mem hx]
    _ ≤ ∑ y ∈ C.erase x, binHamming x y := sum_le_sum fun y hy =>
      hd x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
    _ ≤ _ := sum_le_sum_of_subset (erase_subset ..)
  calc
    _ = 2 * ∑ _x ∈ C, (C.card - 1) * d := by simp [mul_assoc]
    _ ≤ 2 * ∑ x ∈ C, ∑ y ∈ C, binHamming x y := Nat.mul_le_mul_left _ (sum_le_sum row)
    _ = ∑ i : Fin q, 2 * (∑ x ∈ C, ∑ y ∈ C, if x i = y i then 0 else 1) := by
      simp only [binHamming, ← mul_sum]
      congr 1
      simp_rw [sum_comm (s := C) (t := univ)]
    _ ≤ ∑ _i : Fin q, C.card ^ 2 := sum_le_sum fun i _ => plotkin_coordinate_bound C i
    _ = _ := by simp

/-- Above relative distance one half, Plotkin's inequality caps the code cardinality. -/
theorem plotkin_binary_code_card_cap {q : ℕ} (C : Finset (Fin q → Bool)) (d : ℕ)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ binHamming x y) (hq : q < 2 * d) :
    C.card * (2 * d - q) ≤ 2 * d := by
  rcases Nat.eq_zero_or_pos C.card with he | hpos
  · simp [he]
  have h : C.card * (2 * (C.card - 1) * d) ≤ C.card * (q * C.card) := by
    simpa [sq, mul_comm, mul_left_comm, mul_assoc] using plotkin_binary_code_sum_bound C d hd
  have hcancel := Nat.le_of_mul_le_mul_left h hpos
  have hsize : C.card - 1 + 1 = C.card := by omega
  have hgap : 2 * d - q + q = 2 * d := by omega
  nlinarith only [hcancel, congrArg (· * (2 * d)) hsize, congrArg (C.card * ·) hgap]

/-- Mass retained on a finite set is bounded by its size times the peak weight,
and its square by the size times the retained purity. -/
theorem approx_schmidt_rank_pmax_and_purity {α : Type*} (S : Finset α) (p : α → ℝ)
    (η pmax : ℝ) (hp : ∀ s ∈ S, 0 ≤ p s ∧ p s ≤ pmax) (hη : 0 ≤ η)
    (hmass : η ≤ ∑ s ∈ S, p s) :
    η ≤ (S.card : ℝ) * pmax ∧ η ^ 2 ≤ (S.card : ℝ) * ∑ s ∈ S, p s ^ 2 := by
  constructor
  · exact hmass.trans (by simpa using sum_le_sum (s := S) (fun s hs => (hp s hs).2))
  · apply (pow_le_pow_left₀ hη hmass 2).trans
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) p

end
end ShorResearch
