import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# Universal constant-degree SOS barriers and Wave 13 scattered QFT readout bounds

This module formalizes three self-contained families of results:

1. **H18 universal constant-degree-`2d` SOS correlated-register engine**:
   - Parity-character orthogonality to every proper Boolean monomial on `{0, 1}^m` and
     annihilation of all low-degree localizers and quotient reductions by the single-character
     weight `w(z) = (-1)^H(z) / g(z)`.
   - The exact Golomb correlated-register tail identity, quadratic product expansion with
     nonnegative remainder `1 ≤ R`, real-root gap forcing `2 * √rC < (1 + α) * C` and an
     explicit linear `Ω(C)` semiprime relaxation gap, and kernel verification that all `132`
     ordered differences of H18's explicit 12-variable degree-6 exponent list are pairwise distinct.
2. **H4B / H18 explicit 23-coefficient degree-4 Walsh polynomial**:
   - Definition of `h4bWalshQ : Fin 64 → ℤ` from its 23 register-interchange orbit coefficients
     and kernel verification of its orthogonality to all `22` Boolean monomials of degree `≤ 2`
     together with pole-freeness of `X(u) * Y(u) - 127` on `[8, 15]^2`.
3. **Wave 13 `#3a` scattered QFT readout theorems**:
   - The short-ray Gram diagonal bound `short_ray_gram_le_diag`, its divisor-count degree
     bound `primitive_height_degree_le`, and weak LP duality for joint weights charged via
     axis occupancy (`axis_cover_weighted_am_gm_duality` and `axis_packing_le_cover_capacity`).
-/

namespace ShorResearch.UniversalConstantDegreeSosBarrier

open Finset

/-! ## 1. H18 universal constant-degree-`2d` SOS correlated-register engine -/

/-- The Hamming weight of a Boolean assignment `z : Fin m → Bool`. -/
def hammingWeight {m : ℕ} (z : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i => z i = true)).card

/-- The multilinear Boolean monomial `∏_{i ∈ S} z_i` over `ℚ`. -/
def boolMonomial {m : ℕ} (S : Finset (Fin m)) (z : Fin m → Bool) : ℚ :=
  ∏ i ∈ S, if z i = true then (1 : ℚ) else 0

private theorem neg_one_pow_eq_ite_rat (n : ℕ) :
    (-1 : ℚ) ^ n = if n % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 = 0 := by omega
    rw [ite_eq_left_iff.mpr (fun h => (h hmod).elim), ← two_mul, pow_mul]
    norm_num
  · have hmod : ¬ (2 * k + 1) % 2 = 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h => (hmod h).elim), pow_add, pow_mul]
    norm_num

private theorem boolMonomial_eq_ite {m : ℕ} (S : Finset (Fin m)) (z : Fin m → Bool) :
    boolMonomial S z = if ∀ i ∈ S, z i = true then 1 else 0 := by
  unfold boolMonomial
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by simp [h i hi]
  · push Not at h
    obtain ⟨i, hiS, hzi⟩ := h
    refine Finset.prod_eq_zero hiS ?_
    simp [hzi]

/-- The parity character `(-1)^H(z)` on `{0, 1}^m` is orthogonal to every proper Boolean
monomial indicator `S ≠ Finset.univ`. -/
theorem parity_orthog_proper_subset {m : ℕ} {S : Finset (Fin m)} (hS : S ≠ Finset.univ) :
    ∑ z : Fin m → Bool,
      (if (Finset.univ.filter (fun i => z i = true)).card % 2 = 0 then (1 : ℚ) else -1) *
        (if ∀ i ∈ S, z i = true then 1 else 0) = 0 := by
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, i₀ ∉ S := by
    by_contra h
    exact hS (Finset.eq_univ_iff_forall.mpr fun i => by
      by_contra hi
      exact h ⟨i, hi⟩)
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun z => Function.update z i₀ (!z i₀)
  have hflipInvol : Function.Involutive flip := by
    intro z
    funext j
    by_cases hj : j = i₀
    · subst hj
      simp [flip]
    · simp [flip, hj]
  let e : Equiv.Perm (Fin m → Bool) := hflipInvol.toPerm
  let f : (Fin m → Bool) → ℚ := fun z =>
    (if (Finset.univ.filter (fun i => z i = true)).card % 2 = 0 then (1 : ℚ) else -1) *
      (if ∀ i ∈ S, z i = true then 1 else 0)
  have hterm : ∀ z : Fin m → Bool, f (e z) = -f z := by
    intro z
    have hmon : (∀ i ∈ S, flip z i = true) ↔ (∀ i ∈ S, z i = true) := by
      refine forall₂_congr fun i hi => ?_
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      simp [flip, hne]
    have hcard :
        (Finset.univ.filter (fun i => flip z i = true)).card % 2 = 0 ↔
          ¬ ((Finset.univ.filter (fun i => z i = true)).card % 2 = 0) := by
      cases hz : z i₀
      · have hnot : i₀ ∉ Finset.univ.filter (fun i => z i = true) := by
          simp [hz]
        have hins :
            Finset.univ.filter (fun i => flip z i = true) =
              insert i₀ (Finset.univ.filter (fun i => z i = true)) := by
          ext j
          by_cases hj : j = i₀
          · subst hj
            simp [flip, hz]
          · simp [flip, hj]
        rw [hins, Finset.card_insert_of_notMem hnot]
        omega
      · have hnot : i₀ ∉ Finset.univ.filter (fun i => flip z i = true) := by
          simp [flip, hz]
        have hins :
            Finset.univ.filter (fun i => z i = true) =
              insert i₀ (Finset.univ.filter (fun i => flip z i = true)) := by
          ext j
          by_cases hj : j = i₀
          · subst hj
            simp [flip, hz]
          · simp [flip, hj]
        rw [hins, Finset.card_insert_of_notMem hnot]
        omega
    change f (flip z) = -f z
    dsimp only [f]
    rw [if_congr hmon rfl rfl, if_congr hcard rfl rfl]
    split_ifs <;> ring
  have hsum : ∑ z : Fin m → Bool, f (e z) = ∑ z : Fin m → Bool, f z :=
    Equiv.sum_comp e f
  have hneg : ∑ z : Fin m → Bool, f (e z) = -(∑ z : Fin m → Bool, f z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun z _ => hterm z
  change ∑ z : Fin m → Bool, f z = 0
  linarith

/-- For any nowhere-vanishing denominator `g : (Fin m → Bool) → ℚ`, the single-character
weight `w(z) = (-1)^H(z) / g(z)` annihilates `g(z) * m(z)` for every multilinear monomial
`m(z) = ∏_{i ∈ S} z_i` of degree `S.card < m` (in particular all localizers and quotient
reductions of degree `≤ 4d - 2` when `m = 4d`). -/
theorem parity_annihilates_low_degree_walsh {m : ℕ}
    (g : (Fin m → Bool) → ℚ) (hg : ∀ z, g z ≠ 0)
    (S : Finset (Fin m)) (hS : S.card < m) :
    ∑ z : Fin m → Bool,
      (((-1 : ℚ) ^ hammingWeight z / g z) * g z) * boolMonomial S z = 0 := by
  have hSne : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hS
    exact lt_irrefl m hS
  have hcongr :
      (∑ z : Fin m → Bool,
          (((-1 : ℚ) ^ hammingWeight z / g z) * g z) * boolMonomial S z) =
        ∑ z : Fin m → Bool,
          (if (Finset.univ.filter (fun i => z i = true)).card % 2 = 0 then (1 : ℚ) else -1) *
            (if ∀ i ∈ S, z i = true then 1 else 0) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [div_mul_cancel₀ _ (hg z), neg_one_pow_eq_ite_rat, boolMonomial_eq_ite]
    rfl
  rw [hcongr]
  exact parity_orthog_proper_subset hSne

/-- Linearity corollary: the single-character weight `w(z) = (-1)^H(z) / g(z)` annihilates
`g(z) * p(z)` for every multilinear polynomial `p` of degree strictly less than `m`. -/
theorem parity_annihilates_low_degree_poly {m : ℕ}
    (g : (Fin m → Bool) → ℚ) (hg : ∀ z, g z ≠ 0)
    (c : Finset (Fin m) → ℚ) (hc : ∀ S, c S ≠ 0 → S.card < m) :
    ∑ z : Fin m → Bool,
      (((-1 : ℚ) ^ hammingWeight z / g z) * g z) *
        (∑ S : Finset (Fin m), c S * boolMonomial S z) = 0 := by
  calc
    (∑ z : Fin m → Bool,
        (((-1 : ℚ) ^ hammingWeight z / g z) * g z) *
          (∑ S : Finset (Fin m), c S * boolMonomial S z))
      = ∑ z : Fin m → Bool, ∑ S : Finset (Fin m),
          c S * ((((-1 : ℚ) ^ hammingWeight z / g z) * g z) * boolMonomial S z) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ S : Finset (Fin m), c S *
          (∑ z : Fin m → Bool,
            (((-1 : ℚ) ^ hammingWeight z / g z) * g z) * boolMonomial S z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := by
          refine Finset.sum_eq_zero fun S _ => ?_
          by_cases hcs : c S = 0
          · simp [hcs]
          · rw [parity_annihilates_low_degree_walsh g hg S (hc S hcs), mul_zero]

/-- Exact rational identity for the Golomb correlated-register tail
`β + H - α * U = ∑_{i ≠ j} (a_i / a_j) * (1 - z_i)`. -/
theorem golomb_register_tail_identity {m : ℕ} (a z : Fin m → ℚ) (ha : ∀ i, a i ≠ 0) :
    let U := ∑ i : Fin m, a i * z i
    let α := ∑ i : Fin m, (a i)⁻¹
    let β := α * (∑ i : Fin m, a i) - (m : ℚ)
    let H := ∑ i : Fin m, z i
    β + H - α * U =
      ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then (a i / a j) * (1 - z i) else 0 := by
  dsimp only
  have hinner : ∀ i : Fin m,
      (∑ j : Fin m, if i ≠ j then (a i / a j) * (1 - z i) else 0) =
        a i * (1 - z i) * (∑ j : Fin m, (a j)⁻¹) - (1 - z i) := by
    intro i
    have hsplit :
        (∑ j : Fin m, (a i / a j) * (1 - z i)) =
          (∑ j : Fin m, if i ≠ j then (a i / a j) * (1 - z i) else 0) +
            (a i / a i) * (1 - z i) := by
      have herase := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin m)))
        (f := fun j => (a i / a j) * (1 - z i)) (a := i) (Finset.mem_univ i)
      rw [← herase, add_comm]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp [ne_comm]
    have hdiag : (a i / a i) * (1 - z i) = 1 - z i := by
      rw [div_self (ha i), one_mul]
    have hfull :
        (∑ j : Fin m, (a i / a j) * (1 - z i)) =
          a i * (1 - z i) * (∑ j : Fin m, (a j)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv]
      ring
    linarith
  have hrhs :
      (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then (a i / a j) * (1 - z i) else 0) =
        (∑ i : Fin m, a i * (1 - z i)) * (∑ j : Fin m, (a j)⁻¹) -
          (∑ i : Fin m, (1 - z i)) := by
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h1 :
      (∑ i : Fin m, a i * (1 - z i)) =
        (∑ i : Fin m, a i) - (∑ i : Fin m, a i * z i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ i : Fin m, (1 - z i)) = (m : ℚ) - (∑ i : Fin m, z i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hrhs, h1, h2]
  ring

/-- Exact product expansion `A * B - rC = C * (H - ℓ) + R` for the Golomb correlated
registers, together with `1 ≤ R` whenever `a i > 0` and `z i ∈ {0, 1}`. -/
theorem golomb_product_expansion {m : ℕ} (a z : Fin m → ℚ) (C ℓ : ℚ) :
    let U := ∑ i : Fin m, a i * z i
    let α := ∑ i : Fin m, (a i)⁻¹
    let β := α * (∑ i : Fin m, a i) - (m : ℚ)
    let H := ∑ i : Fin m, z i
    let A := C + U
    let B := α * C + β + H - α * U
    let rC := C * (α * C + β + ℓ) - 1
    let R := 1 + U * (β + H - α * U)
    (A * B - rC = C * (H - ℓ) + R) ∧
      ((∀ i, 0 < a i) → (∀ i, z i = 0 ∨ z i = 1) → 1 ≤ R) := by
  dsimp only
  refine ⟨by ring, fun ha hz => ?_⟩
  have hU : 0 ≤ ∑ i : Fin m, a i * z i := by
    refine Finset.sum_nonneg fun i _ => ?_
    rcases hz i with h0 | h1
    · simp [h0]
    · rw [h1, mul_one]
      exact le_of_lt (ha i)
  have htail :
      0 ≤ (∑ i : Fin m, (a i)⁻¹) * (∑ i : Fin m, a i) - (m : ℚ) +
        (∑ i : Fin m, z i) - (∑ i : Fin m, (a i)⁻¹) * (∑ i : Fin m, a i * z i) := by
    rw [golomb_register_tail_identity a z (fun i => ne_of_gt (ha i))]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · have h1z : 0 ≤ 1 - z i := by
        rcases hz i with h0 | h1 <;> linarith
      exact mul_nonneg (div_nonneg (le_of_lt (ha i)) (le_of_lt (ha j))) h1z
    · exact le_refl 0
  have hprod :
      0 ≤ (∑ i : Fin m, a i * z i) *
        ((∑ i : Fin m, (a i)⁻¹) * (∑ i : Fin m, a i) - (m : ℚ) +
          (∑ i : Fin m, z i) - (∑ i : Fin m, (a i)⁻¹) * (∑ i : Fin m, a i * z i)) :=
    mul_nonneg hU htail
  linarith

/-- For `α > 1` and sufficiently large `C > 0` (`4 * (β + ℓ) < (α - 1)^2 * C`), the Golomb
target `rC = C * (α * C + β + ℓ) - 1` satisfies the strict real-root gap
`4 * (rC + 1) < ((1 + α) * C)^2` and hence `2 * √rC < (1 + α) * C`. -/
theorem golomb_sum_gap_positive {α β ℓ C : ℝ}
    (hα : 1 < α) (hC : 0 < C) (hlarge : 4 * (β + ℓ) < (α - 1) ^ 2 * C) :
    let rC := C * (α * C + β + ℓ) - 1
    4 * (rC + 1) < ((1 + α) * C) ^ 2 ∧ 2 * Real.sqrt rC < (1 + α) * C := by
  dsimp only
  have hgap : 4 * (C * (α * C + β + ℓ) - 1 + 1) < ((1 + α) * C) ^ 2 := by
    have hdiff :
        ((1 + α) * C) ^ 2 - 4 * (C * (α * C + β + ℓ) - 1 + 1) =
          C * ((α - 1) ^ 2 * C - 4 * (β + ℓ)) := by ring
    have hpos : 0 < C * ((α - 1) ^ 2 * C - 4 * (β + ℓ)) :=
      mul_pos hC (sub_pos.mpr hlarge)
    linarith
  refine ⟨hgap, ?_⟩
  have hsumPos : 0 < (1 + α) * C := mul_pos (by linarith) hC
  by_cases hr : 0 ≤ C * (α * C + β + ℓ) - 1
  · have hsq : (2 * Real.sqrt (C * (α * C + β + ℓ) - 1)) ^ 2 < ((1 + α) * C) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr]
      linarith
    nlinarith [Real.sqrt_nonneg (C * (α * C + β + ℓ) - 1)]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hr), mul_zero]
    exact hsumPos

/-- Quantitative linear semiprime relaxation gap: once `8 * (β + ℓ) ≤ (α - 1)^2 * C`, the
witness sum `(1 + α) * C` exceeds `2 * √rC` by an explicit linear fraction of `C`. -/
theorem golomb_linear_semiprime_gap {α β ℓ C : ℝ}
    (hα : 1 < α) (hC : 0 < C) (hlarge : 8 * (β + ℓ) ≤ (α - 1) ^ 2 * C) :
    let rC := C * (α * C + β + ℓ) - 1
    (α - 1) ^ 2 / (4 * (1 + α)) * C < (1 + α) * C - 2 * Real.sqrt rC := by
  dsimp only
  have hposSq : 0 < (α - 1) ^ 2 * C := mul_pos (sq_pos_of_pos (by linarith)) hC
  have h1α : 0 < 1 + α := by linarith
  have h4 : 4 * (β + ℓ) < (α - 1) ^ 2 * C := by linarith
  have hsqrt : 2 * Real.sqrt (C * (α * C + β + ℓ) - 1) < (1 + α) * C :=
    (golomb_sum_gap_positive hα hC h4).2
  by_cases hr : 0 ≤ C * (α * C + β + ℓ) - 1
  · have hprod :
        ((1 + α) * C - 2 * Real.sqrt (C * (α * C + β + ℓ) - 1)) *
            ((1 + α) * C + 2 * Real.sqrt (C * (α * C + β + ℓ) - 1)) =
          C * ((α - 1) ^ 2 * C - 4 * (β + ℓ)) + 4 := by
      have hsq : (2 * Real.sqrt (C * (α * C + β + ℓ) - 1)) ^ 2 =
          4 * (C * (α * C + β + ℓ) - 1) := by
        rw [mul_pow, Real.sq_sqrt hr]
        ring
      nlinarith
    have hlow : (α - 1) ^ 2 / 2 * C ^ 2 < C * ((α - 1) ^ 2 * C - 4 * (β + ℓ)) + 4 := by
      have hsub : (α - 1) ^ 2 * C / 2 ≤ (α - 1) ^ 2 * C - 4 * (β + ℓ) := by linarith
      nlinarith
    have hupper :
        ((1 + α) * C - 2 * Real.sqrt (C * (α * C + β + ℓ) - 1)) *
            ((1 + α) * C + 2 * Real.sqrt (C * (α * C + β + ℓ) - 1)) <
          ((1 + α) * C - 2 * Real.sqrt (C * (α * C + β + ℓ) - 1)) * (2 * ((1 + α) * C)) :=
      mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hsqrt)
    have hcomb :
        (α - 1) ^ 2 / 2 * C ^ 2 <
          ((1 + α) * C - 2 * Real.sqrt (C * (α * C + β + ℓ) - 1)) * (2 * ((1 + α) * C)) :=
      lt_trans hlow (hprod ▸ hupper)
    have hden : 0 < 4 * (1 + α) := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hr), mul_zero, sub_zero]
    have hden : 0 < 4 * (1 + α) := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith

/-- H18's explicit 12-variable degree-6 Golomb exponent sequence
`[0, 3, 7, 12, 18, 26, 39, 55, 72, 96, 106, 131]`. -/
def degreeSixGolombExp : Fin 12 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 7
  | ⟨3, _⟩ => 12
  | ⟨4, _⟩ => 18
  | ⟨5, _⟩ => 26
  | ⟨6, _⟩ => 39
  | ⟨7, _⟩ => 55
  | ⟨8, _⟩ => 72
  | ⟨9, _⟩ => 96
  | ⟨10, _⟩ => 106
  | ⟨11, _⟩ => 131

private def golombPosPair : ℕ → Fin 12 × Fin 12
  | 3 => (0, 1)
  | 4 => (1, 2)
  | 5 => (2, 3)
  | 6 => (3, 4)
  | 7 => (0, 2)
  | 8 => (4, 5)
  | 9 => (1, 3)
  | 10 => (9, 10)
  | 11 => (2, 4)
  | 12 => (0, 3)
  | 13 => (5, 6)
  | 14 => (3, 5)
  | 15 => (1, 4)
  | 16 => (6, 7)
  | 17 => (7, 8)
  | 18 => (0, 4)
  | 19 => (2, 5)
  | 21 => (4, 6)
  | 23 => (1, 5)
  | 24 => (8, 9)
  | 25 => (10, 11)
  | 26 => (0, 5)
  | 27 => (3, 6)
  | 29 => (5, 7)
  | 32 => (2, 6)
  | 33 => (6, 8)
  | 34 => (8, 10)
  | 35 => (9, 11)
  | 36 => (1, 6)
  | 37 => (4, 7)
  | 39 => (0, 6)
  | 41 => (7, 9)
  | 43 => (3, 7)
  | 46 => (5, 8)
  | 48 => (2, 7)
  | 51 => (7, 10)
  | 52 => (1, 7)
  | 54 => (4, 8)
  | 55 => (0, 7)
  | 57 => (6, 9)
  | 59 => (8, 11)
  | 60 => (3, 8)
  | 65 => (2, 8)
  | 67 => (6, 10)
  | 69 => (1, 8)
  | 70 => (5, 9)
  | 72 => (0, 8)
  | 76 => (7, 11)
  | 78 => (4, 9)
  | 80 => (5, 10)
  | 84 => (3, 9)
  | 88 => (4, 10)
  | 89 => (2, 9)
  | 92 => (6, 11)
  | 93 => (1, 9)
  | 94 => (3, 10)
  | 96 => (0, 9)
  | 99 => (2, 10)
  | 103 => (1, 10)
  | 105 => (5, 11)
  | 106 => (0, 10)
  | 113 => (4, 11)
  | 119 => (3, 11)
  | 124 => (2, 11)
  | 128 => (1, 11)
  | 131 => (0, 11)
  | _ => (0, 0)

/-- All `132` ordered differences `s_i - s_j` (`i ≠ j`) of H18's explicit 12-variable degree-6
Golomb exponent list are pairwise distinct. -/
theorem degree_six_golomb_exponents_distinct :
    (∀ i₁ j₁ i₂ j₂ : Fin 12, i₁ ≠ j₁ → i₂ ≠ j₂ →
      degreeSixGolombExp i₁ - degreeSixGolombExp j₁ =
        degreeSixGolombExp i₂ - degreeSixGolombExp j₂ →
      i₁ = i₂ ∧ j₁ = j₂) ∧
    ((Finset.offDiag (Finset.univ : Finset (Fin 12))).image
      (fun p => degreeSixGolombExp p.1 - degreeSixGolombExp p.2)).card = 132 := by
  have hmono : ∀ i j : Fin 12, i < j → degreeSixGolombExp i < degreeSixGolombExp j := by
    decide
  have hinv : ∀ i j : Fin 12, i < j →
      golombPosPair (degreeSixGolombExp j - degreeSixGolombExp i).toNat = (i, j) := by
    decide
  have hinj : ∀ i₁ j₁ i₂ j₂ : Fin 12, i₁ ≠ j₁ → i₂ ≠ j₂ →
      degreeSixGolombExp i₁ - degreeSixGolombExp j₁ =
        degreeSixGolombExp i₂ - degreeSixGolombExp j₂ →
      i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ h1 h2 heq
    rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
    · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
      · have hrev : degreeSixGolombExp j₁ - degreeSixGolombExp i₁ =
            degreeSixGolombExp j₂ - degreeSixGolombExp i₂ := by omega
        have hp := congrArg (fun x : ℤ => golombPosPair x.toNat) hrev
        rw [hinv i₁ j₁ hlt1, hinv i₂ j₂ hlt2] at hp
        exact Prod.mk.inj hp
      · have := hmono i₁ j₁ hlt1
        have := hmono j₂ i₂ hgt2
        omega
    · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
      · have := hmono j₁ i₁ hgt1
        have := hmono i₂ j₂ hlt2
        omega
      · have hp := congrArg (fun x : ℤ => golombPosPair x.toNat) heq
        rw [hinv j₁ i₁ hgt1, hinv j₂ i₂ hgt2] at hp
        have ⟨hj, hi⟩ := Prod.mk.inj hp
        exact ⟨hi, hj⟩
  refine ⟨hinj, ?_⟩
  rw [Finset.card_image_of_injOn]
  · simp [Finset.offDiag_card]
  · intro p₁ hp₁ p₂ hp₂ heq
    have hne1 : p₁.1 ≠ p₁.2 := (Finset.mem_offDiag.mp hp₁).2.2
    have hne2 : p₂.1 ≠ p₂.2 := (Finset.mem_offDiag.mp hp₂).2.2
    have ⟨h1, h2⟩ := hinj p₁.1 p₁.2 p₂.1 p₂.2 hne1 hne2 heq
    exact Prod.ext h1 h2

/-! ## 2. H4B / H18 explicit 23-coefficient degree-4 Walsh polynomial -/

/-- Six-bit population count for `n < 64`. -/
def bitCount6 (n : ℕ) : ℕ :=
  n % 2 + (n / 2) % 2 + (n / 4) % 2 + (n / 8) % 2 + (n / 16) % 2 + (n / 32) % 2

private def bitDot6 (t u : ℕ) : ℕ :=
  (t % 2) * (u % 2) + ((t / 2) % 2) * ((u / 2) % 2) +
    ((t / 4) % 2) * ((u / 4) % 2) + ((t / 8) % 2) * ((u / 8) % 2) +
    ((t / 16) % 2) * ((u / 16) % 2) + ((t / 32) % 2) * ((u / 32) % 2)

private def bitSubset6 (t u : ℕ) : Bool :=
  decide (t % 2 ≤ u % 2) && decide ((t / 2) % 2 ≤ (u / 2) % 2) &&
    decide ((t / 4) % 2 ≤ (u / 4) % 2) && decide ((t / 8) % 2 ≤ (u / 8) % 2) &&
    decide ((t / 16) % 2 ≤ (u / 16) % 2) && decide ((t / 32) % 2 ≤ (u / 32) % 2)

/-- Register-interchange involution `((t & 7) << 3) | (t >> 3)` on 6-bit masks. -/
def h4bSwapMask (t : ℕ) : ℕ :=
  (t % 8) * 8 + t / 8

/-- H4B's exact 23 nonzero orbit coefficients on weight `≥ 3` masks of `{0, 1}^6`
modulo register interchange. -/
def h4bOrbitCoeff : ℕ → ℤ
  | 7 => -509
  | 11 => -85
  | 13 => -17
  | 14 => 441
  | 15 => 64000
  | 19 => 218
  | 21 => -194
  | 22 => -13
  | 23 => 7023
  | 27 => 287
  | 28 => 232
  | 29 => -63911
  | 30 => -6951
  | 31 => 242
  | 37 => 13
  | 38 => 23
  | 39 => 1402
  | 45 => -10
  | 46 => -1413
  | 47 => 167
  | 54 => -14
  | 55 => -173
  | 63 => 126
  | _ => 0

/-- Boolean Walsh character `χ_t(u) = (-1)^{|t & u|}` on `Fin 64`. -/
def h4bWalshChar (t u : Fin 64) : ℤ :=
  if bitCount6 (t.1 &&& u.1) % 2 = 0 then 1 else -1

/-- H4B's exact 23-coefficient degree-4 Walsh polynomial `q : Fin 64 → ℤ`. -/
def h4bWalshQ (u : Fin 64) : ℤ :=
  ∑ t : Fin 64, h4bOrbitCoeff (min t.1 (h4bSwapMask t.1)) * h4bWalshChar t u

/-- First 4-bit box register coordinate `X(u) = 8 + (u & 7) ∈ [8, 15]`. -/
def h4bX (u : Fin 64) : ℤ :=
  8 + (u.1 % 8 : ℕ)

/-- Second 4-bit box register coordinate `Y(u) = 8 + (u >> 3) ∈ [8, 15]`. -/
def h4bY (u : Fin 64) : ℤ :=
  8 + (u.1 / 8 : ℕ)

private def h4bWalshQTableNat : ℕ → ℤ
  | 0 => 1379 | 1 => -1189 | 2 => -1109 | 3 => 5563
  | 4 => 413 | 5 => 25497 | 6 => 254637 | 7 => -289263
  | 8 => -1189 | 9 => 1023 | 10 => -3601 | 11 => -693
  | 12 => -24895 | 13 => -1143 | 14 => -222107 | 15 => 256677
  | 16 => -1109 | 17 => -3601 | 18 => 767 | 19 => -597
  | 20 => -256583 | 21 => 233641 | 22 => 1469 | 23 => 30085
  | 24 => 5563 | 25 => -693 | 26 => -597 | 27 => 83
  | 28 => 278277 | 29 => -255391 | 30 => -31315 | 31 => 1
  | 32 => 413 | 33 => -24895 | 34 => -256583 | 35 => 278277
  | 36 => 7 | 37 => 119 | 38 => 163 | 39 => 6571
  | 40 => 25497 | 41 => -1143 | 42 => 233641 | 43 => -255391
  | 44 => 119 | 45 => -13 | 46 => -6785 | 47 => 3
  | 48 => 254637 | 49 => -222107 | 50 => 1469 | 51 => -31315
  | 52 => 163 | 53 => -6785 | 54 => -133 | 55 => -1
  | 56 => -289263 | 57 => 256677 | 58 => 30085 | 59 => 1
  | 60 => 6571 | 61 => 3 | 62 => -1 | 63 => -1
  | _ => 0

private def sumPow2 : ℕ → (ℕ → ℤ) → ℤ
  | 0, f => f 0
  | k + 1, f => sumPow2 k f + sumPow2 k (fun i => f (i + 2 ^ k))

private def allPow2 : ℕ → (ℕ → Bool) → Bool
  | 0, p => p 0
  | k + 1, p => allPow2 k p && allPow2 k (fun i => p (i + 2 ^ k))

private theorem sumPow2_eq_sum_range (k : ℕ) (f : ℕ → ℤ) :
    sumPow2 k f = ∑ i ∈ Finset.range (2 ^ k), f i := by
  induction k generalizing f with
  | zero => simp [sumPow2]
  | succ k ih =>
    rw [sumPow2, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

private theorem sumPow2_six_eq_fin_sum (f : ℕ → ℤ) :
    (∑ i : Fin 64, f i.1) = sumPow2 6 f := by
  rw [sumPow2_eq_sum_range, Fin.sum_univ_eq_sum_range f 64]
  rfl

private theorem allPow2_spec (k : ℕ) (p : ℕ → Bool) (h : allPow2 k p = true) :
    ∀ i < 2 ^ k, p i = true := by
  induction k generalizing p with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact h
  | succ k ih =>
    simp only [allPow2, Bool.and_eq_true] at h
    intro i hi
    by_cases hlt : i < 2 ^ k
    · exact ih p h.1 i hlt
    · have hsub : i - 2 ^ k < 2 ^ k := by rw [pow_succ] at hi; omega
      have hres := ih (fun j => p (j + 2 ^ k)) h.2 (i - 2 ^ k) hsub
      rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hlt)] at hres

private theorem bitSubset6_iff_land (t u : Fin 64) :
    bitSubset6 t.1 u.1 = true ↔ (u.1 &&& t.1) = t.1 := by
  have hbit (k : ℕ) (hk : k < 6) :
      ((u.1 &&& t.1).testBit k = t.1.testBit k) ↔
        (t.1 / 2 ^ k) % 2 ≤ (u.1 / 2 ^ k) % 2 := by
    rw [Nat.testBit_and, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have ht : (t.1 / 2 ^ k) % 2 = 0 ∨ (t.1 / 2 ^ k) % 2 = 1 := by omega
    have hu : (u.1 / 2 ^ k) % 2 = 0 ∨ (u.1 / 2 ^ k) % 2 = 1 := by omega
    rcases ht with ht | ht <;> rcases hu with hu | hu <;> simp [ht, hu]
  have hhi (k : ℕ) (hk : 6 ≤ k) :
      (u.1 &&& t.1).testBit k = t.1.testBit k := by
    have hpow : 64 ≤ 2 ^ k := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le t.2 hpow), Bool.and_false]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 6
    · rw [hbit k hk]
      simp only [bitSubset6, Bool.and_eq_true, decide_eq_true_eq] at h
      interval_cases k <;> simp_all
    · exact hhi k (Nat.le_of_not_lt hk)
  · intro h
    have h0 := (hbit 0 (by omega)).mp (congrArg (fun n => n.testBit 0) h)
    have h1 := (hbit 1 (by omega)).mp (congrArg (fun n => n.testBit 1) h)
    have h2 := (hbit 2 (by omega)).mp (congrArg (fun n => n.testBit 2) h)
    have h3 := (hbit 3 (by omega)).mp (congrArg (fun n => n.testBit 3) h)
    have h4 := (hbit 4 (by omega)).mp (congrArg (fun n => n.testBit 4) h)
    have h5 := (hbit 5 (by omega)).mp (congrArg (fun n => n.testBit 5) h)
    simp only [bitSubset6, Bool.and_eq_true, decide_eq_true_eq]
    norm_num at h0 h1 h2 h3 h4 h5
    exact ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

private theorem bitDot6_eq_bitCount6_land (t u : ℕ) :
    bitDot6 t u = bitCount6 (t &&& u) := by
  have hbit (k : ℕ) :
      ((t &&& u) / 2 ^ k) % 2 = ((t / 2 ^ k) % 2) * ((u / 2 ^ k) % 2) := by
    have htb := Nat.testBit_and (x := t) (y := u) (i := k)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq] at htb
    have htu : ((t &&& u) / 2 ^ k) % 2 = 0 ∨ ((t &&& u) / 2 ^ k) % 2 = 1 := by omega
    have ht : (t / 2 ^ k) % 2 = 0 ∨ (t / 2 ^ k) % 2 = 1 := by omega
    have hu : (u / 2 ^ k) % 2 = 0 ∨ (u / 2 ^ k) % 2 = 1 := by omega
    rcases htu with htu | htu <;> rcases ht with ht | ht <;> rcases hu with hu | hu <;>
      simp_all
  have h0 := hbit 0
  have h1 := hbit 1
  have h2 := hbit 2
  have h3 := hbit 3
  have h4 := hbit 4
  have h5 := hbit 5
  norm_num at h0 h1 h2 h3 h4 h5
  simp only [bitDot6, bitCount6, h0, h1, h2, h3, h4, h5]

private theorem h4bWalshQ_eq_table (u : Fin 64) : h4bWalshQ u = h4bWalshQTableNat u.1 := by
  have hall :
      allPow2 6 (fun v =>
        decide (sumPow2 6 (fun t =>
          h4bOrbitCoeff (min t (h4bSwapMask t)) *
            (if bitDot6 t v % 2 = 0 then 1 else -1)) = h4bWalshQTableNat v)) = true := by
    decide
  have hu := allPow2_spec 6 _ hall u.1 u.2
  rw [decide_eq_true_eq] at hu
  unfold h4bWalshQ h4bWalshChar
  have hcongr :
      (∑ t : Fin 64, h4bOrbitCoeff (min t.1 (h4bSwapMask t.1)) *
          (if bitCount6 (t.1 &&& u.1) % 2 = 0 then 1 else -1)) =
        ∑ t : Fin 64, h4bOrbitCoeff (min t.1 (h4bSwapMask t.1)) *
          (if bitDot6 t.1 u.1 % 2 = 0 then 1 else -1) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [bitDot6_eq_bitCount6_land]
  rw [hcongr, sumPow2_six_eq_fin_sum
    (fun t => h4bOrbitCoeff (min t (h4bSwapMask t)) * (if bitDot6 t u.1 % 2 = 0 then 1 else -1))]
  exact hu

/-- H4B's 23 nonzero orbit coefficients cover all `42` Walsh masks of weight at least `3`
and vanish identically on all `22` masks of weight at most `2`. -/
theorem h4b_walsh_orbit_structure :
    (Finset.univ.filter (fun t : Fin 64 => 3 ≤ bitCount6 t.1)).card = 42 ∧
    ((Finset.univ.filter (fun t : Fin 64 => 3 ≤ bitCount6 t.1)).image
      (fun t : Fin 64 => min t.1 (h4bSwapMask t.1))).card = 23 ∧
    (∀ t : Fin 64, h4bOrbitCoeff (min t.1 (h4bSwapMask t.1)) ≠ 0 ↔ 3 ≤ bitCount6 t.1) := by
  decide

/-- Kernel verification of H4B's 23-coefficient degree-4 Walsh polynomial:
there are `22` Boolean monomials of degree `≤ 2` on `{0, 1}^6`, `h4bWalshQ` is orthogonal to
every one of them, and `127` is pole-free on `[8, 15]^2` (`min |X(u) * Y(u) - 127| > 0`). -/
theorem h4b_walsh_orthogonal_all_quadratics :
    (Finset.univ.filter (fun t : Fin 64 => bitCount6 t.1 ≤ 2)).card = 22 ∧
    (∀ t : Fin 64, bitCount6 t.1 ≤ 2 →
      ∑ u : Fin 64, (if (u.1 &&& t.1) = t.1 then h4bWalshQ u else 0) = 0) ∧
    (∀ u : Fin 64, 0 < |h4bX u * h4bY u - 127|) := by
  refine ⟨by decide, ?_, by decide⟩
  have hfast :
      allPow2 6 (fun t =>
        !decide (bitCount6 t ≤ 2) ||
          decide (sumPow2 6 (fun u =>
            if bitSubset6 t u then h4bWalshQTableNat u else 0) = 0)) = true := by
    decide
  intro t ht
  have hsum :
      (∑ u : Fin 64, (if (u.1 &&& t.1) = t.1 then h4bWalshQ u else 0)) =
        ∑ u : Fin 64, (if bitSubset6 t.1 u.1 = true then h4bWalshQTableNat u.1 else 0) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [if_congr (bitSubset6_iff_land t u).symm (h4bWalshQ_eq_table u) rfl]
  rw [hsum, sumPow2_six_eq_fin_sum
    (fun u => if bitSubset6 t.1 u = true then h4bWalshQTableNat u else 0)]
  have hcheck := allPow2_spec 6 _ hfast t.1 t.2
  simp [ht] at hcheck
  exact hcheck

/-! ## 3. Wave 13 `#3a` scattered QFT readout theorems -/

/-- Pointwise short-ray Gram bound: if `a ≥ 0` on `I`, `B ≤ 1`, and every `h ∈ I` has at most
`M` neighbors `ℓ ∈ I` with `max(|h|, |ℓ|) ≤ L * gcd(|h|, |ℓ|)`, then the short-ray Gram sum is
bounded by `M * ∑ h ∈ I, (a h)^2`. -/
theorem short_ray_gram_le_diag (I : Finset ℤ) (a B : ℤ → ℝ) (L M : ℕ)
    (ha : ∀ h ∈ I, 0 ≤ a h) (hB : ∀ d : ℤ, B d ≤ 1)
    (hdeg : ∀ h ∈ I,
      (I.filter (fun ℓ => max h.natAbs ℓ.natAbs ≤ L * Nat.gcd h.natAbs ℓ.natAbs)).card ≤ M) :
    ∑ h ∈ I, ∑ ℓ ∈ I,
      (if max h.natAbs ℓ.natAbs ≤ L * Nat.gcd h.natAbs ℓ.natAbs then
        a h * a ℓ * B (h - ℓ) else 0) ≤
      (M : ℝ) * ∑ h ∈ I, (a h) ^ 2 := by
  let P : ℤ → ℤ → Prop := fun h ℓ => max h.natAbs ℓ.natAbs ≤ L * Nat.gcd h.natAbs ℓ.natAbs
  have hPsym : ∀ h ℓ : ℤ, P h ℓ ↔ P ℓ h := by
    intro h ℓ
    simp only [P, max_comm, Nat.gcd_comm]
  have hstep1 :
      (∑ h ∈ I, ∑ ℓ ∈ I, if P h ℓ then a h * a ℓ * B (h - ℓ) else 0) ≤
        ∑ h ∈ I, ∑ ℓ ∈ I, if P h ℓ then ((a h) ^ 2 + (a ℓ) ^ 2) / 2 else 0 := by
    refine Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun ℓ hℓ => ?_
    split_ifs
    · have h1 : a h * a ℓ * B (h - ℓ) ≤ a h * a ℓ := by
        calc
          a h * a ℓ * B (h - ℓ) ≤ a h * a ℓ * 1 :=
            mul_le_mul_of_nonneg_left (hB (h - ℓ)) (mul_nonneg (ha h hh) (ha ℓ hℓ))
          _ = a h * a ℓ := mul_one _
      have h2 : a h * a ℓ ≤ ((a h) ^ 2 + (a ℓ) ^ 2) / 2 := by
        nlinarith [sq_nonneg (a h - a ℓ)]
      exact h1.trans h2
    · exact le_refl 0
  have hsplit :
      (∑ h ∈ I, ∑ ℓ ∈ I, if P h ℓ then ((a h) ^ 2 + (a ℓ) ^ 2) / 2 else 0) =
        (∑ h ∈ I, ∑ ℓ ∈ I, if P h ℓ then (a h) ^ 2 / 2 else 0) +
          (∑ h ∈ I, ∑ ℓ ∈ I, if P h ℓ then (a ℓ) ^ 2 / 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs <;> ring
  have hsym :
      (∑ h ∈ I, ∑ ℓ ∈ I, if P h ℓ then (a ℓ) ^ 2 / 2 else 0) =
        ∑ h ∈ I, ∑ ℓ ∈ I, if P h ℓ then (a h) ^ 2 / 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun ℓ _ => ?_
    rw [if_congr (hPsym ℓ h) rfl rfl]
  have hdiag :
      (∑ h ∈ I, ∑ ℓ ∈ I, if P h ℓ then (a h) ^ 2 / 2 else 0) +
          (∑ h ∈ I, ∑ ℓ ∈ I, if P h ℓ then (a h) ^ 2 / 2 else 0) =
        ∑ h ∈ I, ((I.filter (fun ℓ => P h ℓ)).card : ℝ) * (a h) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_add_distrib]
    have hinner :
        (∑ ℓ ∈ I, ((if P h ℓ then (a h) ^ 2 / 2 else 0) +
            (if P h ℓ then (a h) ^ 2 / 2 else 0))) =
          ∑ ℓ ∈ I, if P h ℓ then (a h) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      split_ifs <;> ring
    rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hdegBound :
      (∑ h ∈ I, ((I.filter (fun ℓ => P h ℓ)).card : ℝ) * (a h) ^ 2) ≤
        (M : ℝ) * ∑ h ∈ I, (a h) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg h hh)) (sq_nonneg (a h))
  calc
    (∑ h ∈ I, ∑ ℓ ∈ I, if P h ℓ then a h * a ℓ * B (h - ℓ) else 0)
      ≤ ∑ h ∈ I, ∑ ℓ ∈ I, if P h ℓ then ((a h) ^ 2 + (a ℓ) ^ 2) / 2 else 0 := hstep1
    _ = ∑ h ∈ I, ((I.filter (fun ℓ => P h ℓ)).card : ℝ) * (a h) ^ 2 := by
          rw [hsplit, hsym, hdiag]
    _ ≤ (M : ℝ) * ∑ h ∈ I, (a h) ^ 2 := hdegBound

/-- Every nonzero integer `h` has at most `2 * L * τ(|h|)` nonzero short-ray neighbors `ℓ ∈ I`
satisfying `max(|h|, |ℓ|) ≤ L * gcd(|h|, |ℓ|)`. -/
theorem primitive_height_degree_le (I : Finset ℤ) (h : ℤ) (L : ℕ)
    (hh : h ≠ 0) (hI : ∀ ℓ ∈ I, ℓ ≠ 0) :
    (I.filter (fun ℓ => max h.natAbs ℓ.natAbs ≤ L * Nat.gcd h.natAbs ℓ.natAbs)).card ≤
      2 * L * (Nat.divisors h.natAbs).card := by
  let S := I.filter (fun ℓ => max h.natAbs ℓ.natAbs ≤ L * Nat.gcd h.natAbs ℓ.natAbs)
  let T := (Nat.divisors h.natAbs) ×ˢ ((Finset.Icc 1 L) ×ˢ (Finset.univ : Finset Bool))
  let f : ℤ → ℕ × (ℕ × Bool) := fun ℓ =>
    (Nat.gcd h.natAbs ℓ.natAbs, (ℓ.natAbs / Nat.gcd h.natAbs ℓ.natAbs, decide (ℓ < 0)))
  have hmaps : ∀ ℓ ∈ S, f ℓ ∈ T := by
    intro ℓ hℓ
    obtain ⟨hℓI, hbound⟩ := Finset.mem_filter.mp hℓ
    have hℓne : ℓ ≠ 0 := hI ℓ hℓI
    have hhpos : 0 < h.natAbs := Int.natAbs_pos.mpr hh
    have hℓpos : 0 < ℓ.natAbs := Int.natAbs_pos.mpr hℓne
    have hgpos : 0 < Nat.gcd h.natAbs ℓ.natAbs := Nat.gcd_pos_of_pos_left _ hhpos
    have hgdvd : Nat.gcd h.natAbs ℓ.natAbs ∣ ℓ.natAbs := Nat.gcd_dvd_right _ _
    have hmul : Nat.gcd h.natAbs ℓ.natAbs * (ℓ.natAbs / Nat.gcd h.natAbs ℓ.natAbs) = ℓ.natAbs :=
      Nat.mul_div_cancel' hgdvd
    have hq1 : 1 ≤ ℓ.natAbs / Nat.gcd h.natAbs ℓ.natAbs := by
      by_contra hq0
      have h0 : ℓ.natAbs / Nat.gcd h.natAbs ℓ.natAbs = 0 :=
        Nat.lt_one_iff.mp (Nat.lt_of_not_ge hq0)
      rw [h0, mul_zero] at hmul
      omega
    have hqL : ℓ.natAbs / Nat.gcd h.natAbs ℓ.natAbs ≤ L := by
      have hle :
          Nat.gcd h.natAbs ℓ.natAbs * (ℓ.natAbs / Nat.gcd h.natAbs ℓ.natAbs) ≤
            Nat.gcd h.natAbs ℓ.natAbs * L := by
        calc
          Nat.gcd h.natAbs ℓ.natAbs * (ℓ.natAbs / Nat.gcd h.natAbs ℓ.natAbs)
            = ℓ.natAbs := hmul
          _ ≤ max h.natAbs ℓ.natAbs := le_max_right _ _
          _ ≤ L * Nat.gcd h.natAbs ℓ.natAbs := hbound
          _ = Nat.gcd h.natAbs ℓ.natAbs * L := mul_comm _ _
      exact Nat.le_of_mul_le_mul_left hle hgpos
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, Int.natAbs_ne_zero.mpr hh⟩
    · exact Finset.mem_Icc.mpr ⟨hq1, hqL⟩
  have hinj : Set.InjOn f S := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hfeq
    have hℓ₁ne : ℓ₁ ≠ 0 := hI ℓ₁ (Finset.mem_filter.mp hℓ₁).1
    have hℓ₂ne : ℓ₂ ≠ 0 := hI ℓ₂ (Finset.mem_filter.mp hℓ₂).1
    have hg : Nat.gcd h.natAbs ℓ₁.natAbs = Nat.gcd h.natAbs ℓ₂.natAbs :=
      congrArg Prod.fst hfeq
    have hq : ℓ₁.natAbs / Nat.gcd h.natAbs ℓ₁.natAbs =
        ℓ₂.natAbs / Nat.gcd h.natAbs ℓ₂.natAbs :=
      congrArg (fun p => p.2.1) hfeq
    have hsgn : decide (ℓ₁ < 0) = decide (ℓ₂ < 0) :=
      congrArg (fun p => p.2.2) hfeq
    have habs : ℓ₁.natAbs = ℓ₂.natAbs := by
      calc
        ℓ₁.natAbs = Nat.gcd h.natAbs ℓ₁.natAbs * (ℓ₁.natAbs / Nat.gcd h.natAbs ℓ₁.natAbs) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        _ = Nat.gcd h.natAbs ℓ₂.natAbs * (ℓ₂.natAbs / Nat.gcd h.natAbs ℓ₂.natAbs) := by
          rw [hq, hg]
        _ = ℓ₂.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hsgnIff : ℓ₁ < 0 ↔ ℓ₂ < 0 := by
      simpa only [decide_eq_decide] using hsgn
    rcases Int.natAbs_eq ℓ₁ with h1 | h1 <;> rcases Int.natAbs_eq ℓ₂ with h2 | h2 <;> omega
  have hcard : S.card ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hTcard : T.card = 2 * L * (Nat.divisors h.natAbs).card := by
    simp only [T, Finset.card_product, Nat.card_Icc, Finset.card_univ, Fintype.card_bool,
      Nat.add_sub_cancel]
    ring
  exact hcard.trans_eq hTcard

/-- Combined Wave 13 `#3a` short-ray Gram bound using the divisor degree estimate
`M = 2 * L * τMax` over a finite set `I` of nonzero integer return indices. -/
theorem short_ray_gram_le_divisor_diag (I : Finset ℤ) (a B : ℤ → ℝ) (L τMax : ℕ)
    (hI : ∀ h ∈ I, h ≠ 0) (ha : ∀ h ∈ I, 0 ≤ a h) (hB : ∀ d : ℤ, B d ≤ 1)
    (hτ : ∀ h ∈ I, (Nat.divisors h.natAbs).card ≤ τMax) :
    ∑ h ∈ I, ∑ ℓ ∈ I,
      (if max h.natAbs ℓ.natAbs ≤ L * Nat.gcd h.natAbs ℓ.natAbs then
        a h * a ℓ * B (h - ℓ) else 0) ≤
      ((2 * L * τMax : ℕ) : ℝ) * ∑ h ∈ I, (a h) ^ 2 := by
  refine short_ray_gram_le_diag I a B L (2 * L * τMax) ha hB fun h hh => ?_
  calc
    (I.filter (fun ℓ => max h.natAbs ℓ.natAbs ≤ L * Nat.gcd h.natAbs ℓ.natAbs)).card
      ≤ 2 * L * (Nat.divisors h.natAbs).card := primitive_height_degree_le I h L (hI h hh) hI
    _ ≤ 2 * L * τMax := Nat.mul_le_mul_left (2 * L) (hτ h hh)

/-- Weak duality for joint weights charged via axis occupancy: given a positive joint weight
`W : Z → ℝ` covered by nonnegative axis potentials `u : ι → T → ℝ` with total capacity
`Γ = ∑ i, ∑ t, u i t > 0`, the normalized additive mixture `Q z = (∑ i, u i (proj i z)) / Γ`
has nonnegative unit-sum axis weights, satisfies `∀ z, 0 < Q z`, and obeys
`∑ z, (num z)^2 / Q z ≤ Γ * ∑ z, (num z)^2 / W z`. -/
theorem axis_cover_weighted_am_gm_duality {Z ι T : Type*} [Fintype Z] [Fintype ι] [Fintype T]
    (proj : ι → Z → T) (W num : Z → ℝ) (u : ι → T → ℝ)
    (hW : ∀ z, 0 < W z) (hu : ∀ i t, 0 ≤ u i t)
    (hcover : ∀ z, W z ≤ ∑ i : ι, u i (proj i z))
    (hΓ : 0 < ∑ i : ι, ∑ t : T, u i t) :
    let Γ := ∑ i : ι, ∑ t : T, u i t
    let Q := fun z : Z => (∑ i : ι, u i (proj i z)) / Γ
    (∀ i t, 0 ≤ u i t / Γ) ∧
      (∑ i : ι, ∑ t : T, u i t / Γ = 1) ∧
      (∀ z : Z, 0 < Q z) ∧
      (∑ z : Z, (num z) ^ 2 / Q z ≤ Γ * ∑ z : Z, (num z) ^ 2 / W z) := by
  dsimp only
  refine ⟨fun i t => div_nonneg (hu i t) (le_of_lt hΓ), ?_, ?_, ?_⟩
  · simp_rw [← Finset.sum_div]
    exact div_self (ne_of_gt hΓ)
  · intro z
    exact div_pos (lt_of_lt_of_le (hW z) (hcover z)) hΓ
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hdiv :
        (∑ i : ι, ∑ t : T, u i t) / (∑ i : ι, u i (proj i z)) ≤
          (∑ i : ι, ∑ t : T, u i t) / W z :=
      div_le_div_of_nonneg_left (le_of_lt hΓ) (hW z) (hcover z)
    have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (num z))
    calc
      (num z) ^ 2 / ((∑ i : ι, u i (proj i z)) / ∑ i : ι, ∑ t : T, u i t)
        = (num z) ^ 2 * ((∑ i : ι, ∑ t : T, u i t) / ∑ i : ι, u i (proj i z)) := by
            rw [div_div_eq_mul_div, mul_div_assoc]
      _ ≤ (num z) ^ 2 * ((∑ i : ι, ∑ t : T, u i t) / W z) := hmul
      _ = (∑ i : ι, ∑ t : T, u i t) * ((num z) ^ 2 / W z) := by ring

/-- Weak linear-programming duality for axis-occupancy packing: every nonnegative measure `μ`
with at most unit mass on every axis fiber satisfies `∑ z, μ z * W z ≤ Γ` for any nonnegative
dual cover `u` of `W`, and `∑ z, μ z * Q z ≤ 1` for the normalized additive mixture `Q`. -/
theorem axis_packing_le_cover_capacity {Z ι T : Type*}
    [Fintype Z] [Fintype ι] [Fintype T] [DecidableEq T]
    (proj : ι → Z → T) (W μ : Z → ℝ) (u : ι → T → ℝ)
    (hμ0 : ∀ z, 0 ≤ μ z)
    (hμ1 : ∀ i t, ∑ z ∈ Finset.univ.filter (fun z => proj i z = t), μ z ≤ 1)
    (hu : ∀ i t, 0 ≤ u i t)
    (hcover : ∀ z, W z ≤ ∑ i : ι, u i (proj i z))
    (hΓ : 0 < ∑ i : ι, ∑ t : T, u i t) :
    let Γ := ∑ i : ι, ∑ t : T, u i t
    let Q := fun z : Z => (∑ i : ι, u i (proj i z)) / Γ
    (∑ z : Z, μ z * W z ≤ Γ) ∧ (∑ z : Z, μ z * Q z ≤ 1) := by
  dsimp only
  have hpack :
      (∑ z : Z, μ z * (∑ i : ι, u i (proj i z))) ≤ ∑ i : ι, ∑ t : T, u i t := by
    calc
      (∑ z : Z, μ z * (∑ i : ι, u i (proj i z)))
        = ∑ z : Z, ∑ i : ι, μ z * u i (proj i z) :=
            Finset.sum_congr rfl fun z _ => Finset.mul_sum _ _ _
      _ = ∑ i : ι, ∑ z : Z, μ z * u i (proj i z) := Finset.sum_comm
      _ ≤ ∑ i : ι, ∑ t : T, u i t := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hfib :
                (∑ z : Z, μ z * u i (proj i z)) =
                  ∑ t : T,
                    ∑ z ∈ Finset.univ.filter (fun z => proj i z = t),
                      μ z * u i (proj i z) := by
              symm
              exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
            rw [hfib]
            refine Finset.sum_le_sum fun t _ => ?_
            have hconst :
                (∑ z ∈ Finset.univ.filter (fun z => proj i z = t),
                    μ z * u i (proj i z)) =
                  (∑ z ∈ Finset.univ.filter (fun z => proj i z = t), μ z) * u i t := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun z hz => ?_
              rw [(Finset.mem_filter.mp hz).2]
            rw [hconst]
            calc
              (∑ z ∈ Finset.univ.filter (fun z => proj i z = t), μ z) * u i t
                ≤ 1 * u i t := mul_le_mul_of_nonneg_right (hμ1 i t) (hu i t)
              _ = u i t := one_mul _
  refine ⟨?_, ?_⟩
  · calc
      (∑ z : Z, μ z * W z)
        ≤ ∑ z : Z, μ z * (∑ i : ι, u i (proj i z)) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hcover z) (hμ0 z)
      _ ≤ ∑ i : ι, ∑ t : T, u i t := hpack
  · calc
      (∑ z : Z, μ z * ((∑ i : ι, u i (proj i z)) / ∑ i : ι, ∑ t : T, u i t))
        = (∑ z : Z, μ z * (∑ i : ι, u i (proj i z))) / ∑ i : ι, ∑ t : T, u i t := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun z _ => (mul_div_assoc _ _ _).symm
      _ ≤ 1 := (div_le_one hΓ).mpr hpack

end ShorResearch.UniversalConstantDegreeSosBarrier

open ShorResearch.UniversalConstantDegreeSosBarrier

#print axioms parity_orthog_proper_subset
#print axioms parity_annihilates_low_degree_walsh
#print axioms parity_annihilates_low_degree_poly
#print axioms golomb_register_tail_identity
#print axioms golomb_product_expansion
#print axioms golomb_sum_gap_positive
#print axioms golomb_linear_semiprime_gap
#print axioms degree_six_golomb_exponents_distinct
#print axioms h4b_walsh_orbit_structure
#print axioms h4b_walsh_orthogonal_all_quadratics
#print axioms short_ray_gram_le_diag
#print axioms primitive_height_degree_le
#print axioms short_ray_gram_le_divisor_diag
#print axioms axis_cover_weighted_am_gm_duality
#print axioms axis_packing_le_cover_capacity
