import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.AdjoinRoot
import ShorResearch.Common

namespace ShorResearch.MatrixSubstitution

open Polynomial Matrix

/-!
Formalization of the matrix-substitution obstruction from
`rough_factored_bases.py` (lines 54–60):

Suppose one tries to evaluate a cyclic quotient algebra `K[X] / (X^N - 1)` over
a finite field `K` of cardinality `Q` (with `(N : K) ≠ 0`, e.g. `char K = p > N`)
by substituting a `D × D` matrix `A` satisfying `A^N = 1`.
Let `L = lcm(1, ..., D)` and `h = gcd(N, Q^L - 1)`.
Then every eigenvalue of `A` lies in an extension of degree `≤ D`, hence has
order dividing `h`; separability of `X^N - 1` forces `A^h = 1`.
In particular, whenever `gcd(N, Q^L - 1) = 1`, the only allowed matrix is `A = 1`.
-/

private theorem natDegree_pos_of_irred {K : Type*} [Field K] {f : K[X]} (hf : Irreducible f) :
    0 < f.natDegree := by
  by_contra! h
  have h0 : f.natDegree = 0 := by omega
  have heq := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hc0 : f.coeff 0 ≠ 0 := fun hc => hf.ne_zero (by simpa [hc] using heq)
  exact hf.not_isUnit (heq ▸ Polynomial.isUnit_C.mpr hc0.isUnit)

/-- In any Euclidean domain / field polynomial ring, if a squarefree polynomial
`u` has every irreducible divisor dividing `g`, then `u ∣ g`. -/
private theorem dvd_of_squarefree_of_forall_irreducible_dvd {K : Type*} [Field K]
    {u g : K[X]} (hsq : Squarefree u) (h : ∀ f : K[X], Irreducible f → f ∣ u → f ∣ g) :
    u ∣ g := by
  induction hn : u.natDegree using Nat.strong_induction_on generalizing u with
  | h deg ih =>
    by_cases hu : IsUnit u
    · exact hu.dvd
    · have hu0 : u ≠ 0 := hsq.ne_zero
      obtain ⟨f, hfirr, hfu⟩ := WfDvdMonoid.exists_irreducible_factor hu hu0
      obtain ⟨v, rfl⟩ := hfu
      have hfg : f ∣ g := h f hfirr (dvd_mul_right f v)
      have hv_sq : Squarefree v := hsq.of_mul_right
      have hcop : IsCoprime f v := by
        apply EuclideanDomain.isCoprime_of_dvd
        · exact fun ⟨h0, _⟩ => hfirr.ne_zero h0
        · intro d hd_not_unit _ hdf hdv
          obtain ⟨q, hq⟩ := hdf
          rcases hfirr.isUnit_or_isUnit hq with hu_d | hu_q
          · exact absurd hu_d hd_not_unit
          · obtain ⟨u_q, hu_q'⟩ := hu_q
            have hfd : f ∣ d := ⟨(u_q⁻¹ : K[X]ˣ), by
              rw [hq, ← hu_q', mul_assoc, Units.mul_inv, mul_one]⟩
            have hfv : f ∣ v := hfd.trans hdv
            exact hfirr.not_isUnit (hsq f (mul_dvd_mul_left f hfv))
      have hfdeg : 0 < f.natDegree := natDegree_pos_of_irred hfirr
      have hv0 : v ≠ 0 := hv_sq.ne_zero
      have hvdeg : v.natDegree < deg := by
        rw [← hn, Polynomial.natDegree_mul hfirr.ne_zero hv0]
        omega
      have hvg : v ∣ g := ih v.natDegree hvdeg hv_sq
        (fun q hq hqv => h q hq (hqv.trans (dvd_mul_left v f))) rfl
      exact hcop.mul_dvd hfg hvg

/-- Every irreducible divisor `f` of `X^N - 1` over a finite field `K` of
cardinality `Q`, with `f.natDegree ∣ L`, divides `X^(gcd(N, Q^L - 1)) - 1`. -/
theorem irreducible_dvd_X_pow_gcd_sub_one {K : Type*} [Field K] [Fintype K]
    {N L : ℕ} {f : K[X]} (hN0 : N ≠ 0) (hf : Irreducible f) (hfN : f ∣ X ^ N - 1)
    (hL : f.natDegree ∣ L) :
    f ∣ X ^ (N.gcd (Fintype.card K ^ L - 1)) - 1 := by
  let _ : Fact (Irreducible f) := ⟨hf⟩
  let E := AdjoinRoot f
  let pb : PowerBasis K E := AdjoinRoot.powerBasis hf.ne_zero
  have _ : Module.Finite K E := pb.finite
  have _ : Finite E := Module.finite_of_finite K (M := E)
  let _ : Fintype E := Fintype.ofFinite E
  let α : E := AdjoinRoot.root f
  have hαN : α ^ N = 1 := by
    have h0 : AdjoinRoot.mk f (X ^ N - 1) = 0 := (AdjoinRoot.mk_eq_zero).mpr hfN
    simpa [α, sub_eq_zero] using h0
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hN0] at hαN
    exact zero_ne_one hαN
  have hcardE : Fintype.card E = Fintype.card K ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := K) (V := E), pb.finrank, AdjoinRoot.powerBasis_dim]
  have hα_field : α ^ (Fintype.card K ^ f.natDegree - 1) = 1 := by
    rw [← hcardE]
    exact FiniteField.pow_card_sub_one_eq_one α hα_ne
  have hdvd_exp : Fintype.card K ^ f.natDegree - 1 ∣ Fintype.card K ^ L - 1 := by
    obtain ⟨k, hk⟩ := hL
    have hsub : ((Fintype.card K : ℤ) ^ f.natDegree - 1) ∣ ((Fintype.card K : ℤ) ^ L - 1) := by
      simpa only [hk] using pow_sub_one_dvd_pow_sub_one (Fintype.card K : ℤ) (dvd_mul_right _ k)
    have hpos1 : 1 ≤ Fintype.card K ^ f.natDegree := Nat.one_le_pow _ _ Fintype.card_pos
    have hpos2 : 1 ≤ Fintype.card K ^ L := Nat.one_le_pow _ _ Fintype.card_pos
    exact_mod_cast (show ((Fintype.card K ^ f.natDegree - 1 : ℕ) : ℤ) ∣
        ((Fintype.card K ^ L - 1 : ℕ) : ℤ) by
      simpa [Nat.cast_sub hpos1, Nat.cast_sub hpos2] using hsub)
  have hαL : α ^ (Fintype.card K ^ L - 1) = 1 := by
    obtain ⟨t, ht⟩ := hdvd_exp
    rw [ht, pow_mul, hα_field, one_pow]
  have hα_gcd : α ^ (N.gcd (Fintype.card K ^ L - 1)) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hαN)
      (orderOf_dvd_iff_pow_eq_one.mpr hαL)
  rw [← AdjoinRoot.mk_eq_zero]
  simpa [α, sub_eq_zero] using hα_gcd

/-- Matrix-substitution obstruction (`rough_factored_bases.py`):
if `A` is a `D × D` matrix over a finite field `K` of cardinality `Q` with
`(N : K) ≠ 0` and `A^N = 1`, and `L` is divisible by every `1 ≤ d ≤ D`
(for example `L = lcm(1, ..., D)`), then `A^(gcd(N, Q^L - 1)) = 1`. -/
theorem matrix_pow_gcd_eq_one {K : Type*} [Field K] [Fintype K] {D N L : ℕ}
    (hN : (N : K) ≠ 0) (hL : ∀ d, 1 ≤ d → d ≤ D → d ∣ L)
    (A : Matrix (Fin D) (Fin D) K) (hAN : A ^ N = 1) :
    A ^ (N.gcd (Fintype.card K ^ L - 1)) = 1 := by
  have hmin_dvd_N : minpoly K A ∣ X ^ N - 1 := by
    apply minpoly.dvd K A
    simp [hAN]
  have hsep : (X ^ N - (1 : K[X])).Separable := by
    simpa only [map_one] using Polynomial.separable_X_pow_sub_C (1 : K) hN one_ne_zero
  have hmin_sq : Squarefree (minpoly K A) := hsep.squarefree.squarefree_of_dvd hmin_dvd_N
  have hmin_dvd_char : minpoly K A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
  have hmin_dvd_gcd : minpoly K A ∣ X ^ (N.gcd (Fintype.card K ^ L - 1)) - 1 := by
    apply dvd_of_squarefree_of_forall_irreducible_dvd hmin_sq
    intro f hf hfm
    have hfN : f ∣ X ^ N - 1 := hfm.trans hmin_dvd_N
    have hfC : f ∣ A.charpoly := hfm.trans hmin_dvd_char
    have hN0 : N ≠ 0 := fun hz => hN (by simp [hz])
    have hd_pos : 1 ≤ f.natDegree := natDegree_pos_of_irred hf
    have hd_le : f.natDegree ≤ D := by
      have hchar_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
      have hle := Polynomial.natDegree_le_of_dvd hfC hchar_ne
      simpa [Matrix.charpoly_natDegree_eq_dim] using hle
    exact irreducible_dvd_X_pow_gcd_sub_one hN0 hf hfN (hL f.natDegree hd_pos hd_le)
  have haeval : aeval A (X ^ (N.gcd (Fintype.card K ^ L - 1)) - (1 : K[X])) = 0 := by
    obtain ⟨q, hq⟩ := hmin_dvd_gcd
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  simpa [sub_eq_zero] using haeval

/-- In particular, if `gcd(N, Q^L - 1) = 1` where `L = lcm(1, ..., D)`, then
every `D × D` matrix `A` over `K` satisfying `A^N = 1` is the identity matrix. -/
theorem matrix_eq_one_of_coprime {K : Type*} [Field K] [Fintype K] {D N : ℕ}
    (hN : (N : K) ≠ 0)
    (hcop : N.Coprime (Fintype.card K ^ ((Finset.Icc 1 D).lcm id) - 1))
    (A : Matrix (Fin D) (Fin D) K) (hAN : A ^ N = 1) :
    A = 1 := by
  have hL : ∀ d, 1 ≤ d → d ≤ D → d ∣ (Finset.Icc 1 D).lcm id := by
    intro d h1 h2
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have h1 := matrix_pow_gcd_eq_one hN hL A hAN
  rw [hcop.gcd_eq_one, pow_one] at h1
  exact h1

#print axioms irreducible_dvd_X_pow_gcd_sub_one
#print axioms matrix_pow_gcd_eq_one
#print axioms matrix_eq_one_of_coprime

end ShorResearch.MatrixSubstitution
