import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Group.AddChar

open Matrix
open scoped ComplexOrder

namespace ShorResearch

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Rows of `E` are evaluations at primitive phases and columns label
the input polynomials. Weights need only be positive on these rows. -/
noncomputable def phaseGram (E : Matrix κ ι ℂ) (w : κ → ℝ) : Matrix ι ι ℂ :=
  Eᴴ * diagonal (fun k ↦ (w k : ℂ)) * E

theorem phaseGram_posSemidef [Finite ι] (E : Matrix κ ι ℂ) (w : κ → ℝ) (hw : ∀ k, 0 < w k) :
    (phaseGram E w).PosSemidef := by
  have hd : (diagonal (fun k ↦ (w k : ℂ))).PosDef :=
    .diagonal (fun k ↦ Complex.zero_lt_real.mpr (hw k))
  exact hd.posSemidef.conjTranspose_mul_mul_same E

variable [Fintype ι]

/-- A positive quadratic energy is lost precisely when all the evaluations vanish. -/
theorem phaseGram_energy_zero_iff (E : Matrix κ ι ℂ) (w : κ → ℝ) (hw : ∀ k, 0 < w k)
    (v : ι → ℂ) : star v ⬝ᵥ (phaseGram E w *ᵥ v) = 0 ↔ E *ᵥ v = 0 := by
  have hd : (diagonal (fun k ↦ (w k : ℂ))).PosDef :=
    .diagonal (fun k ↦ Complex.zero_lt_real.mpr (hw k))
  have hform : star v ⬝ᵥ (phaseGram E w *ᵥ v) =
      star (E *ᵥ v) ⬝ᵥ (diagonal (fun k ↦ (w k : ℂ)) *ᵥ (E *ᵥ v)) := by
    simp only [phaseGram, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  rw [hform]
  constructor
  · intro h
    by_contra hn
    exact (hd.dotProduct_mulVec_pos hn).ne' h
  · intro h
    simp [h]

theorem phaseGram_kernel_iff (E : Matrix κ ι ℂ) (w : κ → ℝ) (hw : ∀ k, 0 < w k)
    (v : ι → ℂ) : phaseGram E w *ᵥ v = 0 ↔ E *ᵥ v = 0 :=
  (phaseGram_posSemidef E w hw).dotProduct_mulVec_zero_iff.symm.trans
    (phaseGram_energy_zero_iff E w hw v)

/-- An exactly rational moment matrix therefore detects all rational
relations among the complex evaluation columns. -/
theorem phaseGram_rational_kernel_iff (G : Matrix ι ι ℚ) (E : Matrix κ ι ℂ)
    (w : κ → ℝ) (hw : ∀ k, 0 < w k) (hG : G.map (Rat.castHom ℂ) = phaseGram E w)
    (v : ι → ℚ) :
    G *ᵥ v = 0 ↔ E *ᵥ ((Rat.castHom ℂ) ∘ v) = 0 := by
  rw [← phaseGram_kernel_iff E w hw, ← hG]
  constructor
  · intro h
    funext i
    rw [← RingHom.map_mulVec, h]
    simp
  · intro h
    funext i
    apply (Rat.castHom ℂ).injective
    rw [RingHom.map_mulVec, h]
    simp

/-- Fourier expansion of the unnormalized local mask on a finite additive
group. For a circle-valued character the factor is one minus its real part. -/
theorem cosineMask_moment {A : Type*} [AddCommGroup A] [Fintype A]
    (χ ψ : AddChar A ℂ) :
    ∑ x, (1 - (χ x + χ (-x))/2) * ψ x =
      (∑ x, ψ x) - (∑ x, (ψ+χ) x)/2 - (∑ x, (ψ-χ) x)/2 := by
  have expand (x : A) : (1 - (χ x + χ (-x))/2) * ψ x =
      ψ x - (ψ+χ) x/2 - (ψ-χ) x/2 := by
    rw [AddChar.add_apply, AddChar.sub_apply]
    ring
  simp only [expand, Finset.sum_sub_distrib, Finset.sum_div]

/-- The only possible nonzero Fourier modes of the local mask are the
trivial character and the two signed mask frequencies. -/
theorem cosineMask_moment_vanishes {A : Type*} [AddCommGroup A] [Fintype A]
    (χ ψ : AddChar A ℂ) (h₀ : ψ ≠ 0) (h₁ : ψ ≠ -χ) (h₂ : ψ ≠ χ) :
    ∑ x, (1 - (χ x + χ (-x))/2) * ψ x = 0 := by
  have hplus : ψ+χ ≠ 0 := by
    intro he
    apply h₁
    calc
      ψ = ψ + χ - χ := by simp
      _ = -χ := by rw [he]; simp
  rw [cosineMask_moment, AddChar.sum_eq_zero_iff_ne_zero.mpr h₀,
    AddChar.sum_eq_zero_iff_ne_zero.mpr hplus,
    AddChar.sum_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr h₂)]
  simp

/-- A nontrivial mask has average one for the uniform counting measure. -/
theorem cosineMask_mass {A : Type*} [AddCommGroup A] [Fintype A]
    (χ : AddChar A ℂ) (hχ : χ ≠ 0) :
    ∑ x, (1 - (χ x + χ (-x))/2) = (Fintype.card A : ℂ) := by
  have h := cosineMask_moment χ 0
  rw [zero_add, zero_sub, AddChar.sum_eq_zero_iff_ne_zero.mpr hχ,
    AddChar.sum_eq_zero_iff_ne_zero.mpr (neg_ne_zero.mpr hχ)] at h
  simpa using h

#print axioms phaseGram_rational_kernel_iff
#print axioms cosineMask_moment_vanishes

end ShorResearch
