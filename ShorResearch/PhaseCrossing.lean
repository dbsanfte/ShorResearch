import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

namespace ShorResearch

/-- A dyadic multiplier in the public window takes every allowed positive
phase into the quarter-to-half interval. The left phase inequality is strict. -/
theorem dyadic_phase_crossing {k b d : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hmin : 1/k ≤ d) (hmax : d ≤ 2*b/k) (hhalf : d ≤ 1/2) :
    ∃ j : ℕ, k/(8*b) ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ k ∧
      1/4 < (2:ℝ)^j*d ∧ (2:ℝ)^j*d ≤ 1/2 := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity : 0 < 1/k) hmin
  have xbig : 1 ≤ (1/2 : ℝ)/d := (le_div_iff₀ hd).2 (by simpa using hhalf)
  obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near xbig (by norm_num : (1:ℝ) < 2)
  have hu := (le_div_iff₀ hd).1 hlo
  have hl := (div_lt_iff₀ hd).1 hhi
  rw [pow_succ] at hl
  have hquarter : 1/4 < (2:ℝ)^j*d := by linarith
  have ht : 0 ≤ (2:ℝ)^j := by positivity
  refine ⟨j, ?_, ?_, hquarter, hu⟩
  · apply (div_le_iff₀ (by positivity : 0 < 8*b)).2
    have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hk).1 hmax) ht
    have h2 := mul_lt_mul_of_pos_right hquarter hk
    nlinarith only [h1, h2]
  · have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).1 hmin) ht
    have h2 := mul_le_mul_of_nonneg_right hu hk.le
    nlinarith only [h1, h2, hk]

#print axioms dyadic_phase_crossing

end ShorResearch
