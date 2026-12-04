import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic

namespace ShorResearch.Polarization

variable {K : Type*} [Field K]

/-- The return coefficient of the squared twisted cyclic inverse. -/
def coefficient (r : ℕ) (w : K) : K :=
  (1 + ((r : K) - 1)*w)/(1-w)^2

/-- The coefficient of the corresponding first inverse. -/
def simple (w : K) : K := 1/(1-w)

/-- The zero-displacement convolution of two length-r geometric vectors
has one product equal to 1 and exactly r-1 products equal to t^r. -/
theorem folded_square_numerator (n : ℕ) (t : K) :
    (∑ i ∈ Finset.range (n+1), t^i * t^(((n+1)-i) % (n+1))) =
       1 + (n : K)*t^(n+1) := by
  rw [Finset.sum_range_succ']
  have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
      t^(i+1) * t^(((n+1)-(i+1)) % (n+1)) = t^(n+1) := by
    have : i < n := Finset.mem_range.mp hi
    rw [Nat.mod_eq_of_lt (by omega), ← pow_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm]
  simp [add_comm]

/-- Conjugation cancels the characteristic-field copy of the orbit length. -/
theorem coefficient_difference (σ : K →+* K) (r : ℕ) {w : K}
    (hw : w ≠ 0) (hn : w ≠ 1) (hσ : σ w = w⁻¹) :
    coefficient r w - σ (coefficient r w) = 2*simple w - 1 := by
  have h₁ : 1-w ≠ 0 := sub_ne_zero.mpr hn.symm
  have h₂ : 1-w⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hn).symm
  simp only [coefficient, simple, map_div₀, map_add, map_one, map_mul, map_sub,
    map_natCast, map_pow, hσ]
  field_simp [hw, h₁, h₂]
  ring

theorem simple_square_sub {w : K} (hn : w ≠ 1) :
    simple w ^ 2 - simple w = w/(1-w)^2 := by
  unfold simple
  field_simp [sub_ne_zero.mpr hn.symm]
  ring

theorem coefficient_sub_simple (r : ℕ) {w : K} (hn : w ≠ 1) :
    coefficient r w - simple w = (r : K)*(simple w ^ 2 - simple w) := by
  rw [simple_square_sub hn]
  unfold coefficient simple
  field_simp [sub_ne_zero.mpr hn.symm]
  ring

/-- From just v and its conjugate, recover the image of the integer orbit
length. The second division is certified nonzero even when r=0 in K. -/
theorem recover_from_one_coefficient (σ : K →+* K) (r : ℕ) {w : K}
    (hw : w ≠ 0) (hn : w ≠ 1) (hσ : σ w = w⁻¹) (h₂ : (2 : K) ≠ 0) :
    let v := coefficient r w
    let u := (v - σ v + 1)/2
    (v-u)/(u^2-u) = (r : K) := by
  dsimp only
  have hu : (coefficient r w - σ (coefficient r w) + 1)/2 = simple w := by
    rw [coefficient_difference σ r hw hn hσ]
    field_simp
    ring
  rw [hu, coefficient_sub_simple r hn]
  exact mul_div_cancel_right₀ _ (by
    rw [simple_square_sub hn]
    exact div_ne_zero hw (pow_ne_zero _ (sub_ne_zero.mpr hn.symm)))

/-- A norm-one parameter t supplies the required conjugation of w=t^r. -/
theorem norm_one_power (p r : ℕ) {t : K} (h : t^(p+1) = 1) :
    (t^r)^p = (t^r)⁻¹ := by
  have hr : (t^r)^p * t^r = 1 := calc
    _ = (t^(p+1))^r := by rw [← pow_succ, ← pow_mul, Nat.mul_comm r, pow_mul]
    _ = 1 := by rw [h, one_pow]
  exact eq_inv_of_mul_eq_one_left hr

/-- In characteristic p the conjugate needed by the decoder is simply v^p. -/
theorem recover_with_frobenius (p r : ℕ) [ExpChar K p] {t : K}
    (h : t^(p+1) = 1) (ht : t^r ≠ 0) (hn : t^r ≠ 1) (h₂ : (2 : K) ≠ 0) :
    let v := coefficient r (t^r)
    let u := (v-v^p+1)/2
    (v-u)/(u^2-u) = (r : K) :=
  recover_from_one_coefficient (frobenius K p) r ht hn (norm_one_power p r h) h₂

#print axioms recover_with_frobenius

end ShorResearch.Polarization
