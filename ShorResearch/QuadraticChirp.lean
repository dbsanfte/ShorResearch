import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic

namespace ShorResearch

open Finset

variable {A K : Type*} [CommRing A] [Fintype A] [CommRing K]

/-- The unnormalized Fourier amplitude for a complete quadratic phase. -/
def quadraticChirp (ψ : AddChar A K) (a b : A) : K := ∑ x : A, ψ (a*x^2+b*x)

/-- Translation of a quadratic sum shifts its linear coefficient. -/
theorem quadraticChirp_translate (ψ : AddChar A K) (a b t : A) :
    quadraticChirp ψ a b = ψ (a*t^2+b*t) * quadraticChirp ψ a (b+2*a*t) := by
  unfold quadraticChirp
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight t) _ _ fun x ↦ ?_
  simp only [Equiv.subRight_apply, ← ψ.map_add_eq_mul]
  congr 1
  ring

/-- A solvable shift completes the square over any finite commutative ring,
including rings of even characteristic and dyadic residue rings. -/
theorem quadraticChirp_complete (ψ : AddChar A K) (a b t : A) (ht : 2*a*t = b) :
    quadraticChirp ψ a b = ψ (-(a*t^2)) * quadraticChirp ψ a 0 := by
  have h := quadraticChirp_translate ψ a b (-t)
  have h₁ : b + 2*a*(-t) = 0 := by rw [← ht]; ring
  have h₂ : a*(-t)^2+b*(-t) = -(a*t^2) := by rw [← ht]; ring
  rw [h₁, h₂] at h
  exact h

/-- A translation with a nontrivial constant phase forces the amplitude to vanish. -/
theorem quadraticChirp_vanish [IsDomain K] (ψ : AddChar A K) (a b t : A)
    (ht : 2*a*t = 0) (hphase : ψ (a*t^2+b*t) ≠ 1) : quadraticChirp ψ a b = 0 := by
  have h := quadraticChirp_translate ψ a b t
  rw [ht, add_zero] at h
  have hz : (ψ (a*t^2+b*t)-1) * quadraticChirp ψ a b = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hphase)

/-- Complete character orthogonality converts the squared amplitude to a sum
over the kernel of the polar form. With a complex unitary character the second
factor on the left is the conjugate of the first. No inverse of `2*a` is used. -/
theorem quadraticChirp_product [DecidableEq A] [IsDomain K] (ψ : AddChar A K) (a b : A)
    (hψ : ψ.IsPrimitive) :
    quadraticChirp ψ a b * quadraticChirp ψ (-a) (-b) =
      (Fintype.card A : K) * ∑ t : A, if 2*a*t = 0 then ψ (a*t^2+b*t) else 0 := by
  classical
  have orth (c : A) : (∑ y : A, ψ (c*y)) = if c = 0 then (Fintype.card A : K) else 0 := by
    by_cases hc : c = 0
    · simp [hc]
    · simpa [hc, mul_comm c] using AddChar.sum_mulShift c hψ
  have shift (y : A) : quadraticChirp ψ a b * ψ ((-a)*y^2+(-b)*y) =
      ∑ t : A, ψ (a*t^2+b*t) * ψ ((2*a*t)*y) := by
    unfold quadraticChirp
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
    simp only [Equiv.subRight_apply, ← ψ.map_add_eq_mul]
    congr 1
    ring
  change quadraticChirp ψ a b * (∑ y : A, ψ ((-a)*y^2+(-b)*y)) = _
  rw [Finset.mul_sum]
  simp only [shift]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, orth]
  split_ifs <;> simp [mul_comm]

/-- On the supported bins the unnormalized squared amplitude equals the
group size times the kernel size. Any violation of the kernel condition
is covered by `quadraticChirp_vanish`. -/
theorem quadraticChirp_product_of_kernel [DecidableEq A] [IsDomain K] (ψ : AddChar A K)
    (a b : A) (hψ : ψ.IsPrimitive)
    (hker : ∀ t : A, 2*a*t = 0 → ψ (a*t^2+b*t) = 1) :
    quadraticChirp ψ a b * quadraticChirp ψ (-a) (-b) =
      (Fintype.card A : K) * ((Finset.univ.filter fun t : A => 2*a*t = 0).card : K) := by
  classical
  rw [quadraticChirp_product ψ a b hψ]
  congr 1
  calc
    _ = ∑ t ∈ Finset.univ.filter (fun t : A => 2*a*t = 0), (1 : K) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : 2*a*t = 0 <;> simp [h, hker t]
    _ = _ := by simp

/-- In a cyclic modulus `d*t`, the phase restricted to multiples of a kernel
generator `t` is trivial exactly when a single scalar residue vanishes mod `d`.
In particular one can take `d=gcd(2a,Q)`, `t=Q/d` and `b=B-k` for bin `k`. -/
theorem chirp_kernel_residue (a b d t : ℤ) (ht : t ≠ 0) (hker : d*t ∣ 2*a*t) :
    (∀ j : ℤ, d*t ∣ a*(j*t)^2+b*(j*t)) ↔ d ∣ a*t+b := by
  constructor
  · intro h
    have h₁ : d*t ∣ (a*t+b)*t := by
      convert h 1 using 1
      ring
    exact (mul_dvd_mul_iff_right ht).mp h₁
  · rintro ⟨v, hv⟩ j
    obtain ⟨k, hk⟩ := hker
    obtain ⟨u, hu⟩ := j.even_mul_pred_self
    refine ⟨j*v+t*k*u, ?_⟩
    calc
      a*(j*t)^2+b*(j*t) = j*((a*t+b)*t)+(a*t^2)*(j*(j-1)) := by ring
      _ = j*((d*v)*t)+(a*t^2)*(u+u) := by rw [hv, hu]
      _ = j*((d*v)*t)+(2*a*t)*t*u := by ring
      _ = (d*t)*(j*v+t*k*u) := by rw [hk]; ring

/-- A short dual-lattice witness becomes a congruence in the public curvature
`c` when `A` is its negative inverse. The proof keeps the sign of the residual. -/
theorem chirp_resonance_congruence (Q k A R h w c : ℤ)
    (hw : Q*k-2*A*R^2*h = w) (hinv : Q ∣ c*A+1) : Q ∣ 2*R^2*h-c*w := by
  obtain ⟨u, hu⟩ := hinv
  refine ⟨2*R^2*h*u-c*k, ?_⟩
  calc
    2*R^2*h-c*w = (c*A+1)*(2*R^2*h)-Q*(c*k) := by rw [← hw]; ring
    _ = Q*(2*R^2*h*u-c*k) := by rw [hu]; ring

/-- The progression spacing gives `r=2R` in the even case and `r=R` in the
odd case. Both yield a full order multiple and a doubled square multiple. -/
theorem chirp_resonance_order_divides (r R h : ℤ) (hR : r = 2*R ∨ r = R) :
    r ∣ 2*R^2*h ∧ r^2 ∣ 2*(2*R^2*h) := by
  rcases hR with hr | hr <;> subst r
  · exact ⟨⟨R*h, by ring⟩, ⟨h, by ring⟩⟩
  · exact ⟨⟨2*R*h, by ring⟩, ⟨4*h, by ring⟩⟩

/-- The resulting signed public rectangle candidate is nonzero, returns at
the original order and inherits the stronger divisibility by its square. -/
theorem chirp_rectangle_certificate (Q k A r R h w c : ℤ)
    (hw : Q*k-2*A*R^2*h = w) (hinv : Q ∣ c*A+1) (hr : r = 2*R ∨ r = R)
    (hR : R ≠ 0) (hh : h ≠ 0) : ∃ v : ℤ,
      v*Q+c*w = 2*R^2*h ∧ v*Q+c*w ≠ 0 ∧ r ∣ v*Q+c*w ∧ r^2 ∣ 2*(v*Q+c*w) := by
  obtain ⟨v, hv⟩ := chirp_resonance_congruence Q k A R h w c hw hinv
  have he : v*Q+c*w = 2*R^2*h := by linarith only [hv, mul_comm v Q]
  refine ⟨v, he, ?_⟩
  rw [he]
  exact ⟨mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hR)) hh,
    chirp_resonance_order_divides r R h hr⟩

#print axioms quadraticChirp_complete
#print axioms quadraticChirp_vanish
#print axioms quadraticChirp_product
#print axioms quadraticChirp_product_of_kernel
#print axioms chirp_kernel_residue
#print axioms chirp_resonance_congruence
#print axioms chirp_resonance_order_divides
#print axioms chirp_rectangle_certificate

end ShorResearch
