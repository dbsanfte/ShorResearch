import ShorResearch.ApproximateDequantBarriers
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Reciprocity and classical collapse barriers

Higher Bernoulli correlations use the nonzero residues. The sawtooth takes
value zero at each integer, including endpoints of translated residue grids.
-/

namespace ShorResearch.ReciprocityAndCollapseBarriers

open Finset

/-- Rational Bernoulli polynomials in the five degrees used by the correlations.
The value in the other degrees is zero. -/
def bernPoly : ℕ → ℚ → ℚ
  | 1, x => x - 1 / 2
  | 2, x => x ^ 2 - x + 1 / 6
  | 3, x => x ^ 3 - 3 / 2 * x ^ 2 + x / 2
  | 5, x => x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - x / 6
  | 7, x => x ^ 7 - 7 / 2 * x ^ 6 + 7 / 2 * x ^ 5 - 7 / 6 * x ^ 3 + x / 6
  | _, _ => 0

/-- The higher Dedekind sum on the canonical representatives from one to `N - 1`. -/
def higherDedekind (r s N : ℕ) (u : (ZMod N)ˣ) : ℚ :=
  ∑ k ∈ Ico 1 N, bernPoly r (k / (N : ℚ)) *
    bernPoly s (((u.val.val * k % N : ℕ) : ℚ) / N)

/-! ## Integral Bernoulli congruences -/

private theorem range_as_residues {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) : ∑ k ∈ range N, f k = ∑ x, f x := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_congr
    intro i
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem permute_nonzero {N : ℕ} [NeZero N] {M : Type*} [AddCommGroup M]
    (u : (ZMod N)ˣ) (f : ℕ → M) :
    ∑ k ∈ Ico 1 N, f (u.val.val * k % N) = ∑ k ∈ Ico 1 N, f k := by
  have h (k : ℕ) (hk : k < N) : (u.val * (k : ZMod N)).val = u.val.val * k % N := by
    rw [ZMod.val_mul, ZMod.val_natCast_of_lt hk]
  have full : ∑ k ∈ range N, f (u.val.val * k % N) = ∑ k ∈ range N, f k := by
    calc
      _ = ∑ k ∈ range N, f ((u.val * (k : ZMod N)).val) :=
        sum_congr rfl fun k hk => congrArg f (h k (mem_range.mp hk)).symm
      _ = ∑ x : ZMod N, f ((u.val * x).val) := range_as_residues (fun x : ZMod N => f (u.val * x).val)
      _ = ∑ x : ZMod N, f x.val := Equiv.sum_comp u.mulLeft (fun x => f x.val)
      _ = ∑ k ∈ range N, f (k : ZMod N).val := (range_as_residues (fun x : ZMod N => f x.val)).symm
      _ = _ := sum_congr rfl fun k hk => congrArg f (ZMod.val_natCast_of_lt (mem_range.mp hk))
  simp only [sum_Ico_eq_sub _ (NeZero.pos N), sum_range_one, mul_zero, Nat.zero_mod, full]

private theorem telescopes {N : ℕ} (hN : 0 < N) {M : Type*} [AddCommGroup M] (G : ℕ → M) :
    ∑ k ∈ Ico 1 N, (G (k+1) - G k) = G N - G 1 := by
  rw [sum_Ico_eq_sub _ hN, sum_range_sub, sum_range_one]
  simp only [zero_add]
  abel

private theorem reflected_sum {N : ℕ} {M : Type*} [AddCommGroup M] (f : ℕ → M) :
    ∑ k ∈ Ico 1 N, (f k - f (N-k)) = 0 := by
  have h : ∑ k ∈ Ico 1 N, f (N-k) = ∑ k ∈ Ico 1 N, f k := by
    simpa using sum_Ico_reflect f 1 (show N ≤ N + 1 by omega)
  rw [sum_sub_distrib, h, sub_self]

-- In the ring modulo N², G telescopes the two pure power sums. The reflected
-- difference F(k) - F(N-k) absorbs the terms one degree below the leading term.
-- Coprimality then cancels the multiplier before the integer is reduced modulo N.
private theorem dedekind_certificate {N r s : ℕ} (hN : 1 < N) (u : (ZMod N)ˣ)
    (C b : ℤ) (A : ℤ → ℤ → ℤ → ℤ) (G : ZMod (N^2) → ZMod (N^2))
    (L : ZMod (N^2)) (F : ZMod (N^2) → ZMod (N^2))
    (clearDen : ∀ (x t : ℕ), (A N x t : ℚ) = C * (N : ℚ)^(r+s) *
      (bernPoly r (x / (N : ℚ)) * bernPoly s (t / (N : ℚ))))
    (endpoint : G N - G 1 = (b : ZMod (N^2)) * (N : ZMod (N^2)))
    (point : ∀ (k t : ℕ), t = u.val.val*k % N →
      (u.val.val : ZMod (N^2))^r * (A N k t : ZMod (N^2)) =
        (r : ZMod (N^2)) * (u.val.val : ZMod (N^2))^(r+s) * (G (k+1) - G k) +
        (s : ZMod (N^2)) * (G (t+1) - G t) + L * (F k - F ((N : ZMod (N^2))-(k : ZMod (N^2))))) (hm : 0 < r+s) :
    ∃ z : ℤ, (z : ℚ) = C * (N : ℚ)^(r+s-1) * higherDedekind r s N u ∧
      (z : ZMod N) = (b : ZMod N) * ((r : ZMod N) * (u : ZMod N)^s + (s : ZMod N) * (↑u⁻¹ : ZMod N)^r) := by
  let : NeZero N := ⟨by omega⟩
  let a := u.val.val
  let T (k : ℕ) := a*k % N
  let S := ∑ k ∈ Ico 1 N, A N k (T k)
  have sumQ : (S : ℚ) = C * (N : ℚ)^(r+s) * higherDedekind r s N u := by
    simp only [S, Int.cast_sum, clearDen, higherDedekind, mul_sum, T, a]
  have tot (g : ZMod (N^2) → ZMod (N^2)) :
      ∑ k ∈ Ico 1 N, (g (k+1) - g k) = g N - g 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using telescopes (N := N) (by omega) (fun k => g k)
  have perm : ∑ k ∈ Ico 1 N, (G (T k + 1) - G (T k)) = G N - G 1 := by
    exact (permute_nonzero u (fun k => G (k+1) - G k)).trans (tot G)
  have reflSum : ∑ k ∈ Ico 1 N, (F k - F ((N : ZMod (N^2))-k)) = 0 := by
    convert! reflected_sum (N := N) (fun (k : ℕ) => F k) using 1
    apply sum_congr rfl
    intro k hk
    rw [Nat.cast_sub (mem_Ico.mp hk).2.le]
  have hR : (a : ZMod (N^2)) ^ r * (S : ZMod (N^2)) =
      (N : ZMod (N^2)) * ((b : ZMod (N^2)) * ((r : ZMod (N^2)) * (a : ZMod (N^2))^(r+s) + s)) := by
    simp only [S, Int.cast_sum, mul_sum]
    rw [sum_congr rfl (fun k _ => point k (T k) rfl)]
    simp only [sum_add_distrib, ← mul_sum, tot, perm, reflSum, endpoint]
    dsimp only [a]
    ring
  let K : ℤ := b * (r * (a : ℤ)^(r+s) + s)
  have hd : ((N : ℤ)^2) ∣ (N : ℤ)*K - (a : ℤ)^r*S := by
    have he : (((a : ℤ)^r*S : ℤ) : ZMod (N^2)) = (((N : ℤ)*K : ℤ) : ZMod (N^2)) := by
      push_cast [K]
      exact hR
    simpa only [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he
  obtain ⟨d, hd⟩ := hd
  have hmul : (a : ℤ)^r * S = N * (K - N*d) := by linarith only [hd]
  have hcop := (ZMod.val_coe_unit_coprime u).symm.isCoprime.pow_right (n := r)
  obtain ⟨z, hz⟩ := hcop.dvd_of_dvd_mul_left ⟨_, hmul⟩
  refine ⟨z, ?_, ?_⟩
  · rw [hz, Int.cast_mul, Int.cast_natCast] at sumQ
    rw [show r+s = (r+s-1)+1 by omega, pow_succ] at sumQ
    exact mul_left_cancel₀ (by positivity : (N : ℚ) ≠ 0) (sumQ.trans (by ring))
  · rw [hz] at hmul
    have he : (a : ℤ)^r * z = K - N*d :=
      mul_left_cancel₀ (by positivity : (N : ℤ) ≠ 0) (by linear_combination hmul)
    have he' := congrArg (Int.castRingHom (ZMod N)) he
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_natCast, K,
      Int.cast_sub, Int.cast_add, ZMod.natCast_self, zero_mul, sub_zero, a,
      ZMod.natCast_zmod_val] at he'
    calc
      (z : ZMod N) = (↑u⁻¹ : ZMod N)^r * ((u : ZMod N)^r * z) := by
        simp [← mul_assoc, ← mul_pow]
      _ = _ := by
        rw [he', pow_add]
        have cancel : (↑u⁻¹ : ZMod N)^r * (u : ZMod N)^r = 1 := by
          simp [← mul_pow]
        linear_combination (b : ZMod N) * (r : ZMod N) * (u : ZMod N)^s * cancel

private theorem modulus_nil {N : ℕ} (k : ℕ) (hk : 2 ≤ k) : (N : ZMod (N^2))^k = 0 := by
  rw [← Nat.cast_pow]
  exact (ZMod.natCast_eq_zero_iff ..).mpr (pow_dvd_pow N hk)

private theorem remainder_lift (N a k : ℕ) :
    ((a*k % N : ℕ) : ZMod (N^2)) = (a : ZMod (N^2))*k - (N : ZMod (N^2))*(a*k/N : ℕ) := by
  have h := congrArg (fun n : ℕ => (n : ZMod (N^2))) (Nat.mod_add_div (a*k) N)
  push_cast at h
  linear_combination h

-- Terms of order two and higher disappear in the modulus-square ring.
local macro "reduce_mod_square" : tactic => `(tactic| (
  ring_nf
  simp (disch := decide) only [modulus_nil, zero_mul, mul_zero, add_zero, zero_add]
  <;> ring))

/-- The integral cubic Apostol sum and its exact residue. -/
theorem dedekind_s3_congruence {N : ℕ} (hN : 1 < N) (u : (ZMod N)ˣ) :
    ∃ z : ℤ, (z : ℚ) = 120 * (N : ℚ)^3 * higherDedekind 1 3 N u ∧
      (z : ZMod N) = -((u : ZMod N)^3 + 3 * (↑u⁻¹ : ZMod N)) := by
  let G (x : ZMod (N^2)) := 6*x^5 - 15*x^4 + 10*x^3 - x
  have step (x : ZMod (N^2)) : G (x+1) - G x = 30*x^4 := by unfold G; ring
  have result := dedekind_certificate (r := 1) (s := 3) hN u 120 (-1)
    (fun n x t => 30*(2*x-n)*
      (2*t^3-3*n*t^2+n^2*t)) G
    (-30*((u.val.val : ZMod (N^2))^4 + 3*(u.val.val : ZMod (N^2))^3))
    (fun x => (N : ZMod (N^2))*x^3) (by
      intro x t
      push_cast
      norm_num [bernPoly]
      field_simp
      ring) (by
      unfold G
      push_cast
      reduce_mod_square) (by
      intro k t ht
      simp only [step]
      push_cast
      rw [show (t : ZMod (N^2)) = _ from congrArg (fun i : ℕ => (i : ZMod (N^2))) ht,
        remainder_lift]
      reduce_mod_square) (by decide)
  obtain ⟨z, hz, he⟩ := result
  refine ⟨z, by simpa using hz, ?_⟩
  rw [he]
  push_cast
  ring

/-- The integral quintic Apostol sum and its exact residue. -/
theorem dedekind_s5_congruence {N : ℕ} (hN : 1 < N) (u : (ZMod N)ˣ) :
    ∃ z : ℤ, (z : ℚ) = 252 * (N : ℚ)^5 * higherDedekind 1 5 N u ∧
      (z : ZMod N) = (u : ZMod N)^5 + 5 * (↑u⁻¹ : ZMod N) := by
  let G (x : ZMod (N^2)) := 6*x^7-21*x^6+21*x^5-7*x^3+x
  have step (x : ZMod (N^2)) : G (x+1) - G x = 42*x^6 := by unfold G; ring
  have result := dedekind_certificate (r := 1) (s := 5) hN u 252 (1)
    (fun n x t => 21*(2*x-n)*
      (6*t^5-15*n*t^4+10*n^2*t^3-n^4*t)) G
    (-63*((u.val.val : ZMod (N^2))^6 + 5*(u.val.val : ZMod (N^2))^5))
    (fun x => (N : ZMod (N^2))*x^5) (by
      intro x t
      push_cast
      norm_num [bernPoly]
      field_simp
      ring) (by
      unfold G
      push_cast
      reduce_mod_square) (by
      intro k t ht
      simp only [step]
      push_cast
      rw [show (t : ZMod (N^2)) = _ from congrArg (fun i : ℕ => (i : ZMod (N^2))) ht,
        remainder_lift]
      reduce_mod_square) (by decide)
  obtain ⟨z, hz, he⟩ := result
  refine ⟨z, by simpa using hz, ?_⟩
  rw [he]
  push_cast
  ring

/-- The integral symmetric quadratic sum with the zero endpoint omitted. -/
theorem dedekind_S22_congruence {N : ℕ} (hN : 1 < N) (u : (ZMod N)ˣ) :
    ∃ z : ℤ, (z : ℚ) = 360 * (N : ℚ)^3 * higherDedekind 2 2 N u ∧
      (z : ZMod N) = -6 * ((u : ZMod N)^2 + (↑u⁻¹ : ZMod N)^2) := by
  let G (x : ZMod (N^2)) := 3*(6*x^5-15*x^4+10*x^3-x)
  have step (x : ZMod (N^2)) : G (x+1) - G x = 90*x^4 := by unfold G; ring
  have result := dedekind_certificate (r := 2) (s := 2) hN u 360 (-3)
    (fun n x t => 10*(6*x^2-6*n*x+n^2)*
      (6*t^2-6*n*t+n^2)) G
    (-90*(2*(u.val.val : ZMod (N^2))^4 + 2*(u.val.val : ZMod (N^2))^3))
    (fun x => (N : ZMod (N^2))*x^3) (by
      intro x t
      push_cast
      norm_num [bernPoly]
      field_simp
      ring) (by
      unfold G
      push_cast
      reduce_mod_square) (by
      intro k t ht
      simp only [step]
      push_cast
      rw [show (t : ZMod (N^2)) = _ from congrArg (fun i : ℕ => (i : ZMod (N^2))) ht,
        remainder_lift]
      reduce_mod_square) (by decide)
  obtain ⟨z, hz, he⟩ := result
  refine ⟨z, by simpa using hz, ?_⟩
  rw [he]
  push_cast
  ring

/-- The integral symmetric cubic sum and its exact residue. -/
theorem dedekind_S33_congruence {N : ℕ} (hN : 1 < N) (u : (ZMod N)ˣ) :
    ∃ z : ℤ, (z : ℚ) = 252 * (N : ℚ)^5 * higherDedekind 3 3 N u ∧
      (z : ZMod N) = 3 * ((u : ZMod N)^3 + (↑u⁻¹ : ZMod N)^3) := by
  let G (x : ZMod (N^2)) := 6*x^7-21*x^6+21*x^5-7*x^3+x
  have step (x : ZMod (N^2)) : G (x+1) - G x = 42*x^6 := by unfold G; ring
  have result := dedekind_certificate (r := 3) (s := 3) hN u 252 (1)
    (fun n x t => 63*(2*x^3-3*n*x^2+n^2*x)*
      (2*t^3-3*n*t^2+n^2*t)) G
    (-63*(3*(u.val.val : ZMod (N^2))^6 + 3*(u.val.val : ZMod (N^2))^5))
    (fun x => (N : ZMod (N^2))*x^5) (by
      intro x t
      push_cast
      norm_num [bernPoly]
      field_simp
      ring) (by
      unfold G
      push_cast
      reduce_mod_square) (by
      intro k t ht
      simp only [step]
      push_cast
      rw [show (t : ZMod (N^2)) = _ from congrArg (fun i : ℕ => (i : ZMod (N^2))) ht,
        remainder_lift]
      reduce_mod_square) (by decide)
  obtain ⟨z, hz, he⟩ := result
  refine ⟨z, by simpa using hz, ?_⟩
  rw [he]
  push_cast
  ring

/-- The integral septic Apostol sum and its exact residue. -/
theorem dedekind_s7_congruence {N : ℕ} (hN : 1 < N) (u : (ZMod N)ˣ) :
    ∃ z : ℤ, (z : ℚ) = 720 * (N : ℚ)^7 * higherDedekind 1 7 N u ∧
      (z : ZMod N) = -3 * ((u : ZMod N)^7 + 7 * (↑u⁻¹ : ZMod N)) := by
  let G (x : ZMod (N^2)) := 10*x^9-45*x^8+60*x^7-42*x^5+20*x^3-3*x
  have step (x : ZMod (N^2)) : G (x+1) - G x = 90*x^8 := by unfold G; ring
  have result := dedekind_certificate (r := 1) (s := 7) hN u 720 (-3)
    (fun n x t => 60*(2*x-n)*
      (6*t^7-21*n*t^6+21*n^2*t^5-7*n^4*t^3+n^6*t)) G
    (-180*((u.val.val : ZMod (N^2))^8 + 7*(u.val.val : ZMod (N^2))^7))
    (fun x => (N : ZMod (N^2))*x^7) (by
      intro x t
      push_cast
      norm_num [bernPoly]
      field_simp
      ring) (by
      unfold G
      push_cast
      reduce_mod_square) (by
      intro k t ht
      simp only [step]
      push_cast
      rw [show (t : ZMod (N^2)) = _ from congrArg (fun i : ℕ => (i : ZMod (N^2))) ht,
        remainder_lift]
      reduce_mod_square) (by decide)
  obtain ⟨z, hz, he⟩ := result
  refine ⟨z, by simpa using hz, ?_⟩
  rw [he]
  push_cast
  ring

private theorem dedekind_classical {N : ℕ} (hN : 1 < N) (u : (ZMod N)ˣ) :
    ∃ z : ℤ, (z : ℚ) = 12 * (N : ℚ)^1 * higherDedekind 1 1 N u ∧
      (z : ZMod N) = (u : ZMod N) + (↑u⁻¹ : ZMod N) := by
  let G (x : ZMod (N^2)) := 2*x^3-3*x^2+x
  have step (x : ZMod (N^2)) : G (x+1) - G x = 6*x^2 := by unfold G; ring
  have result := dedekind_certificate (r := 1) (s := 1) hN u 12 (1)
    (fun n x t => 3*(2*x-n)*
      (2*t-n)) G
    (-3*((u.val.val : ZMod (N^2))^2 + (u.val.val : ZMod (N^2))^1))
    (fun x => (N : ZMod (N^2))*x^1) (by
      intro x t
      push_cast
      norm_num [bernPoly]
      field_simp
      ring) (by
      unfold G
      push_cast
      reduce_mod_square) (by
      intro k t ht
      simp only [step]
      push_cast
      rw [show (t : ZMod (N^2)) = _ from congrArg (fun i : ℕ => (i : ZMod (N^2))) ht,
        remainder_lift]
      reduce_mod_square) (by decide)
  obtain ⟨z, hz, he⟩ := result
  refine ⟨z, by simpa using hz, ?_⟩
  rw [he]
  push_cast
  ring

/-! ## Short windows and the real maximum -/

/-- The symmetric residue of weight `t`. -/
def symmetricDedekind {N : ℕ} (t : ℕ) (u : (ZMod N)ˣ) : ZMod N :=
  ApproximateDequantBarriers.D (u ^ t)

/-- A symmetric collision in the window requires local order at most twice its scaled width. -/
theorem symmetricDedekind_short_window {N p W x y t : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p ∣ N) (a : (ZMod N)ˣ) (ht : 1 ≤ t) (hy : y < x) (hx : x ≤ W)
    (hlong : 2 * t * W < orderOf (Units.map (ZMod.castHom hpN (ZMod p)).toMonoidHom a)) :
    ¬ p ∣ (symmetricDedekind t (a ^ x) - symmetricDedekind t (a ^ y)).val := by
  simp only [symmetricDedekind, ← pow_mul]
  apply ApproximateDequantBarriers.dedekind_short_window hN hp hpN a
    (Nat.mul_lt_mul_of_pos_right hy ht) (Nat.mul_le_mul_right t hx)
  simpa only [← Nat.mul_assoc, Nat.mul_right_comm] using hlong

/-- The Laurent polynomial giving the Apostol residue of weight `j`. -/
def apostolResidue {N : ℕ} (j : ℕ) (u : (ZMod N)ˣ) : ZMod N :=
  (u : ZMod N) ^ j + j * (↑u⁻¹ : ZMod N)

/-- Clearing the two unit denominators factors the difference of Apostol residues. -/
theorem apostolResidue_factor {N : ℕ} (j : ℕ) (u v : (ZMod N)ˣ) :
    (u : ZMod N) * v * (apostolResidue j u - apostolResidue j v) =
      ((u : ZMod N) - v) * ((u : ZMod N) * v *
        (∑ t ∈ range j, (u : ZMod N) ^ (j - 1 - t) * (v : ZMod N) ^ t) - j) := by
  have h := (Commute.all (v : ZMod N) (u : ZMod N)).mul_geom_sum₂ j
  simp only [mul_comm ((v : ZMod N) ^ _)] at h
  unfold apostolResidue
  linear_combination (u : ZMod N) * v * h +
    j * (v : ZMod N) * u.val_inv - j * (u : ZMod N) * v.val_inv

/-- Base 60 has a cubic Apostol collision at 7 and 12 despite local order exceeding 24. -/
theorem apostol_s3_counterexample_mod_60317 :
    let a : (ZMod 60317)ˣ := ⟨60, 7037, by decide, by decide⟩
    apostolResidue 3 (a ^ 7) = apostolResidue 3 (a ^ 12) ∧ 24 < orderOf a := by
  intro a
  constructor
  · decide
  · by_contra! h
    have pos := orderOf_pos a
    have hp := pow_orderOf_eq_one a
    have hval := congrArg Units.val hp
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at hval
    change (60 : ZMod 60317) ^ orderOf a = 1 at hval
    generalize orderOf a = k at *
    interval_cases k <;> revert hval <;> decide

open Polynomial in
/-- There are at most `(j+1)*x` colliding bases for one pair of positive exponents. -/
theorem apostolResidue_random_base_collision_card {ℓ j x y : ℕ} [Fact ℓ.Prime]
    (hj : 1 ≤ j) (hy : 1 ≤ y) (hxy : y < x) :
    (univ.filter (fun a : (ZMod ℓ)ˣ => apostolResidue j (a^x) = apostolResidue j (a^y))).card
      ≤ (j+1)*x := by
  classical
  let d := (j+1)*x
  let Q : (ZMod ℓ)[X] := X^(j*y+x) + C (j : ZMod ℓ)*X^(x-y) - C (j : ZMod ℓ)
  let P : (ZMod ℓ)[X] := X^d - Q
  have h₁ : j*y+x < d := by
    dsimp [d]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hxy hj) _
  have h₂ : x-y < d := by omega
  have hQ : Q.natDegree < d := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (natDegree_add_le _ _)
      apply max_lt
      · simpa using h₁
      · exact (natDegree_C_mul_le ..).trans_lt (by simpa using h₂)
    · rw [natDegree_C]; omega
  have hdeg : P.natDegree = d := by
    dsimp only [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hQ), natDegree_X_pow]
  have hP : P ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hdeg
    omega
  apply (card_le_card_of_injOn (s := univ.filter _) (t := P.roots.toFinset)
    Units.val _ (fun _ _ _ _ => Units.ext)).trans
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans_eq hdeg)
  · intro a ha
    obtain he := (mem_filter.mp ha).2
    have hv (i : ℕ) : (a : ZMod ℓ)^i * (↑(a^i)⁻¹ : ZMod ℓ) = 1 := by
      rw [← Units.val_pow_eq_pow_val]; simp
    have hc : (a : ZMod ℓ)^x = (a : ZMod ℓ)^(x-y) * (a : ZMod ℓ)^y := by
      rw [← pow_add, Nat.sub_add_cancel hxy.le]
    have hi : (a : ZMod ℓ)^x * (↑(a^y)⁻¹ : ZMod ℓ) = (a : ZMod ℓ)^(x-y) := by
      calc
        _ = ((a : ZMod ℓ)^(x-y) * (a : ZMod ℓ)^y) * (↑(a^y)⁻¹ : ZMod ℓ) :=
          congrArg (· * _) hc
        _ = _ := by rw [mul_assoc, hv, mul_one]
    simp only [apostolResidue, Units.val_pow_eq_pow_val] at he
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hP).mpr
    simp only [IsRoot, P, Q, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      d, Nat.add_mul, one_mul, pow_add, pow_mul']
    linear_combination (a : ZMod ℓ)^x * he - (j : ZMod ℓ) * hv x + (j : ZMod ℓ) * hi

private theorem crosses_half {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (u : (ZMod N)ˣ)
    (hu : u ≠ 1) : ∃ k ∈ Ico 1 N, 2*k < N ∧ N < 2*(u.val.val*k % N) := by
  let : NeZero N := ⟨by omega⟩
  let : Fact (1 < N) := ⟨by omega⟩
  let a := u.val.val
  have haN : a < N := ZMod.val_lt _
  have ha₁ : 1 < a := by
    have ha0 : a ≠ 0 := by
      intro h
      have he : (u : ZMod N) = 0 := by
        rw [← ZMod.natCast_zmod_val u.val]
        change (a : ZMod N) = 0
        simp [h]
      exact u.ne_zero he
    have ha1 : a ≠ 1 := by
      intro h
      apply hu
      apply Units.ext
      rw [← ZMod.natCast_zmod_val u.val]
      change (a : ZMod N) = 1
      simp [h]
    omega
  obtain ⟨M, hM⟩ := hodd
  change ∃ k ∈ Ico 1 N, 2*k < N ∧ N < 2*(a*k % N)
  by_cases h : M < a
  · refine ⟨1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
    rw [mul_one, Nat.mod_eq_of_lt haN]; omega
  · let k := M/a+1
    have h₁ : M < a*k := Nat.lt_mul_div_succ _ (by omega)
    have h₂ : a*k ≤ M+a := by
      dsimp [k]
      rw [mul_add, mul_one, Nat.mul_comm a]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have hk : k ≤ M := by
      have h₃ := Nat.div_mul_le_self M a
      have h₄ := Nat.mul_le_mul_left (M/a) ha₁
      dsimp [k]
      omega
    exact ⟨k, mem_Ico.mpr ⟨Nat.le_add_left 1 _, by omega⟩, by omega,
      by rw [Nat.mod_eq_of_lt (by omega : a*k < N)]; omega⟩

/-- The cubic Bernoulli autocorrelation attains its strict maximum at the identity unit. -/
theorem S33_strict_max_at_one {N : ℕ} (hN : 3 ≤ N) (ho : Odd N) (u : (ZMod N)ˣ)
    (hu : u ≠ 1) : higherDedekind 3 3 N u < higherDedekind 3 3 N 1 := by
  let : NeZero N := ⟨by omega⟩
  let f (k : ℕ) := bernPoly 3 (k / (N : ℚ))
  let T (k : ℕ) := u.val.val*k % N
  have factor (k : ℕ) : f k = (k / (N : ℚ))*(1-k/(N : ℚ))*(1/2-k/(N : ℚ)) := by
    simp only [f, bernPoly]; ring
  obtain ⟨k, hk, hlo, hhi⟩ := crosses_half hN ho u hu
  have posN : (0 : ℚ) < N := by positivity
  have hkpos := (mem_Ico.mp hk).1
  have hklt := (mem_Ico.mp hk).2
  have htlt : T k < N := Nat.mod_lt _ (by omega)
  change N < 2*T k at hhi
  have bounds (z : ℕ) (hz : z < N) : 0 < 1 - z / (N : ℚ) := by
    apply sub_pos.mpr
    rw [div_lt_one posN]
    exact_mod_cast hz
  have hpos : 0 < f k := by
    rw [factor]
    apply mul_pos (mul_pos (by positivity) (bounds k hklt))
    apply sub_pos.mpr
    rw [div_lt_div_iff₀ posN (by norm_num)]
    exact_mod_cast (by omega : k*2 < 1*N)
  have hneg : f (T k) < 0 := by
    rw [factor]
    have htpos : 0 < T k := by omega
    apply mul_neg_of_pos_of_neg (mul_pos (div_pos (by exact_mod_cast htpos) posN) (bounds _ htlt))
    apply sub_neg.mpr
    rw [div_lt_div_iff₀ (by norm_num) posN]
    exact_mod_cast (by omega : 1*N < T k*2)
  have energy := sum_pos' (s := Ico 1 N) (f := fun i => (f i - f (T i))^2)
    (fun i _ => sq_nonneg _) ⟨k, hk, sq_pos_of_pos (by linarith)⟩
  have perm := permute_nonzero u (fun i => (f i)^2)
  change ∑ i ∈ Ico 1 N, f (T i)^2 = _ at perm
  have he (i : ℕ) : (f i-f (T i))^2 = (f i)^2 + (f (T i))^2 - 2*(f i*f (T i)) := by ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, perm] at energy
  change (∑ i ∈ Ico 1 N, f i * f (T i)) < _
  have idsum : higherDedekind 3 3 N 1 = ∑ i ∈ Ico 1 N, (f i)^2 := by
    unfold higherDedekind
    apply sum_congr rfl
    intro i hi
    have h1 : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
    simp only [Units.val_one, h1, one_mul, Nat.mod_eq_of_lt (mem_Ico.mp hi).2, f, sq]
  rw [idsum]
  linarith

/-! ## Sawtooth sums and translated grids -/

/-- The rational sawtooth with its midpoint value at every integer. -/
def sawtooth (x : ℚ) : ℚ :=
  if x.den = 1 then 0 else x - ⌊x⌋ - 1 / 2

/-- The inhomogeneous sum with an additive shift in the rational argument. -/
def rademacherSum (N : ℕ) (u : (ZMod N)ˣ) (α β : ℚ) : ℚ :=
  ∑ k ∈ range N, sawtooth (k / (N : ℚ) + β) *
    sawtooth (u.val.val * (k / (N : ℚ) + β) + α)

private theorem den_one_iff (x : ℚ) : x.den = 1 ↔ Int.fract x = 0 := by
  rw [Int.fract_eq_zero_iff]
  constructor
  · exact fun h => ⟨x.num, x.den_eq_one_iff.mp h⟩
  · rintro ⟨k, rfl⟩
    simp

private theorem saw_fract (x : ℚ) :
    sawtooth x = if Int.fract x = 0 then 0 else Int.fract x - 1 / 2 := by
  by_cases h : x.den = 1
  · simp [sawtooth, h, (den_one_iff x).mp h]
  · simp only [sawtooth, h, mt (den_one_iff x).mpr h, ↓reduceIte]
    rfl

private theorem saw_flip (x : ℚ) (k : ℤ) : sawtooth (k - x) = -sawtooth x := by
  rw [sub_eq_add_neg, saw_fract, Int.fract_intCast_add, saw_fract]
  by_cases h : Int.fract x = 0
  · simp [h, Int.fract_neg_eq_zero.mpr h]
  · simp [Int.fract_neg h, h, ne_of_gt (sub_pos.mpr (Int.fract_lt_one x))]
    ring

/-- Reflection in the residue grid cancels the product of three sawteeth for any slopes. -/
theorem tripleSaw_eq_zero {N : ℕ} (hN : 0 < N) (u v : ℕ) :
    ∑ k ∈ range N, sawtooth (k / (N : ℚ)) * sawtooth (((u * k : ℕ) : ℚ) / N) *
      sawtooth (((v * k : ℕ) : ℚ) / N) = 0 := by
  let f (k : ℕ) := sawtooth (k / (N : ℚ)) * sawtooth (((u * k : ℕ) : ℚ) / N) *
    sawtooth (((v * k : ℕ) : ℚ) / N)
  have flip (k : ℕ) (hk : k ≤ N) (b : ℕ) :
      sawtooth (((b * (N - k) : ℕ) : ℚ) / N) = -sawtooth (((b * k : ℕ) : ℚ) / N) := by
    convert! saw_flip (((b * k : ℕ) : ℚ) / N) (b : ℤ) using 2
    push_cast [Nat.cast_sub hk]
    field_simp
  have neg (k : ℕ) (hk : k ≤ N) : f (N-k) = -f k := by
    have h := flip k hk 1
    simp only [one_mul] at h
    simp only [f, h, flip k hk, neg_mul, mul_neg, neg_neg]
  have reflected : ∑ k ∈ Ico 1 N, f (N-k) = ∑ k ∈ Ico 1 N, f k := by
    simpa using sum_Ico_reflect f 1 (show N ≤ N + 1 by omega)
  have hz : f 0 = 0 := by simp [f, sawtooth]
  change ∑ k ∈ range N, f k = 0
  rw [sum_range_eq_add_Ico _ hN, hz, zero_add]
  have eq : ∑ k ∈ Ico 1 N, f (N-k) = ∑ k ∈ Ico 1 N, -f k :=
    sum_congr rfl fun k hk => neg k (mem_Ico.mp hk).2.le
  simp only [sum_neg_distrib] at eq
  linarith

private def gridLinear {N : ℕ} (x : ZMod N) : ℚ := x.val / (N : ℚ) - 1/2

private def gridSaw {N : ℕ} (x : ZMod N) : ℚ := gridLinear x + if x = 0 then 1/2 else 0

private theorem saw_grid {N : ℕ} [NeZero N] (w : ℤ) {δ : ℚ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    sawtooth ((w + δ) / N) = gridLinear (w : ZMod N) + δ/N +
      (if δ = 0 ∧ (w : ZMod N) = 0 then 1/2 else 0) := by
  let x : ZMod N := w
  have hN : 0 < (N : ℚ) := by exact_mod_cast NeZero.pos N
  have decomp : (w : ℚ) = x.val + (N : ℚ)*(w / (N : ℤ) : ℤ) := by
    exact_mod_cast (show w = (x.val : ℤ) + (N : ℤ)*(w / (N : ℤ)) by
      rw [show (x.val : ℤ) = w % N from ZMod.val_intCast w, Int.emod_add_mul_ediv])
  have hr : (w + δ) / N = (x.val + δ)/N + (w / (N : ℤ) : ℤ) := by
    apply (div_eq_iff hN.ne').mpr
    field_simp
    linarith only [decomp]
  have ht : (x.val + δ)/(N : ℚ) < 1 := by
    rw [div_lt_one hN]
    have h : (x.val : ℚ) + 1 ≤ N := by exact_mod_cast x.val_lt
    linarith
  have hn : 0 ≤ (x.val : ℚ) + δ := by positivity
  have hz : (x.val + δ)/(N : ℚ) = 0 ↔ δ = 0 ∧ x = 0 := by
    rw [div_eq_zero_iff]
    have hx : 0 ≤ (x.val : ℚ) := by positivity
    constructor
    · rintro (he|he)
      · have h₁ : (x.val : ℚ) = 0 := by linarith
        exact ⟨by linarith, x.val_eq_zero.mp (by exact_mod_cast h₁)⟩
      · exact (hN.ne' he).elim
    · rintro ⟨rfl, he⟩
      exact Or.inl (by simp [he])
  rw [hr, saw_fract, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨div_nonneg hn hN.le, ht⟩]
  change _ = gridLinear x + δ/N + (if δ = 0 ∧ x = 0 then 1/2 else 0)
  by_cases hh : δ = 0 ∧ x = 0
  · obtain ⟨rfl, he⟩ := hh
    simp [he, gridLinear]
  · simp only [gridLinear, hz, hh, ↓reduceIte, add_zero]
    ring

private theorem saw_grid_int {N : ℕ} [NeZero N] (w : ℤ) :
    sawtooth ((w : ℚ)/N) = gridSaw (w : ZMod N) := by
  simpa [gridSaw] using saw_grid (N := N) w (δ := 0) le_rfl (by decide)

private theorem sum_linear {N : ℕ} [NeZero N] : ∑ x : ZMod N, gridLinear x = -1/2 := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← range_as_residues]
  have step (k : ℕ) (hk : k < N) : gridLinear (k : ZMod N) =
      (((k+1 : ℕ) : ℚ)^2 - (k : ℚ)^2 - 1)/(2*N) - 1/2 := by
    simp only [gridLinear, ZMod.val_natCast_of_lt hk, Nat.cast_add, Nat.cast_one]
    ring
  rw [sum_congr rfl (fun k hk => step k (mem_range.mp hk))]
  simp only [sum_sub_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [← sum_sub_distrib, sum_range_sub (fun k => (k : ℚ)^2)]
  push_cast
  field_simp
  ring

private theorem sum_saw {N : ℕ} [NeZero N] : ∑ x : ZMod N, gridSaw x = 0 := by
  simp only [gridSaw, sum_add_distrib, sum_linear, sum_ite_eq', mem_univ, ↓reduceIte]
  norm_num

private theorem grid_six {N : ℕ} [NeZero N] (x : ZMod N) :
    ∃ z : ℤ, (z : ℚ) = 6*N*gridSaw x ∧ (z : ZMod N) = 6*x := by
  by_cases h : x = 0
  · subst x
    exact ⟨0, by simp [gridSaw, gridLinear], by simp⟩
  · refine ⟨6*x.val-3*N, ?_, ?_⟩
    · have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      simp only [gridSaw, h, ↓reduceIte, add_zero, gridLinear]
      push_cast
      field_simp
      ring
    · simp

private theorem base_grid {N : ℕ} [NeZero N] (hN : 1 < N) (u : (ZMod N)ˣ) :
    ∑ x : ZMod N, gridSaw x * gridLinear (u.val*x) = higherDedekind 1 1 N u := by
  rw [← range_as_residues, sum_range_eq_add_Ico _ (by omega : 0 < N)]
  simp only [Nat.cast_zero, gridSaw, gridLinear, ZMod.val_zero, Nat.cast_zero, zero_div,
    ↓reduceIte, sub_add_cancel, zero_mul, zero_add]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk1, hkN⟩ := mem_Ico.mp hk
  have hn : (k : ZMod N) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    simp [ZMod.val_natCast_of_lt hkN] at this
    omega
  simp only [hn, ↓reduceIte, add_zero, bernPoly, ZMod.val_mul, ZMod.val_natCast_of_lt hkN]

private def shiftedCore {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (h : ZMod N) : ℚ :=
  ∑ x : ZMod N, gridSaw x * gridLinear (u.val*x+h)

private theorem endpoint_iff {N : ℕ} (u : (ZMod N)ˣ) (x h : ZMod N) :
    u.val*x+h = 0 ↔ x = -(↑u⁻¹ : ZMod N)*h := by
  constructor
  · intro he
    have h' := congrArg ((↑u⁻¹ : ZMod N) * ·) he
    simpa [mul_add, ← mul_assoc, ← eq_neg_iff_add_eq_zero, neg_mul] using h'
  · rintro rfl
    simp [neg_mul, ← mul_assoc]

private theorem linear_step {N : ℕ} [NeZero N] (x : ZMod N) :
    gridLinear (x+1) = gridLinear x + 1/N - if x+1=0 then 1 else 0 := by
  have he : (x+1).val = (x.val+1)%N := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have hx := x.val_lt
  have hN := NeZero.pos N
  by_cases h : x.val+1 = N
  · have hz : x+1 = 0 := (ZMod.val_eq_zero _).mp (by simp [he,h])
    simp only [gridLinear, hz, ZMod.val_zero, Nat.cast_zero, zero_div, ↓reduceIte]
    have hh : (x.val : ℚ)+1 = N := by exact_mod_cast h
    field_simp
    linarith
  · have hh : x.val+1 < N := by omega
    have hv := he.trans (Nat.mod_eq_of_lt hh)
    have hz : x+1 ≠ 0 := fun heq => by simp [heq] at hv
    simp only [gridLinear, hz, ↓reduceIte, sub_zero, hv, Nat.cast_add, Nat.cast_one]
    ring

private theorem core_step {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (h : ZMod N) :
    shiftedCore u (h+1) = shiftedCore u h - gridSaw (-(↑u⁻¹ : ZMod N)*(h+1)) := by
  unfold shiftedCore
  simp_rw [← add_assoc, linear_step, mul_sub, mul_add]
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_saw, zero_mul, add_zero]
  congr 1
  simp only [add_assoc, endpoint_iff, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  congr 1
  ring

private theorem zero_shift_eval {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (α : ℚ) :
    let h : ZMod N := ⌊(N : ℚ)*α⌋
    rademacherSum N u α 0 = shiftedCore u h +
      if Int.fract ((N : ℚ)*α) = 0 then gridSaw (-(↑u⁻¹ : ZMod N)*h)/2 else 0 := by
  let H := ⌊(N : ℚ)*α⌋
  let δ := Int.fract ((N : ℚ)*α)
  let h : ZMod N := H
  let a := u.val.val
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have point (k : ℕ) :
      sawtooth (a*(k/(N : ℚ)) + α) = gridLinear (u.val*(k : ZMod N)+h) + δ/N +
        (if δ = 0 ∧ u.val*(k : ZMod N)+h = 0 then 1/2 else 0) := by
    have he : a*(k/(N : ℚ)) + α = (((a*k+H : ℤ) : ℚ) + δ)/N := by
      dsimp only [δ, Int.fract, H]
      push_cast
      field_simp
      ring
    rw [he, saw_grid _ (Int.fract_nonneg _) (Int.fract_lt_one _)]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, a, ZMod.natCast_zmod_val, h, δ]
  dsimp only
  change rademacherSum N u α 0 = shiftedCore u h + if δ = 0 then _ else _
  unfold rademacherSum
  simp only [add_zero]
  change (∑ k ∈ range N, sawtooth ((k : ℚ)/N) * sawtooth (a*(k/(N : ℚ)) + α)) = _
  have firstSaw (k : ℕ) : sawtooth ((k : ℚ)/N) = gridSaw (k : ZMod N) := by
    simpa only [Int.cast_natCast] using saw_grid_int (N := N) (k : ℤ)
  simp_rw [firstSaw, point]
  rw [range_as_residues (fun x => gridSaw x * (gridLinear (u.val*x+h) + δ/N +
    (if δ = 0 ∧ u.val*x+h = 0 then 1/2 else 0)))]
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_saw, zero_mul, add_zero, shiftedCore]
  by_cases hd : δ = 0
  · simp only [hd, true_and, endpoint_iff, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte, h, H]
    ring
  · simp [hd]

private theorem core_residue {N : ℕ} [NeZero N] (hN : 1 < N) (u : (ZMod N)ˣ) (h : ℕ) :
    ∃ z : ℤ, (z : ℚ) = 12*N*shiftedCore u h ∧ (z : ZMod N) =
      u.val + (↑u⁻¹ : ZMod N)*(1+6*(h : ZMod N)*(h+1)) := by
  induction h with
  | zero =>
    have he : shiftedCore u 0 = higherDedekind 1 1 N u := by
      simpa only [shiftedCore, add_zero] using base_grid hN u
    simpa [he] using dedekind_classical hN u
  | succ h ih =>
    obtain ⟨z, hz, he⟩ := ih
    obtain ⟨w, hw, hw'⟩ := grid_six (-(↑u⁻¹ : ZMod N)*((h : ZMod N)+1))
    refine ⟨z-2*w, ?_, ?_⟩
    · push_cast
      rw [core_step, hz, hw]
      ring
    · push_cast
      rw [he, hw']
      ring

/-- At zero first-coordinate shift the integral residue includes a half-endpoint
correction precisely when the scaled second shift is integral. -/
theorem rademacher_zeroBeta_congruence {N : ℕ} (hN : 1 < N) (u : (ZMod N)ˣ) (α : ℚ) :
    let H := ⌊(N : ℚ)*α⌋ % (N : ℤ)
    let e : ℕ := if ((N : ℚ)*α).den = 1 then 0 else 1
    ∃ z : ℤ, (z : ℚ) = 12*(N : ℚ)*rademacherSum N u α 0 ∧
      (z : ZMod N) = u.val + (↑u⁻¹ : ZMod N)*(1+6*(H : ZMod N)*((H : ZMod N)+e)) := by
  let : NeZero N := ⟨by omega⟩
  let h : ZMod N := ⌊(N : ℚ)*α⌋
  obtain ⟨z, hz, he⟩ := core_residue hN u h.val
  rw [ZMod.natCast_zmod_val] at hz he
  have hc : ((⌊(N : ℚ)*α⌋ % (N : ℤ) : ℤ) : ZMod N) = h := by simp [h]
  dsimp only
  rw [hc, zero_shift_eval]
  change ∃ w : ℤ, (w : ℚ) = 12*(N : ℚ)*(shiftedCore u h + _) ∧ _
  by_cases hd : ((N : ℚ)*α).den = 1
  · obtain ⟨w, hw, hw'⟩ := grid_six (-(↑u⁻¹ : ZMod N)*h)
    refine ⟨z+w, ?_, ?_⟩
    · simp only [(den_one_iff _).mp hd, ↓reduceIte, Int.cast_add, hz, hw]
      change _ = 12*(N : ℚ)*(shiftedCore u h + gridSaw (-(↑u⁻¹ : ZMod N)*h)/2)
      ring
    · simp only [hd, ↓reduceIte, Nat.cast_zero, add_zero, Int.cast_add, he, hw']
      ring
  · exact ⟨z, by simp [mt (den_one_iff _).mpr hd, hz], by simpa [hd] using he⟩

/-- At a whole grid-step translation, clearing by the cubic power leaves residue zero. -/
theorem rademacher_grid_step_residue_zero {N : ℕ} (hN : 1 < N) (u : (ZMod N)ˣ) (v : ℤ) (w : ℕ) :
    ∃ z : ℤ, (z : ℚ) = 12*(N : ℚ)^3*rademacherSum N u (v/N) (w/N) ∧ (z : ZMod N) = 0 := by
  let : NeZero N := ⟨by omega⟩
  have scaled (i : ℤ) : ∃ z : ℤ, (z : ℚ) = 2*N*sawtooth ((i : ℚ)/N) := by
    rw [saw_grid_int]
    let x := (i : ZMod N)
    by_cases hx : x = 0
    · exact ⟨0, by change _ = 2*(N : ℚ)*gridSaw x; simp [hx, gridSaw, gridLinear]⟩
    · refine ⟨2*x.val-N, ?_⟩
      have hn : (N : ℚ) ≠ 0 := by positivity
      change _ = 2*(N : ℚ)*gridSaw x
      simp only [gridSaw, hx, ↓reduceIte, add_zero, gridLinear]
      push_cast
      field_simp
  choose B hB using scaled
  let A (k : ℕ) := B ((k : ℤ)+w) * B ((u.val.val : ℤ)*(k+w)+v)
  refine ⟨3*(N : ℤ)*∑ k ∈ range N, A k, ?_, by simp⟩
  push_cast [A]
  simp only [rademacherSum, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [hB, hB]
  push_cast
  rw [add_div, add_div, mul_div_assoc, add_div]
  ring

/-- For the fractional grid offset `(w/N)/N`, the cubic clearing retains exactly
`12*u*w^2` and eliminates the integral shift index `v`. -/
theorem rademacher_grid_congruence {N : ℕ} (hN : 1 < N) (u : (ZMod N)ˣ)
    (v : ℤ) {w : ℕ} (hw : 0 < w) (hwN : w < N) :
    ∃ z : ℤ, (z : ℚ) = 12*(N : ℚ)^3*rademacherSum N u (v/N) (w/(N : ℚ)^2) ∧
      (z : ZMod N) = 12*u.val*(w : ZMod N)^2 := by
  let : NeZero N := ⟨by omega⟩
  let a := u.val.val
  let d := a*w%N
  let quotient := a*w/N
  let H : ℤ := v + quotient
  let h : ZMod N := H
  let y (x : ZMod N) := u.val*x+h
  have dn : (d : ZMod N) = u.val*(w : ZMod N) := by
    simp only [d, ZMod.natCast_mod, Nat.cast_mul, a, ZMod.natCast_zmod_val]
  have dpos : 0 < d := by
    by_contra! hz
    have hd : d = 0 := by omega
    have he := congrArg ((↑u⁻¹ : ZMod N)*·) dn
    simp only [hd, Nat.cast_zero, mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at he
    have hh := congrArg ZMod.val he
    simp [ZMod.val_natCast_of_lt hwN] at hh
    omega
  have npos : 0 < (N : ℚ) := by positivity
  have frac (i : ℕ) (hi : 0 < i) (hiN : i < N) (j : ℤ) :
      sawtooth (((j : ℚ) + i/N)/N) = gridLinear (j : ZMod N) + i/(N : ℚ)^2 := by
    have pos : 0 < (i : ℚ)/N := by positivity
    rw [saw_grid j pos.le ((div_lt_one npos).mpr (by exact_mod_cast hiN))]
    simp only [pos.ne', false_and, ↓reduceIte, add_zero]
    ring
  have firstTerm (k : ℕ) : sawtooth (k/(N : ℚ)+w/(N : ℚ)^2) =
      gridLinear (k : ZMod N) + w/(N : ℚ)^2 := by
    convert! frac w hw hwN (k : ℤ) using 2 <;> push_cast <;> ring
  have secondTerm (k : ℕ) : sawtooth (a*(k/(N : ℚ)+w/(N : ℚ)^2)+v/N) =
      gridLinear (y k) + d/(N : ℚ)^2 := by
    have hd : (d : ℚ) + (N : ℚ)*quotient = (a : ℚ)*w := by
      exact_mod_cast Nat.mod_add_div (a*w) N
    have he : a*(k/(N : ℚ)+w/(N : ℚ)^2)+v/N = (((a*k+H : ℤ) : ℚ)+d/N)/N := by
      push_cast [H]
      field_simp
      linear_combination -hd
    rw [he, frac d dpos (Nat.mod_lt _ (by omega))]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, a, ZMod.natCast_zmod_val, y, h]
  let I (x : ZMod N) : ℤ := 2*x.val-N
  have hI (x : ZMod N) : (I x : ℚ) = 2*N*gridLinear x := by
    dsimp [I, gridLinear]
    push_cast
    field_simp
  have sy : ∑ x, gridLinear (y x) = -1/2 :=
    (Equiv.sum_comp (u.mulLeft.trans (Equiv.addRight h)) gridLinear).trans sum_linear
  let B := ∑ x, I x * I (y x)
  refine ⟨3*N*B - 6*N*(w+d) + 12*w*d, ?_, ?_⟩
  · have prod (x : ZMod N) : (gridLinear x + w/(N : ℚ)^2) * (gridLinear (y x) + d/(N : ℚ)^2) =
        (I x : ℚ)*(I (y x) : ℚ)/(4*N^2) + (w/(N : ℚ)^2)*gridLinear (y x) +
        (d/(N : ℚ)^2)*gridLinear x + ((w : ℚ)*d)/(N : ℚ)^4 := by
      rw [hI, hI]
      field_simp
      ring
    unfold rademacherSum
    change _ = _ * ∑ k ∈ range N, sawtooth (k/(N : ℚ)+w/(N : ℚ)^2) *
      sawtooth (a*(k/(N : ℚ)+w/(N : ℚ)^2)+v/N)
    simp_rw [firstTerm, secondTerm]
    rw [range_as_residues (fun x => (gridLinear x + w/(N : ℚ)^2) *
      (gridLinear (y x)+d/(N : ℚ)^2))]
    simp only [prod, sum_add_distrib, ← sum_div, ← mul_sum, sy, sum_linear, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul]
    push_cast [B]
    field_simp
    ring
  · push_cast
    simp only [ZMod.natCast_self, mul_zero, zero_mul, sub_self, zero_add, dn]
    ring

/-! ## Analytic and modular recovery -/

/-- The sign of the conductor-four character on an odd prime. -/
def twistSign (p : ℕ) : ℤ := if p % 4 = 1 then 1 else -1

/-- Strict error below the half-integer rounding threshold recovers the Euler correction. -/
theorem nonprincipal_twist_recovers_factors {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (Lhat : ℝ)
    (h : |Lhat - Real.pi / 4 * (1 - (twistSign p : ℝ) / p) *
      (1 - (twistSign q : ℝ) / q)| < Real.pi / (8 * (p * q : ℕ))) :
    round (4 * (p * q : ℕ) * Lhat / Real.pi) =
      ((p : ℤ) - twistSign p) * ((q : ℤ) - twistSign q) := by
  have hπ := Real.pi_pos
  have hscale : 0 < 4 * (p * q : ℕ) / Real.pi := by positivity
  have hh := mul_lt_mul_of_pos_left h hscale
  rw [← abs_of_pos hscale, ← abs_mul] at hh
  have hbound : 4 * (p * q : ℕ) / Real.pi * (Real.pi / (8 * (p * q : ℕ))) = (1/2 : ℝ) := by
    field_simp
    norm_num
  rw [abs_of_pos hscale, hbound, mul_sub] at hh
  have he : 4 * (p * q : ℕ) / Real.pi *
      (Real.pi / 4 * (1 - (twistSign p : ℝ) / p) * (1 - (twistSign q : ℝ) / q)) =
      (p - (twistSign p : ℝ)) * (q - (twistSign q : ℝ)) := by
    push_cast
    field_simp
  rw [he, abs_lt] at hh
  apply round_eq_iff.mpr
  rw [div_mul_eq_mul_div] at hh
  push_cast at hh ⊢
  constructor <;> linarith

/-- The recovered correction determines the sum or the absolute difference of the primes
and the corresponding square discriminant. -/
theorem nonprincipal_twist_K_determines_factors (p q : ℕ) {K : ℤ}
    (hK : K = (p - twistSign p) * (q - twistSign q)) :
    let e := twistSign p * twistSign q
    let T := |(p * q : ℤ) + e - K|
    (e = 1 → T = p + q ∧ T ^ 2 - 4 * p * q = (p - q : ℤ) ^ 2) ∧
      (e = -1 → T = |(p - q : ℤ)| ∧ T ^ 2 + 4 * p * q = (p + q : ℤ) ^ 2) := by
  subst K
  dsimp only
  unfold twistSign
  split_ifs <;> norm_num <;> constructor
  all_goals try simp only [abs_eq_max_neg]
  all_goals ring_nf <;> omega

private def ellipticTwo (p q : ℕ) : ℕ := if p % 4 = 1 ∧ q % 4 = 1 then 4 else 0

private def ellipticThree (p q : ℕ) : ℕ := if p % 3 = 1 ∧ q % 3 = 1 then 4 else 0

private theorem prime_classes {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have ho := hp.odd_of_ne_two (by omega)
  have h₃ : ¬ 3 ∣ p := fun hd => (Nat.dvd_prime hp).mp hd |>.elim (by omega) (by omega)
  rw [Nat.dvd_iff_mod_eq_zero] at h₃
  obtain ⟨k, hk⟩ := ho
  omega

/-- The elliptic corrections each have two possible values. The genus therefore gives
four candidates for the product of the successor primes. -/
theorem genus_X0_semiprime_recovers_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₃ : 3 < p) (hq₃ : 3 < q) (hpq : p ≠ q) :
    let e2 := if p % 4 = 1 ∧ q % 4 = 1 then 4 else 0
    let e3 := if p % 3 = 1 ∧ q % 3 = 1 then 4 else 0
    let d := (p + 1) * (q + 1) - 3 * e2 - 4 * e3 - 12
    e2 ∈ ({0, 4} : Finset ℕ) ∧ e3 ∈ ({0, 4} : Finset ℕ) ∧ 12 ∣ d ∧
      (p + 1) * (q + 1) = 12 * (d / 12 + 1) + 3 * e2 + 4 * e3 := by
  change ellipticTwo p q ∈ _ ∧ ellipticThree p q ∈ _ ∧ _
  have c2 : ellipticTwo p q = 0 ∨ ellipticTwo p q = 4 := by unfold ellipticTwo; split <;> simp
  have c3 : ellipticThree p q = 0 ∨ ellipticThree p q = 4 := by unfold ellipticThree; split <;> simp
  refine ⟨by simpa using c2, by simpa using c3, ?_⟩
  change 12 ∣ (p+1)*(q+1)-3*ellipticTwo p q-4*ellipticThree p q-12 ∧ _
  have eq : ((p+1)*(q+1)) % 12 = (3*ellipticTwo p q+4*ellipticThree p q+12) % 12 := by
    rw [Nat.mul_mod, Nat.add_mod p, Nat.add_mod q]
    unfold ellipticTwo ellipticThree
    rcases prime_classes hp hp₃ with h|h|h|h <;>
      rcases prime_classes hq hq₃ with k|k|k|k <;>
      simp only [h, k] <;> split_ifs <;> norm_num <;> omega
  have large : 40 ≤ (p+1)*(q+1) := by
    obtain ⟨i, hi⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := hq.odd_of_ne_two (by omega)
    by_cases hp5 : p = 5
    · by_cases hq5 : q = 5
      · omega
      · exact le_trans (by decide : 40 ≤ 6*7) (Nat.mul_le_mul (by omega) (by omega))
    · exact le_trans (by decide : 40 ≤ 7*6) (Nat.mul_le_mul (by omega) (by omega))
  change _ ∧ (p+1)*(q+1) = 12 * (((p+1)*(q+1)-3*ellipticTwo p q-4*ellipticThree p q-12)/12+1)
    + 3*ellipticTwo p q + 4*ellipticThree p q
  omega

/-! ## Jacobi correlations and sign changes -/

/-- The Jacobi sequence on the step-four progression. Its constant conductor-four sign
cancels in adjacent products. -/
def kroneckerProgression (N : ℕ) (c : ℤ) (t : ℕ) : ℤ := jacobiSym (c + 4*t) N

/-- The number of negative cyclic adjacent products in one complete period. -/
def signChanges (N : ℕ) (c : ℤ) : ℕ :=
  ((range N).filter fun t => kroneckerProgression N c t * kroneckerProgression N c (t+1) = -1).card

private def localPair {p : ℕ} [Fact p.Prime] (x : ZMod p) : ℤ :=
  quadraticChar (ZMod p) x * quadraticChar (ZMod p) (x+4)

private theorem four_nonzero {p : ℕ} [hp : Fact p.Prime] (h : 2 < p) : (4 : ZMod p) ≠ 0 := by
  intro he
  have hd := (ZMod.natCast_eq_zero_iff 4 p).mp he
  have := Nat.le_of_dvd (by decide) hd
  have pp := hp.1
  interval_cases p <;> norm_num at *

private theorem local_moments {p : ℕ} [hp : Fact p.Prime] (h : 2 < p) :
    (∑ x : ZMod p, localPair x) = -1 ∧ (∑ x : ZMod p, localPair x ^ 2) = (p : ℤ)-2 := by
  classical
  let χ := quadraticChar (ZMod p)
  have h4 := four_nonzero h
  let E := ((Equiv.inv (ZMod p)).trans (Equiv.mulLeft₀ 4 h4)).trans (Equiv.addLeft 1)
  have Eeq (x : ZMod p) : E x = 1 + 4*x⁻¹ := rfl
  have total : ∑ x, χ (E x) = 0 := (Equiv.sum_comp E χ).trans
    (quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega))
  have one (x : ZMod p) : localPair x = χ (E x) - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · subst x; simp [localPair, Eeq, χ]
    · simp only [hx, ↓reduceIte, sub_zero, Eeq, localPair, χ]
      have he : x*(x+4) = x^2*(1+4*x⁻¹) := by field_simp
      rw [← map_mul, he, map_mul, quadraticChar_sq_one' hx, one_mul]
  have two (x : ZMod p) : localPair x ^ 2 =
      1 - (if x = 0 then 1 else 0) - (if x = -4 then 1 else 0) := by
    by_cases hx : x = 0
    · subst x; simp [localPair, h4]
    by_cases hy : x = -4
    · subst x; simp [localPair, h4]
    have hz : x+4 ≠ 0 := fun hh => hy (eq_neg_of_add_eq_zero_left hh)
    simp only [localPair, mul_pow, quadraticChar_sq_one hx, quadraticChar_sq_one hz,
      hx, hy, ↓reduceIte, sub_zero, mul_one]
  constructor
  · simp only [one, sum_sub_distrib, total, sum_ite_eq', mem_univ, ↓reduceIte]
    norm_num
  · simp only [two, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
    ring

private theorem crt_moment {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp₂ : 2 < p) (hq₂ : 2 < q) (hpq : p ≠ q) (c : ℤ) (m : ℕ) :
    ∑ t ∈ range (p*q), (kroneckerProgression (p*q) c t *
      kroneckerProgression (p*q) c (t+1))^m =
      (∑ x : ZMod p, localPair x ^ m) * (∑ y : ZMod q, localPair y ^ m) := by
  let E := ZMod.chineseRemainder ((Nat.coprime_primes hp.1 hq.1).mpr hpq)
  let F (x : ZMod p × ZMod q) := localPair ((c : ZMod p)+4*x.1) ^ m * localPair ((c : ZMod q)+4*x.2) ^ m
  have step (t : ℕ) : (kroneckerProgression (p*q) c t *
      kroneckerProgression (p*q) c (t+1))^m = F (E t) := by
    simp only [kroneckerProgression, jacobiSym.mul_right, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym,
      F, map_natCast, Prod.fst_natCast, Prod.snd_natCast, localPair]
    push_cast
    simp only [mul_add, mul_one, ← add_assoc]
    ring
  have shift {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ) :
      ∑ x : ZMod ℓ, localPair ((c : ZMod ℓ)+4*x)^m = ∑ x : ZMod ℓ, localPair x^m :=
    Equiv.sum_comp ((Equiv.mulLeft₀ 4 (four_nonzero hℓ)).trans (Equiv.addLeft (c : ZMod ℓ)))
      (fun x => localPair x ^ m)
  rw [sum_congr rfl (fun t _ => step t)]
  calc
    _ = ∑ x : ZMod (p*q), F (E x) := range_as_residues (fun x => F (E x))
    _ = ∑ x, F x := Equiv.sum_comp E.toEquiv F
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [F, ← mul_sum, shift hq₂, ← sum_mul, shift hp₂]

/-- The two local adjacent correlations are both minus one, giving one over the semiprime. -/
theorem kronecker_adjacent_corr_eq_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (hpq : p ≠ q) (c : ℤ) :
    ∑ t ∈ range (p*q), kroneckerProgression (p*q) c t * kroneckerProgression (p*q) c (t+1) = 1 := by
  simpa [pow_one, (local_moments hp).1, (local_moments hq).1] using crt_moment hp hq hpq c 1

/-- The square moment counts adjacent nonzero pairs. Subtracting the signed moment
counts each negative pair twice. -/
theorem kronecker_signChanges_identity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (hpq : p ≠ q) (c : ℤ) :
    2 * signChanges (p*q) c + 1 = (p-2)*(q-2) := by
  let f := kroneckerProgression (p*q) c
  have point (t : ℕ) : (f t*f (t+1))^2 - f t*f (t+1) =
      2*(if f t*f (t+1) = -1 then 1 else 0) := by
    dsimp only [f, kroneckerProgression]
    rcases jacobiSym.trichotomy (c+4*t) (p*q) with h|h|h <;>
      rcases jacobiSym.trichotomy (c+4*(↑(t+1 : ℕ))) (p*q) with k|k|k <;> simp only [h, k] <;> decide
  have total := sum_congr (s₁ := range (p*q)) rfl (fun t _ => point t)
  simp only [sum_sub_distrib, ← mul_sum, sum_boole, f, kronecker_adjacent_corr_eq_one hp hq hpq,
    crt_moment hp hq hpq, (local_moments hp).2, (local_moments hq).2] at total
  change _ - 1 = 2*(signChanges (p*q) c : ℤ) at total
  zify [show 2 ≤ p by omega, show 2 ≤ q by omega]
  linarith

/-- The sign-change count determines twice the sum of the prime factors. -/
theorem kronecker_signChanges_determines_factor_sum {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 2 < q) (hpq : p ≠ q) (c : ℤ) :
    2 * signChanges (p*q) c + 2*(p+q) = p*q+3 := by
  have h := kronecker_signChanges_identity hp hq hpq c
  zify [show 2 ≤ p by omega, show 2 ≤ q by omega] at h ⊢
  linarith

#print axioms dedekind_s3_congruence
#print axioms dedekind_s5_congruence
#print axioms dedekind_S22_congruence
#print axioms dedekind_S33_congruence
#print axioms dedekind_s7_congruence
#print axioms symmetricDedekind_short_window
#print axioms apostolResidue_factor
#print axioms apostol_s3_counterexample_mod_60317
#print axioms apostolResidue_random_base_collision_card
#print axioms S33_strict_max_at_one
#print axioms tripleSaw_eq_zero
#print axioms rademacher_zeroBeta_congruence
#print axioms rademacher_grid_step_residue_zero
#print axioms rademacher_grid_congruence
#print axioms nonprincipal_twist_recovers_factors
#print axioms nonprincipal_twist_K_determines_factors
#print axioms genus_X0_semiprime_recovers_factors
#print axioms kronecker_adjacent_corr_eq_one
#print axioms kronecker_signChanges_identity
#print axioms kronecker_signChanges_determines_factor_sum

end ShorResearch.ReciprocityAndCollapseBarriers
