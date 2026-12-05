import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Classical factoring barriers

The exponent inequalities describe the schedules that satisfy the stated budgets.
The group and field results isolate the finite algebra used by the factoring reductions.
-/

namespace ShorResearch.ClassicalFactoringBarriers

/-! ### Relations and the two-thirds barrier -/

open Polynomial in
/-- The two free coefficients of a common-root perturbation preserve its root at `m`. -/
theorem perturbation_eval_eq_zero {R : Type*} [CommRing R] (P₀ : R[X]) (ℓ m u₀ u₁ : R) :
    (P₀ * C ℓ * (X - C m) * (C u₀ + C u₁ * X)).eval m = 0 := by
  simp

/-- Cancelling a common element of order dividing two transfers the doubled exponent. -/
theorem two_field_transfer_pow_two {G : Type*} [CommGroup G] (l z : G) (e : ℕ)
    (hl : (l ^ e * z) ^ 2 = 1) (hz : z ^ 2 = 1) : l ^ (2 * e) = 1 := by
  simpa only [mul_pow, hz, mul_one, ← pow_mul, Nat.mul_comm e 2] using hl

/-- A matrix of integral relations kills every vector multiplied by its determinant. -/
theorem relation_determinant_annihilates {I A : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup A] (F : (I → ℤ) →+ A) (R : Matrix I I ℤ)
    (hR : ∀ v, F (R.mulVec v) = 0) (v : I → ℤ) : F (R.det • v) = 0 := by
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec] using hR (R.adjugate.mulVec v)

/-- An exponent for a cyclic subgroup and a multiple of its index cover the ambient order. -/
theorem subgroup_saturation_dvd {G : Type*} [Group G] (H : Subgroup G) [IsCyclic H]
    {E D : ℕ} (hE : ∀ x : H, x ^ E = 1) (hD : H.index ∣ D) : Nat.card G ∣ E * D := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  rw [← H.card_mul_index, ← hx]
  exact Nat.mul_dvd_mul (orderOf_dvd_of_pow_eq_one (hE x)) hD

/-- The relaxed height budget has a unique minimizer. A strict root hierarchy costs more. -/
theorem cogentic_two_thirds_floor (a : ℝ) :
    2 / 3 ≤ max (1 - a) (2 * a) ∧
    (max (1 - a) (2 * a) = 2 / 3 ↔ a = 1 / 3) ∧
    ∀ c h : ℝ, 1 - a ≤ h → a + c ≤ h → a < c → 2 / 3 < h := by
  have h₁ := le_max_left (1 - a) (2 * a)
  have h₂ := le_max_right (1 - a) (2 * a)
  refine ⟨by linarith, ⟨fun _ ↦ by linarith, ?_⟩, fun c h hm hc ha ↦ by linarith⟩
  rintro rfl
  norm_num

/-- Brox's parameter choices satisfy the entire strict schedule throughout the delta interval. -/
theorem brox_delta_schedule_valid {δ : ℝ} (hδ : 0 < δ) (hupper : δ ≤ 1 / 100) :
    let a : ℝ := 1 / 3
    let t := a + δ
    let k := a + 2 * δ
    let v := a + 5 * δ / 2
    let b := a + 3 * δ
    let η := a + 4 * δ
    let r := a + 5 * δ
    let c := a + 6 * δ
    let m₀ := 1 - a
    let h := 2 / 3 + 8 * δ
    let g := 1 - b + δ
    a < t ∧ t < k ∧ k < v ∧ v < b ∧ b < η ∧ η < r ∧ r < c ∧ c < m₀ ∧ m₀ < h ∧
    h < 3 / 4 ∧ a + c < h ∧ m₀ < 2 * b ∧ m₀ - v < b ∧ m₀ - b < k ∧ 2 * c < h + b ∧
    η + δ < c ∧ 1 - b < g ∧ g < h ∧ 2 * h + r < 3 ∧ r = h - b := by
  dsimp
  repeat' apply And.intro
  all_goals linarith

/-- The absolute value of a least absolute residue. -/
def centeredAbsResidue (N x : ℕ) : ℕ := min (x % N) (N - x % N)

private def smoothOrbitHit (k : ℕ) : Bool :=
  let r := centeredAbsResidue 529481 (2 ^ k)
  r % 53 == 0 && decide (r ∈ Nat.smoothNumbers 54)

/-- No residue over a full period is both divisible by 53 and supported on primes at most 53. -/
theorem orbit_coverage_counterexample_529481 :
    529481 = 601 * 881 ∧ 2 ^ 275 ≡ 1 [MOD 529481] ∧
    ∀ k < 275, ¬(53 ∣ centeredAbsResidue 529481 (2 ^ k) ∧
      centeredAbsResidue 529481 (2 ^ k) ∈ Nat.smoothNumbers 54) := by
  have horbit : (List.range 275).any smoothOrbitHit = false := by decide +kernel
  refine ⟨by decide, by decide +kernel, ?_⟩
  intro k hk ⟨hd, hs⟩
  have h := List.any_eq_false.mp horbit k (List.mem_range.mpr hk)
  simp [smoothOrbitHit, Nat.mod_eq_zero_of_dvd hd, hs] at h

/-! ### Terminal smoothness, height scaling and Newton lifting -/

/-- Completing the square gives the minimum cost of the terminal smoothness budget. -/
theorem ladder_terminal_cost_le {S z L v H : ℝ} (hS : 0 < S) (hz : 0 < z)
    (hv : S * v ^ 2 = 2 * L) : (H + 4) / 2 + v ≤ L / (S * z) + (z + H + 4) / 2 := by
  have hp := mul_pos hS hz
  have hn := mul_nonneg hS.le (sq_nonneg (z - v))
  have h : ((H + 4) / 2 + v - (z + H + 4) / 2) * (S * z) ≤ L := by nlinarith
  linarith [(le_div_iff₀ hp).2 h]

/-- The degree, factor base and terminal trial budgets force an exponent of at least one third. -/
theorem one_third_exponent_budget {a b e t : ℝ} (he : e ≤ a) (ha : a ≤ t)
    (hb : b ≤ t) (hu : 1 - e - b ≤ t) : 1 / 3 ≤ t := by linarith

/-- A height fixed under scaling by a degree greater than one vanishes. -/
theorem canonical_height_fixed_eq_zero {D h : ℝ} (hD : 1 < D) (hf : D * h = h) : h = 0 := by
  have hz : (D - 1) * h = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (by linarith)

/-- Under the one-step height scaling law, iteration multiplies height by the degree power. -/
theorem canonical_height_iter_scale {X : Type*} (f : X → X) (h : X → ℝ) (D : ℝ)
    (hf : ∀ P, h (f P) = D * h P) (P : X) (n : ℕ) : h (f^[n] P) = D ^ n * h P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hf, ih, pow_succ]
    ring

/-- The Newton update for the inverse of the derivative squares its error. -/
theorem newton_inverse_step {R : Type*} [CommRing R] (b g : R) :
    1 - 2 * b * (g * (2 - 2 * b * g)) = (1 - 2 * b * g) ^ 2 := by ring

/-- One simultaneous root correction gives an explicit error divisible by the squared precision. -/
theorem newton_hensel_root_step {R : Type*} [CommRing R] {A b g r e v : R}
    (hA : A - b ^ 2 = r * e) (hg : 1 - 2 * b * g = r * v) :
    A - (b + (A - b ^ 2) * g) ^ 2 = r ^ 2 * (e * v - e ^ 2 * g ^ 2) := by
  calc
    _ = (A - b ^ 2) * (1 - 2 * b * g) - (A - b ^ 2) ^ 2 * g ^ 2 := by ring
    _ = _ := by rw [hA, hg]; ring

/-! ### The active Legendre witness and the executable squaring chain -/

private def scanChain (N : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | n + 1, x =>
    let d := (x + N - 1).gcd N
    if 1 < d ∧ d < N then some d else scanChain N n (x ^ 2 % N)

/-- Test the base gcd, then the gcd at each level from zero through the two-adic valuation of
the supplied exponent. The scan carries a single residue modulo `N`. -/
def activeSplitScan (N M a : ℕ) : Option ℕ :=
  let d := a.gcd N
  if 1 < d ∧ d < N then some d else
    let (s, u) := Nat.maxPowDvdDiv 2 M
    scanChain N (s + 1) (((a : ZMod N) ^ u).val)

private theorem cast_mod_of_dvd {r N : ℕ} (hr : r ∣ N) (x : ℕ) :
    ((x % N : ℕ) : ZMod r) = x :=
  (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq x N).of_dvd hr)

private theorem separating_gcd {p q N x : ℕ} (hp : 1 < p) (hN : 0 < N)
    (hpN : p ∣ N) (hqN : q ∣ N) (hpx : (x : ZMod p) = 1) (hqx : (x : ZMod q) ≠ 1) :
    1 < (x + N - 1).gcd N ∧ (x + N - 1).gcd N < N := by
  have test {r : ℕ} (hr : r ∣ N) : r ∣ x + N - 1 ↔ (x : ZMod r) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff ..).mpr hr, Nat.cast_one, add_zero, sub_eq_zero]
  have hd := Nat.dvd_gcd ((test hpN).mpr hpx) hpN
  have hle := Nat.gcd_le_right (x + N - 1) hN
  refine ⟨hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hN) hd), hle.lt_of_ne ?_⟩
  intro heq
  have hqd : q ∣ (x + N - 1).gcd N := heq.symm ▸ hqN
  exact hqx ((test hqN).mp (hqd.trans (Nat.gcd_dvd_left ..)))

private theorem scan_of_separation {p q N : ℕ} (hp : 1 < p) (hN : 0 < N)
    (hpN : p ∣ N) (hqN : q ∣ N) {n j x : ℕ} (hj : j < n)
    (hpx : (x : ZMod p) ^ (2 ^ j) = 1) (hqx : (x : ZMod q) ^ (2 ^ j) ≠ 1) :
    ∃ d, scanChain N n x = some d ∧ 1 < d ∧ d < N ∧ d ∣ N := by
  induction n generalizing j x with
  | zero => omega
  | succ n ih =>
    rw [scanChain]
    split
    next hd => exact ⟨_, rfl, hd.1, hd.2, Nat.gcd_dvd_right ..⟩
    next hd =>
      cases j with
      | zero =>
        exact (hd (separating_gcd hp hN hpN hqN (by simpa using hpx) (by simpa using hqx))).elim
      | succ j =>
        have step {r : ℕ} (hr : r ∣ N) :
            ((x ^ 2 % N : ℕ) : ZMod r) ^ (2 ^ j) = (x : ZMod r) ^ (2 ^ (j + 1)) := by
          rw [cast_mod_of_dvd hr, Nat.cast_pow, ← pow_mul, pow_succ']
        exact ih (by omega : j < n) ((step hpN).trans hpx) (fun h ↦ hqx ((step hqN).symm.trans h))

private theorem odd_part_dvd {i s v u : ℕ} (hv : Odd v) (hd : 2 ^ i * v ∣ 2 ^ s * u) :
    v ∣ u :=
  (hv.coprime_two_right.pow_right s).dvd_of_dvd_mul_left ((dvd_mul_left v _).trans hd)

private theorem half_exponent {p i v : ℕ} [hp : Fact p.Prime] (h : p - 1 = 2 ^ (i + 1) * v) :
    p / 2 = 2 ^ i * v := by
  have h' : p - 1 = 2 * (2 ^ i * v) := h.trans (by ring)
  have := hp.out.pos
  omega

private theorem legendre_half_pow {p i v a : ℕ} [Fact p.Prime] (h : p - 1 = 2 ^ (i + 1) * v) :
    (a : ZMod p) ^ (2 ^ i * v) = (legendreSym p a : ZMod p) := by
  simp only [legendreSym.eq_pow, Int.cast_natCast, half_exponent h]

/-- Given a multiple of both local group orders, an active witness yields a proper divisor.
At level `j` the residue is one at `p` and minus one at `q`. Only the proof uses the primes. -/
theorem split_of_active_witness {N M a p q i j s u v w : ℕ} [hp : Fact p.Prime] [Fact q.Prime]
    (hN : 0 < N) (hpN : p ∣ N) (hqN : q ∣ N) (hq : 2 < q)
    (hpM : p - 1 ∣ M) (hqM : q - 1 ∣ M)
    (hpv : p - 1 = 2 ^ (i + 1) * v) (hqw : q - 1 = 2 ^ (j + 1) * w)
    (hM : M = 2 ^ s * u) (hu : Odd u) (hv : Odd v) (hw : Odd w) (hij : i ≤ j)
    (hqa : legendreSym q a = -1) (hpa : ¬p ∣ a) (heq : i = j → legendreSym p a = 1) :
    ∃ d, activeSplitScan N M a = some d ∧ 1 < d ∧ d < N ∧ d ∣ N := by
  have hM0 : M ≠ 0 := hM ▸ mul_ne_zero (by positivity) (fun hz ↦ hu.not_two_dvd_nat (hz ▸ dvd_zero 2))
  have parts := Nat.maxPowDvdDiv_of_pow_mul_eq hM0 hM.symm hu.not_two_dvd_nat
  have hjs : j + 1 ≤ s := by
    change j + 1 ≤ (s, u).1
    rw [← parts]
    exact (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) hM0).mp
      ((dvd_mul_right (2 ^ (j + 1)) w).trans (hqw ▸ hqM))
  have initial {r : ℕ} (hr : r ∣ N) :
      ((((a : ZMod N) ^ u).val : ℕ) : ZMod r) ^ (2 ^ j) = (a : ZMod r) ^ (2 ^ j * u) := by
    rw [← Nat.cast_pow (α := ZMod N), ZMod.val_natCast, cast_mod_of_dvd hr, Nat.cast_pow,
      ← pow_mul, mul_comm u]
  obtain ⟨k, hk⟩ := odd_part_dvd hw (hqw ▸ hM ▸ hqM)
  have hqpow : (a : ZMod q) ^ (2 ^ j * u) = -1 := by
    have hodd : Odd k := (Nat.odd_mul.mp (hk ▸ hu)).2
    rw [hk, ← mul_assoc, pow_mul, legendre_half_pow hqw, hqa, Int.cast_neg, Int.cast_one,
      hodd.neg_one_pow]
  obtain ⟨l, hl⟩ := odd_part_dvd hv (hpv ▸ hM ▸ hpM)
  have hppow : (a : ZMod p) ^ (2 ^ j * u) = 1 := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [hl, ← mul_assoc, pow_mul, legendre_half_pow hpv, heq rfl, Int.cast_one, one_pow]
    · have hd : p - 1 ∣ 2 ^ j * u := hpv ▸ Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hlt) ⟨l, hl⟩
      obtain ⟨t, ht⟩ := hd
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one (mt (ZMod.natCast_eq_zero_iff ..).mp hpa),
        one_pow]
  rw [activeSplitScan]
  split
  next hg => exact ⟨_, rfl, hg.1, hg.2, Nat.gcd_dvd_right ..⟩
  next =>
    rw [parts]
    have : Fact (2 < q) := ⟨hq⟩
    exact scan_of_separation hp.out.one_lt hN hpN hqN (by omega : j < s + 1)
      ((initial hpN).trans hppow) (fun h ↦ ZMod.neg_one_ne_one (((initial hqN).trans hqpow).symm.trans h))

/-- The negative Jacobi symbol at 205 coexists with a squaring chain that gives no split. -/
theorem naive_jacobi_counterexample_205 :
    205 = 5 * 41 ∧ @legendreSym 5 ⟨by decide⟩ 73 = -1 ∧ @legendreSym 41 ⟨by decide⟩ 73 = 1 ∧
    jacobiSym 73 205 = -1 ∧ activeSplitScan 205 40 73 = none := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by decide +kernel⟩

/-! ### Dyadic boxes, interval targets and the inverse graph -/

/-- A product in the dyadic box is determined by its residue as soon as the modulus exceeds
the target. -/
theorem dyadic_mod_iff {N P x y a : ℕ} (hP : N < P) (hx : x < 2 * a)
    (hay : a * y ≤ N) (hy : 0 < y) : x * y % P = N % P ↔ x * y = N := by
  have hbound : x * y < 2 * N := calc
    x * y < (2 * a) * y := Nat.mul_lt_mul_of_pos_right hx hy
    _ ≤ 2 * N := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hay
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (· % P) h⟩
  rw [Nat.mod_eq_of_lt hP] at h
  by_cases hxy : x * y < P
  · rwa [Nat.mod_eq_of_lt hxy] at h
  · rw [Nat.mod_eq_sub_mod (by omega : P ≤ x * y), Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- The floor endpoint for the second coordinate bounds its product with the dyadic scale. -/
theorem dyadic_floor_endpoint_le {N a y : ℕ} (h : y ≤ N / a) : a * y ≤ N :=
  (Nat.mul_le_mul_left a h).trans (Nat.mul_div_le N a)

/-- With the floor endpoint, a congruent product in the dyadic box equals the target. -/
theorem dyadic_mod_iff_of_le_div {N P x y a : ℕ} (hP : N < P) (hx : x < 2 * a)
    (hy : 0 < y) (hfloor : y ≤ N / a) : x * y % P = N % P ↔ x * y = N :=
  dyadic_mod_iff hP hx (dyadic_floor_endpoint_le hfloor) hy

/-- A sum is in the interval exactly when it hits an endpoint band or its halved sum
lies in the recursive interval. The two bands can overlap. -/
theorem interval_halving_step {S z e t L U : ℕ} (hS : S = 2 * z + e) (he : e ≤ t) :
    (L ≤ S ∧ S ≤ U) ↔
    ((L ≤ S ∧ S ≤ U) ∧ (S ≤ L + t ∨ U ≤ S + t)) ∨ (L ≤ 2 * z ∧ 2 * z + t ≤ U) := by
  omega

private theorem translation_quadratic {K : Type*} [Field K] {a b c x y : K}
    (h : x * y = c) (ht : (x + a) * (y + b) = c) : b * x * (x + a) + a * c = 0 := by
  linear_combination x * ht - (x + a) * h

/-- Over any field a nonzero translate meets the nonzero hyperbola in at most two points. -/
theorem hyperbola_translation_card_le_two {K : Type*} [Field K] {a b c : K}
    (hc : c ≠ 0) (ht : (a, b) ≠ (0, 0)) :
    {z : K × K | z.1 * z.2 = c ∧ (z.1 + a) * (z.2 + b) = c}.encard ≤ 2 := by
  classical
  let S := {z : K × K | z.1 * z.2 = c ∧ (z.1 + a) * (z.2 + b) = c}
  change S.encard ≤ 2
  obtain hS | ⟨⟨x₀, y₀⟩, h₀, ht₀⟩ := S.eq_empty_or_nonempty
  · simp [hS]
  have hroot := translation_quadratic h₀ ht₀
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [zero_mul, zero_add] at hroot
    exact ht (Prod.ext ((mul_eq_zero.mp hroot).resolve_right hc) rfl)
  let point (x : K) := (x, c / x)
  have hsub : S ⊆ {point x₀, point (-x₀ - a)} := by
    rintro ⟨x, y⟩ ⟨hxy, htxy⟩
    have hx : x ≠ 0 := fun hx ↦ hc (by simp [← hxy, hx])
    have hy : y = c / x := (eq_div_iff hx).mpr (by simpa [mul_comm] using hxy)
    have roots : b * ((x - x₀) * (x + x₀ + a)) = 0 := by
      linear_combination translation_quadratic hxy htxy - hroot
    rcases mul_eq_zero.mp ((mul_eq_zero.mp roots).resolve_left hb) with h | h
    · exact Or.inl (by rw [hy, sub_eq_zero.mp h])
    · exact Or.inr (by rw [hy, show x = -x₀ - a by linear_combination h]; rfl)
  apply (Set.encard_le_encard hsub).trans
  simpa only [Set.encard_singleton, one_add_one_eq_two] using
    (Set.encard_insert_le ({point (-x₀ - a)} : Set (K × K)) (point x₀))

/-- Translate of the set of all subset sums of a finite indexed family of vectors. -/
def affineBooleanImage {I V : Type*} [AddCommMonoid V] [DecidableEq V]
    (s : Finset I) (g : I → V) (z : V) : Finset V :=
  s.powerset.image fun t ↦ z + ∑ i ∈ t, g i

private theorem affineBooleanImage_insert {I V : Type*} [DecidableEq I] [AddCommMonoid V]
    [DecidableEq V] {i : I} {s : Finset I} (hi : i ∉ s) (g : I → V) (z : V) :
    affineBooleanImage (insert i s) g z =
      affineBooleanImage s g z ∪ (affineBooleanImage s g z).image (· + g i) := by
  simp only [affineBooleanImage, Finset.powerset_insert, Finset.image_union, Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro t ht
  simp only [Function.comp_apply]
  rw [Finset.sum_insert (Finset.notMem_of_mem_powerset_of_notMem ht hi)]
  ac_rfl

/-- An affine Boolean subset-sum image contained in the nonzero hyperbola has at most four
points, in every characteristic and for any number of generators. -/
theorem affine_boolean_image_hyperbola_le_four {I K : Type*} [Field K] [DecidableEq K]
    (s : Finset I) (g : I → K × K) (z : K × K) {c : K} (hc : c ≠ 0)
    (h : ∀ t ∈ affineBooleanImage s g z, t.1 * t.2 = c) :
    (affineBooleanImage s g z).card ≤ 4 := by
  classical
  induction s using Finset.induction with
  | empty => simp [affineBooleanImage]
  | @insert i s hi ih =>
    rw [affineBooleanImage_insert hi] at h ⊢
    have hbase x hx := h x (Finset.mem_union_left _ hx)
    by_cases hg : g i = 0
    · simpa [hg] using ih hbase
    · let D := affineBooleanImage s g z
      have hsub : (D : Set (K × K)) ⊆
          {t | t.1 * t.2 = c ∧ (t.1 + (g i).1) * (t.2 + (g i).2) = c} := by
        intro t ht
        exact ⟨hbase t ht, h (t + g i) (Finset.mem_union_right _
          (Finset.mem_image_of_mem (· + g i) ht))⟩
      have hd := (Set.encard_le_encard hsub).trans (hyperbola_translation_card_le_two hc hg)
      have hcard : D.card ≤ 2 := by exact_mod_cast hd
      calc
        _ ≤ D.card + (D.image (· + g i)).card := Finset.card_union_le ..
        _ ≤ D.card + D.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ 4 := by omega


/-- The unit parameter is the first coordinate of its point on the hyperbola. -/
def inverseGraphPoint {K : Type*} [Field K] (c : K) (x : Kˣ) : K × K := (x, c / x)

private def sumFiber {K : Type*} [Field K] [DecidableEq K] [Fintype Kˣ]
    (c : K) (x y : Kˣ) : Finset (Kˣ × Kˣ) :=
  Finset.univ.filter fun t ↦
    inverseGraphPoint c x + inverseGraphPoint c y = inverseGraphPoint c t.1 + inverseGraphPoint c t.2

/-- Ordered additive energy of the inverse graph. For each ordered first pair, count all
ordered second pairs with the same vector sum. -/
def inverseGraphAddEnergy {K : Type*} [Field K] [DecidableEq K] [Fintype Kˣ] (c : K) : ℕ :=
  ∑ x : Kˣ, ∑ y : Kˣ, (sumFiber c x y).card

private theorem zero_sum_fiber {K : Type*} [Field K] [DecidableEq K] [Fintype Kˣ]
    (c : K) (x : Kˣ) : (sumFiber c x (-x)).card = Fintype.card Kˣ := by
  classical
  have hpoint (t : Kˣ) : inverseGraphPoint c t + inverseGraphPoint c (-t) = 0 := by
    ext <;> simp [inverseGraphPoint, div_neg]
  have hset : sumFiber c x (-x) = Finset.univ.image (fun t : Kˣ ↦ (t, -t)) := by
    ext ⟨u, v⟩
    simp only [sumFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have hf := congrArg Prod.fst (h.symm.trans (hpoint x))
      change (u : K) + v = 0 at hf
      exact ⟨u, Prod.ext rfl (Units.ext (eq_neg_of_add_eq_zero_right hf).symm)⟩
    · rintro ⟨t, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact (hpoint x).trans (hpoint _).symm
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_univ]

private theorem nonzero_sum_fiber {K : Type*} [Field K] [DecidableEq K] [Fintype Kˣ]
    {c : K} (hc : c ≠ 0) (x y : Kˣ) (hneg : y ≠ -x) :
    sumFiber c x y = {(x, y), (y, x)} := by
  classical
  have hsum : (x : K) + y ≠ 0 := fun h ↦ hneg (Units.ext (eq_neg_of_add_eq_zero_right h))
  ext ⟨u, v⟩
  simp only [sumFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    have h₁ : (x : K) + y = u + v := congrArg Prod.fst h
    have h₂ : c / (x : K) + c / y = c / u + c / v := congrArg Prod.snd h
    field_simp at h₂
    have hproducts : ((x : K) + y) * (u * v) = (u + v) * (x * y) := by
      linear_combination h₂
    rw [← h₁] at hproducts
    have hprod := mul_left_cancel₀ hsum hproducts
    have hroot : ((u : K) - x) * (u - y) = 0 := by linear_combination -u.val * h₁ - hprod
    rcases mul_eq_zero.mp hroot with hu | hu
    · have he := sub_eq_zero.mp hu
      exact Or.inl (Prod.ext (Units.ext he) (Units.ext (by linear_combination -he - h₁)))
    · have he := sub_eq_zero.mp hu
      exact Or.inr (Prod.ext (Units.ext he) (Units.ext (by linear_combination -he - h₁)))
  · rintro (h | h)
    · cases h
      rfl
    · cases h
      exact add_comm ..

/-- For odd prime order the zero-sum fibre has size `p - 1`. Away from it each
diagonal pair has multiplicity one and each off-diagonal pair has multiplicity two. -/
theorem inverse_graph_addEnergy {p : ℕ} [Fact p.Prime] (hp : 2 < p) {c : ZMod p} (hc : c ≠ 0) :
    inverseGraphAddEnergy c = 3 * (p - 1) * (p - 2) := by
  classical
  have hrow (x : (ZMod p)ˣ) : ∑ y : (ZMod p)ˣ, (sumFiber c x y).card = 3 * (p - 2) := by
    have hx : x ≠ -x := by
      intro he
      have he' := congrArg (fun t : (ZMod p)ˣ ↦ (t : ZMod p)) he
      have htwo := Ring.two_ne_zero (R := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using hp.ne')
      exact (mul_ne_zero htwo x.ne_zero) (by change (x : ZMod p) = -x at he'; linear_combination he')
    let rest := (Finset.univ.erase (-x)).erase x
    have hrest : ∑ y ∈ rest, (sumFiber c x y).card = rest.card * 2 := by
      calc
        _ = ∑ _y ∈ rest, 2 := by
          apply Finset.sum_congr rfl
          intro y hy
          obtain ⟨hyx, hmem⟩ := Finset.mem_erase.mp hy
          rw [nonzero_sum_fiber hc x y (Finset.mem_erase.mp hmem).1, Finset.card_pair]
          exact fun he ↦ hyx (congrArg Prod.snd he)
        _ = _ := by simp
    have hmem : x ∈ Finset.univ.erase (-x) := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
    have hcard : rest.card = p - 3 := by
      simp only [rest, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card_units]
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-x)), ← Finset.add_sum_erase _ _ hmem,
      zero_sum_fiber, ZMod.card_units, nonzero_sum_fiber hc x x hx, Finset.pair_eq_singleton,
      Finset.card_singleton, hrest, hcard]
    omega
  simp only [inverseGraphAddEnergy, hrow, Finset.sum_const, Finset.card_univ,
    ZMod.card_units, nsmul_eq_mul]
  change (p - 1) * (3 * (p - 2)) = _
  ac_rfl

end ShorResearch.ClassicalFactoringBarriers

open ShorResearch.ClassicalFactoringBarriers

#print axioms perturbation_eval_eq_zero
#print axioms two_field_transfer_pow_two
#print axioms relation_determinant_annihilates
#print axioms subgroup_saturation_dvd
#print axioms cogentic_two_thirds_floor
#print axioms brox_delta_schedule_valid
#print axioms orbit_coverage_counterexample_529481
#print axioms ladder_terminal_cost_le
#print axioms one_third_exponent_budget
#print axioms canonical_height_fixed_eq_zero
#print axioms canonical_height_iter_scale
#print axioms newton_inverse_step
#print axioms newton_hensel_root_step
#print axioms split_of_active_witness
#print axioms naive_jacobi_counterexample_205
#print axioms dyadic_mod_iff
#print axioms dyadic_floor_endpoint_le
#print axioms dyadic_mod_iff_of_le_div
#print axioms interval_halving_step
#print axioms hyperbola_translation_card_le_two
#print axioms affine_boolean_image_hyperbola_le_four
#print axioms inverse_graph_addEnergy
