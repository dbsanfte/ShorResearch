import ShorResearch.ConsecutiveModuliAndProofBarriers
import ShorResearch.ObservableCharacterDuality

/-!
# Factoring wire bounds, additive Fourier amplitudes, and binary block packing

The wire bounds use the folded construction's width and incidence counts. The Fourier
coefficients use a negative phase and division by the modulus. In the packing bounds,
coordinates are numbered from the least significant bit.
-/

namespace ShorResearch

open Finset

/-! ## Factoring and multiplication wire counts -/

theorem factoring_length_guard {a b i j n : ℕ}
    (ha : a < 2 ^ i) (hb : b < 2 ^ j) (h : i + j ≤ n + 1) :
    a * b < 2 ^ (n + 1) := by
  calc
    a * b < 2 ^ i * 2 ^ j := Nat.mul_lt_mul_of_lt_of_lt ha hb
    _ = 2 ^ (i + j) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) h

theorem factoring_bounded_mod_eq {a b N Q : ℕ} (hp : a * b < Q) (ht : N < Q)
    (hc : a * b % Q = N % Q) : a * b = N := by
  simpa only [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt ht] using hc

theorem folded_factoring_sub_four_n {n u F L s : ℕ}
    (hs : s = 2 * n + 2 * u * (u - 1) * F + 2 * u * L)
    (h : u * (u - 1) * F + u * L < n) : s < 4 * n := by
  nlinarith only [hs, h]

theorem rejecting_component_exists {V R : Type*} (ok : V → Prop)
    (miss : V → R → Prop) (bad : ¬ ∀ v, ok v)
    (real : ∀ v r, miss v r → ok v) : ∃ v, ∀ r, ¬ miss v r := by
  obtain ⟨v, hv⟩ := not_forall.mp bad
  exact ⟨v, fun r h => hv (real v r h)⟩

theorem component_incidence_capacity {n D e v : ℕ} (hv : v ≤ e + 1)
    (h : n + 2 * e ≤ D * v) : n + 2 * e ≤ D * (e + 1) :=
  h.trans (Nat.mul_le_mul_left D hv)

theorem one_hot_wire_capacity_iff {n D e : ℕ} (hD : 2 ≤ D) :
    n + 2 * e ≤ D * (e + 1) ↔ n ≤ D + (D - 2) * e := by
  have he := congrArg (fun t : ℕ => t * e) (Nat.sub_add_cancel hD)
  simp only [Nat.add_mul] at he
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- A ternary check encoding the sum of two disjoint singleton flags. -/
def splitBit (a b x : Bool) : Prop :=
  (a && b) = false ∧ x = (a || b)

theorem semiprime_seven_columns_degree_three : ∀ a b c d x y z : Bool,
    (splitBit a b x ∧ splitBit a c y ∧ splitBit b c (!z) ∧ d = ((!x) && (!y))) ↔
    (a.toNat + b.toNat + c.toNat + d.toNat = 1 ∧
      x = (a || b) ∧ y = (a || c) ∧ z = (a || d)) := by
  unfold splitBit
  decide

theorem unrestricted_mult_strict_cut {m W I D g : ℕ} (hW : W = 4 * m + I)
    (hg : m < g + D) (hc : g ≤ 4 * I) : 17 * m + 1 ≤ 4 * W + D := by omega

theorem affine_mult_five_m_cut {m W I D g : ℕ} (hW : W = 4 * m + I)
    (hg : m ≤ g + D) (rankBound : g + I ≤ 2 * I) : 5 * m ≤ W + D := by omega

theorem local_target_factoring_cut {n s D : ℕ}
    (h : 17 * n ≤ 4 * (s + 2 * n) + D) : 9 * n ≤ 4 * s + D := by omega

/-- The two extra base digits cover both the lost bit per modulus and the CRT overhead. -/
theorem folded_factoring_capacity_bound {u k b r n : ℕ}
    (hu : 2 ≤ u) (hpow : 2 ^ k = u) (hb : 2 ≤ b) (hr : r = u * b)
    (hn : n + 1 ≤ u * u * (b - 2)) (hk : k ≤ u) :
    n + 1 + (u - 1) * k ≤ u * (r - 1) := by
  obtain rfl := hpow
  have hroom := congrArg (fun d => 2 ^ k * d) (Nat.sub_add_cancel hb)
  simp only [Nat.mul_add] at hroom
  calc
    _ ≤ 2 ^ k * 2 ^ k * (b - 2) + 2 ^ k * 2 ^ k :=
      Nat.add_le_add hn (Nat.mul_le_mul (Nat.sub_le _ _) hk)
    _ = 2 ^ k * (2 ^ k * (b - 2) + 2 ^ k) := by ring
    _ ≤ 2 ^ k * (r - 1) := Nat.mul_le_mul_left _ (by omega)

/-! ## Normalized Fourier coefficients on cyclic groups -/

noncomputable section Fourier

open ObservableCharacterDuality (cyclicPhase normalizedDft)
open private cyclic_inversion phase_sum from ShorResearch.ObservableCharacterDuality

variable {N r : ℕ} [NeZero N] [NeZero r]

/-- The sum of the absolute values of all normalized additive Fourier coefficients. -/
def zmodL1 (f : ZMod N → ℂ) : ℝ := ∑ h, ‖normalizedDft f h‖

/-- The additive Fourier mass away from the constant character. -/
def zmodL1Nonzero (f : ZMod N → ℂ) : ℝ :=
  ∑ h ∈ univ.erase (0 : ZMod N), ‖normalizedDft f h‖

private theorem dft_sum_mul {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (v : ι → ZMod N → ℂ) (k : ZMod N) :
    normalizedDft (fun x => ∑ i, c i * v i x) k = ∑ i, c i * normalizedDft (v i) k := by
  unfold normalizedDft
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl fun i _ => ?_
  rw [← mul_sum, mul_left_comm]

theorem zmod_fourier_mul_eq_conv (f g : ZMod N → ℂ) (k : ZMod N) :
    normalizedDft (f * g) k = ∑ h, normalizedDft f h * normalizedDft g (k - h) := by
  have expand : f * g = fun x => ∑ h, normalizedDft f h * (cyclicPhase N (h * x) * g x) := by
    funext x
    rw [Pi.mul_apply, ← cyclic_inversion f x, sum_mul]
    simp only [mul_assoc]
  rw [expand, dft_sum_mul]
  apply sum_congr rfl fun h _ => ?_
  congr 1
  unfold normalizedDft
  congr 1
  apply sum_congr rfl fun x _ => ?_
  dsimp only
  rw [mul_comm (cyclicPhase N _) (g x), mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem zmod_wiener_l1_submultiplicative (f g : ZMod N → ℂ) :
    zmodL1 (f * g) ≤ zmodL1 f * zmodL1 g := by
  unfold zmodL1
  simp_rw [zmod_fourier_mul_eq_conv]
  calc
    _ ≤ ∑ k, ∑ h, ‖normalizedDft f h‖ * ‖normalizedDft g (k - h)‖ :=
      sum_le_sum fun k _ => by
        simpa only [norm_mul] using
          norm_sum_le univ (fun h => normalizedDft f h * normalizedDft g (k - h))
    _ = _ := by
      rw [sum_comm, sum_mul]
      apply sum_congr rfl fun h _ => ?_
      rw [← mul_sum]
      exact congrArg (‖normalizedDft f h‖ * ·) ((Equiv.subRight h).sum_comp
        (fun k => ‖normalizedDft g k‖))

/-- Fourier coefficient at orbit frequency `k` of the ambient character indexed by `h`. -/
def orbitKernel (a : ZMod N) (k : ZMod r) (h : ZMod N) : ℂ :=
  normalizedDft (fun t : ZMod r => cyclicPhase N (h * a ^ t.val)) k

/-- Strata 1 and 2 select multiples of `q` and the remaining multiples of `p`. -/
def additiveStratum (p q v : ℕ) : Fin 3 :=
  if q ∣ v then 1 else if p ∣ v then 2 else 0

/-- Nonconstant additive Fourier mass in stratum `i`. -/
def stratumMass (p q : ℕ) (f : ZMod N → ℂ) (i : Fin 3) : ℝ :=
  ∑ h ∈ univ.erase (0 : ZMod N), if additiveStratum p q h.val = i then ‖normalizedDft f h‖ else 0

private theorem stratumMass_weighted (p q : ℕ) (f : ZMod N → ℂ) (B : Fin 3 → ℝ) :
    ∑ i, stratumMass p q f i * B i =
      ∑ h ∈ univ.erase (0 : ZMod N), ‖normalizedDft f h‖ * B (additiveStratum p q h.val) := by
  simp_rw [stratumMass, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem three_stratum_amplitude_transfer (p q : ℕ) (f : ZMod N → ℂ) (a : ZMod N) (k : ZMod r)
    (hk : k ≠ 0) (B : Fin 3 → ℝ)
    (hs : ∀ h : ZMod N, h ≠ 0 → ‖orbitKernel a k h‖ ≤ B (additiveStratum p q h.val)) :
    ‖normalizedDft (fun t : ZMod r => f (a ^ t.val)) k‖ ≤ ∑ i, stratumMass p q f i * B i := by
  have expand : (fun t : ZMod r => f (a ^ t.val)) =
      fun t => ∑ h, normalizedDft f h * cyclicPhase N (h * a ^ t.val) :=
    funext fun t => (cyclic_inversion f (a ^ t.val)).symm
  have hz : orbitKernel a k 0 = 0 := by
    simp only [orbitKernel, normalizedDft, zero_mul, AddChar.map_zero_eq_one, one_mul,
      ← mul_neg, phase_sum, neg_eq_zero, ite_eq_right hk, mul_zero]
  rw [expand, dft_sum_mul]
  change ‖∑ h, normalizedDft f h * orbitKernel a k h‖ ≤ _
  rw [← sum_erase_add univ _ (mem_univ (0 : ZMod N)), hz, mul_zero, add_zero, stratumMass_weighted]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hs h (mem_erase.mp hh).1) (norm_nonneg _)

theorem coarse_l1_amplitude_bound (p q : ℕ) (f : ZMod N → ℂ) (a : ZMod N) (k : ZMod r)
    (hk : k ≠ 0) (B : Fin 3 → ℝ) (M : ℝ) (hM : ∀ i, B i ≤ M)
    (hs : ∀ h : ZMod N, h ≠ 0 → ‖orbitKernel a k h‖ ≤ B (additiveStratum p q h.val)) :
    ‖normalizedDft (fun t : ZMod r => f (a ^ t.val)) k‖ ≤ zmodL1Nonzero f * M := by
  have bound := three_stratum_amplitude_transfer p q f a k hk (fun _ => M)
    (fun h hh => (hs h hh).trans (hM _))
  rw [stratumMass_weighted] at bound
  simpa only [← sum_mul, zmodL1Nonzero] using bound

private theorem star_phase (x : ZMod N) : star (cyclicPhase N x) = cyclicPhase N (-x) :=
  (AddChar.map_neg_eq_conj (cyclicPhase N) x).symm

private theorem phase_pair_sum (x y : ZMod N) :
    ∑ h, cyclicPhase N (h * x) * star (cyclicPhase N (h * y)) =
      if x = y then (N : ℂ) else 0 := by
  simp only [star_phase, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub, phase_sum,
    sub_eq_zero]

/-- Sum first over the ambient frequencies in a weighted sum of character rows. -/
private theorem sum_weighted_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (z : ℂ) (F : ι → κ → ℂ) (c : ι → ℂ) (g : κ → ℂ) :
    ∑ h, (z * ∑ t, F t h * c t) * g h = z * ∑ t, (∑ h, F t h * g h) * c t := by
  calc
    _ = z * ∑ h, ∑ t, F t h * g h * c t := by
      rw [mul_sum]
      apply sum_congr rfl fun h _ => ?_
      rw [mul_assoc, sum_mul]
      exact congrArg (z * ·) (sum_congr rfl fun t _ => mul_right_comm (F t h) (c t) (g h))
    _ = _ := by rw [sum_comm]; simp_rw [sum_mul]

/-- Injectivity makes the ambient character sum diagonal in the orbit index. The remaining
period character sum is diagonal in the two row frequencies, with squared row norm `N / r`. -/
theorem orbit_kernel_row_orthogonality (a : ZMod N)
    (hinj : Function.Injective (fun t : ZMod r => a ^ t.val)) (k l : ZMod r) :
    ∑ h, orbitKernel a k h * star (orbitKernel a l h) =
      if k = l then (N : ℂ) / (r : ℂ) else 0 := by
  have project (s : ZMod r) :
      ∑ h, orbitKernel a k h * star (cyclicPhase N (h * a ^ s.val)) =
        (r : ℂ)⁻¹ * ((N : ℂ) * cyclicPhase r (-(s * k))) := by
    unfold orbitKernel normalizedDft
    rw [sum_weighted_rows]
    simp only [phase_pair_sum, hinj.eq_iff, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  have adj (h : ZMod N) : star (orbitKernel a l h) =
      (r : ℂ)⁻¹ * ∑ s : ZMod r, star (cyclicPhase N (h * a ^ s.val)) * cyclicPhase r (s * l) := by
    simp only [orbitKernel, normalizedDft, star_mul', star_sum, star_inv₀, star_natCast,
      star_phase, neg_neg]
  have combine (s : ZMod r) :
      ((r : ℂ)⁻¹ * ((N : ℂ) * cyclicPhase r (-(s * k)))) * cyclicPhase r (s * l) =
        ((r : ℂ)⁻¹ * N) * cyclicPhase r (s * (l - k)) := by
    rw [mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul, mul_assoc, mul_sub, sub_eq_neg_add]
  calc
    _ = ∑ h, ((r : ℂ)⁻¹ * ∑ s : ZMod r,
        star (cyclicPhase N (h * a ^ s.val)) * cyclicPhase r (s * l)) * orbitKernel a k h := by
      apply sum_congr rfl fun h _ => ?_
      rw [← adj, mul_comm]
    _ = _ := by
      rw [sum_weighted_rows]
      simp_rw [mul_comm (star _) (orbitKernel _ _ _), project, combine]
      rw [← mul_sum, phase_sum]
      by_cases hkl : k = l
      · subst l
        simp [NeZero.ne (r : ℂ), div_eq_mul_inv, mul_comm]
      · simp [hkl, sub_ne_zero.mpr (Ne.symm hkl)]

end Fourier

/-! ## Packing disjoint blocks of congruent binary words -/

open ConsecutiveModuliAndProofBarriers (binaryVal)

private theorem sum_block_cards_le {m t : ℕ} (S : Fin t → Finset (Fin m))
    (disj : (Set.univ : Set (Fin t)).PairwiseDisjoint S) : ∑ j, (S j).card ≤ m := by
  rw [← card_biUnion (by simpa using disj)]
  simpa using card_le_univ (univ.biUnion S)

theorem disjoint_block_congruence_packing {m t r w : ℕ} (S : Fin t → Finset (Fin m))
    (disj : (Set.univ : Set (Fin t)).PairwiseDisjoint S)
    (dist : ∀ x y : Fin m → Bool, x ≠ y → binaryVal x ≡ binaryVal y [MOD r] →
      w ≤ (univ.filter (fun i => x i ≠ y i)).card)
    (pairs : ∀ j, ∃ x y : Fin m → Bool, x ≠ y ∧ binaryVal x ≡ binaryVal y [MOD r] ∧
      (univ.filter (fun i => x i ≠ y i)) ⊆ S j) : t * w ≤ m := by
  calc
    t * w = ∑ _ : Fin t, w := by simp
    _ ≤ ∑ j, (S j).card := by
      apply sum_le_sum fun j _ => ?_
      obtain ⟨x, y, hxy, hc, hS⟩ := pairs j
      exact (dist x y hxy hc).trans (card_le_card hS)
    _ ≤ m := sum_block_cards_le S disj

theorem packing_cap_fifteen {m t w : ℕ} (hpack : t * w ≤ m) (hw : m < 16 * w) :
    t ≤ 15 := by
  by_contra! h
  have := Nat.mul_le_mul_right w h
  omega

theorem packing_cap_eleven {m t w : ℕ} (hpack : t * w ≤ m) (hw : m < 12 * w) :
    t ≤ 11 := by
  by_contra! h
  have := Nat.mul_le_mul_right w h
  omega

/-- A varying binary coordinate separates exactly two of the three unordered pairs. -/
theorem three_words_pairwise_hamming_le_two_card {m : ℕ} (x y z : Fin m → Bool)
    (S : Finset (Fin m)) (outside : ∀ i ∉ S, x i = y i ∧ y i = z i) :
    (univ.filter (fun i => x i ≠ y i)).card + (univ.filter (fun i => y i ≠ z i)).card +
      (univ.filter (fun i => x i ≠ z i)).card ≤ 2 * S.card := by
  simp only [card_filter, ← sum_add_distrib]
  calc
    _ ≤ ∑ i : Fin m, if i ∈ S then 2 else 0 := by
      apply sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        cases x i <;> cases y i <;> cases z i <;> decide
      · obtain ⟨hxy, hyz⟩ := outside i hi
        simp [hi, hxy, hyz]
    _ = 2 * S.card := by simp [Nat.mul_comm]

/-- Each block supplies three distinct words in one residue class, agreeing off the block.
Their combined pairwise distances charge each coordinate at most twice. -/
theorem packing_cap_seven_nonstab {m t r w : ℕ} (S : Fin t → Finset (Fin m))
    (disj : (Set.univ : Set (Fin t)).PairwiseDisjoint S)
    (dist : ∀ x y : Fin m → Bool, x ≠ y → binaryVal x ≡ binaryVal y [MOD r] →
      w ≤ (univ.filter (fun i => x i ≠ y i)).card)
    (triples : ∀ j, ∃ x y z : Fin m → Bool, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      binaryVal x ≡ binaryVal y [MOD r] ∧ binaryVal y ≡ binaryVal z [MOD r] ∧
      ∀ i ∉ S j, x i = y i ∧ y i = z i) :
    3 * t * w ≤ 2 * m ∧ (m < 12 * w → t ≤ 7) := by
  have block (j : Fin t) : 3 * w ≤ 2 * (S j).card := by
    obtain ⟨x, y, z, hxy, hyz, hxz, cxy, cyz, outside⟩ := triples j
    calc
      3 * w = w + w + w := by omega
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add (dist x y hxy cxy) (dist y z hyz cyz))
        (dist x z hxz (cxy.trans cyz))
      _ ≤ _ := three_words_pairwise_hamming_le_two_card x y z (S j) outside
  have pack : 3 * t * w ≤ 2 * m := calc
    3 * t * w = ∑ _ : Fin t, 3 * w := by simp [Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ ∑ j, 2 * (S j).card := sum_le_sum fun j _ => block j
    _ ≤ 2 * m := by rw [← mul_sum]; exact Nat.mul_le_mul_left 2 (sum_block_cards_le S disj)
  refine ⟨pack, fun hw => ?_⟩
  by_contra! h
  have := Nat.mul_le_mul_right w h
  rw [Nat.mul_assoc] at pack
  omega

end ShorResearch
