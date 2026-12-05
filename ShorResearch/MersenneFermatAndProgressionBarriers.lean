import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace ShorResearch.MersenneFermatAndProgressionBarriers

open Finset

/-! ## Fermat support and the two block congruences -/

/-- Place the same word in the high and low blocks of width `n`. -/
def fermatDup (n u : ℕ) : ℕ := u * 2 ^ n + u

/-- Multiples of the Fermat period in the register of size `(2 ^ n) ^ 2`. -/
def fermatCoset (n : ℕ) : Finset ℕ :=
  (range ((2 ^ n) ^ 2)).filter (fun x => 2 ^ n + 1 ∣ x)

/-- Walsh sign from the parity of the common set bits below position `n`. -/
def walshBitSign (n v u : ℕ) : ℤ :=
  (-1) ^ ((range n).filter (fun i => v.testBit i && u.testBit i)).card

/-- The Fermat multiples in the register are indexed by all words of width `n`. -/
theorem fermat_mul_lt_sq_iff (n u : ℕ) :
    u * (2 ^ n + 1) < (2 ^ n) ^ 2 ↔ u < 2 ^ n := by
  have hp : 0 < 2 ^ n := by positivity
  constructor
  · intro h
    by_contra! hu
    nlinarith [Nat.mul_le_mul_right (2 ^ n + 1) hu]
  · intro hu
    nlinarith [Nat.mul_le_mul_right (2 ^ n + 1) (show u + 1 ≤ 2 ^ n from hu)]

/-- The Fermat support is the diagonal of the two binary blocks. -/
theorem fermat_coset_eq_image_dup (n : ℕ) :
    fermatCoset n = (range (2 ^ n)).image (fermatDup n) := by
  ext x
  simp only [fermatCoset, mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hx, u, rfl⟩
    rw [Nat.mul_comm] at hx
    exact ⟨u, (fermat_mul_lt_sq_iff n u).mp hx, by unfold fermatDup; ring⟩
  · rintro ⟨u, hu, rfl⟩
    rw [show fermatDup n u = u * (2 ^ n + 1) by simp [fermatDup, Nat.mul_add]]
    exact ⟨(fermat_mul_lt_sq_iff n u).mpr hu, dvd_mul_left _ _⟩

/-- The diagonal contains one support point per word of width `n`. -/
theorem fermat_coset_card (n : ℕ) : (fermatCoset n).card = 2 ^ n := by
  rw [fermat_coset_eq_image_dup, card_image_of_injective, card_range]
  intro u v h
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (2 ^ n))
    (by simpa only [Nat.mul_succ, fermatDup] using h)

private theorem fermat_dup_div (n u : ℕ) (hu : u < 2 ^ n) : fermatDup n u / 2 ^ n = u := by
  have hp : 0 < 2 ^ n := by positivity
  simp [fermatDup, Nat.mul_comm u (2 ^ n), Nat.mul_add_div hp, Nat.div_eq_of_lt hu]

private theorem fermat_dup_mod (n u : ℕ) (hu : u < 2 ^ n) : fermatDup n u % 2 ^ n = u := by
  simp [fermatDup, Nat.mod_eq_of_lt hu]

/-- Bitwise XOR of two diagonal words duplicates the XOR of their low blocks. -/
theorem fermat_dup_xor_closed (n u v : ℕ) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    fermatDup n u ^^^ fermatDup n v = fermatDup n (u ^^^ v) := by
  have h := Nat.mod_add_div (fermatDup n u ^^^ fermatDup n v) (2 ^ n)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, fermat_dup_div n u hu, fermat_dup_div n v hv,
    fermat_dup_mod n u hu, fermat_dup_mod n v hv] at h
  simpa only [fermatDup, Nat.add_comm, Nat.mul_comm] using h.symm

/-- Every diagonal Walsh mask contributes sign `+1` at every Fermat support point. -/
theorem fermat_diagonal_walsh_perfect_bias (n v : ℕ) :
    (∑ x ∈ fermatCoset n, walshBitSign n v (x / 2 ^ n) * walshBitSign n v (x % 2 ^ n)) =
      (2 ^ n : ℤ) := by
  calc
    _ = ∑ _x ∈ fermatCoset n, (1 : ℤ) := by
      apply sum_congr rfl
      intro x hx
      rw [fermat_coset_eq_image_dup] at hx
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      rw [fermat_dup_div n u (mem_range.mp hu), fermat_dup_mod n u (mem_range.mp hu)]
      simp [walshBitSign, ← mul_pow]
    _ = _ := by simp [fermat_coset_card]

/-- The high block has weight `+1` modulo the Mersenne period and `-1` modulo its Fermat twin. -/
theorem mersenne_fermat_block_congruence (n u v : ℕ) :
    ((u : ℤ) * 2 ^ n + v ≡ (u : ℤ) + v [ZMOD (2 ^ n - 1 : ℤ)]) ∧
    ((u : ℤ) * 2 ^ n + v ≡ (v : ℤ) - u [ZMOD (2 ^ n + 1 : ℤ)]) := by
  constructor <;> apply Int.modEq_iff_dvd.mpr <;> exact ⟨-(u : ℤ), by ring⟩

/-- At the wider Shor register the Fermat support has exactly `4 * 2 ^ n - 3` points. -/
theorem fermat_wide_coset_card (n : ℕ) (hn : 2 ≤ n) :
    ((range (4 * (2 ^ n) ^ 2)).filter (fun x => 2 ^ n + 1 ∣ x)).card = 4 * 2 ^ n - 3 := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (show 0 < 2 ^ n by positivity)
  have hB : 4 ≤ b + 1 := hb ▸ (Nat.pow_le_pow_right Nat.zero_lt_two hn : 2 ^ 2 ≤ 2 ^ n)
  have hwidth : 4 * (b + 1) ^ 2 = ((b + 1 + 1) * (4 * b) + 3) + 1 := by ring
  rw [hb, hwidth, ← Nat.count_eq_card_filter_range, Nat.count_succ',
    Nat.count_eq_card_filter_range, Nat.card_multiples, Nat.mul_add_div (by omega : 0 < b + 1 + 1),
    Nat.div_eq_of_lt (by omega : 3 < b + 1 + 1)]
  simp
  omega

/-! ## Prime products for resonant periods -/

/-- Product of the Mersenne numbers with exponents from one through `K`. -/
def mersenneProd (K : ℕ) : ℕ := ∏ k ∈ Icc 1 K, (2 ^ k - 1)

/-- The product of distinct resonant primes divides the product of the tested Mersenne numbers. -/
theorem resonant_primes_dvd_mersenne_prod (S : Finset ℕ) (K : ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p)
    (hk : ∀ p ∈ S, ∃ k ∈ Icc 1 K, p ∣ 2 ^ k - 1) :
    (∏ p ∈ S, p) ∣ mersenneProd K := by
  apply prod_primes_dvd _ (fun p h => (hp p h).prime)
  intro p h
  obtain ⟨k, hmem, hdvd⟩ := hk p h
  exact hdvd.trans (dvd_prod_of_mem (fun j : ℕ => 2 ^ j - 1) hmem)

private theorem mersenne_factor_pos {K k : ℕ} (hk : k ∈ Icc 1 K) : 0 < 2 ^ k - 1 := by
  exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt (mem_Icc.mp hk).1))

/-- Bounding each Mersenne factor by its power of two gives the triangular exponent. -/
theorem mersenne_prod_lt_pow_tri (K : ℕ) (hK : 0 < K) :
    mersenneProd K < 2 ^ (K * (K + 1) / 2) := by
  calc
    mersenneProd K < ∏ k ∈ Icc 1 K, 2 ^ k := by
      apply prod_lt_prod_of_nonempty₀ (fun _ hk => mersenne_factor_pos hk)
      · exact fun k _ => Nat.sub_lt (by positivity) Nat.zero_lt_one
      · exact ⟨1, mem_Icc.mpr ⟨le_rfl, hK⟩⟩
    _ = 2 ^ (∑ k ∈ Icc 1 K, k) := prod_pow_eq_pow_sum _ _ _
    _ = 2 ^ (K * (K + 1) / 2) := by
      have hsum := sum_range_eq_add_Ico (fun k : ℕ => k) (Nat.succ_pos K)
      rw [sum_range_id, Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc] at hsum
      simp only [zero_add, Nat.add_sub_cancel] at hsum
      rw [← hsum, Nat.mul_comm (K + 1) K]

/-- A common lower bound on the factors bounds how many distinct primes can resonate. -/
theorem resonant_prime_count_bound (M K : ℕ) (S : Finset ℕ) (hK : 0 < K)
    (hm : ∀ p ∈ S, M / 2 < p) (hd : (∏ p ∈ S, p) ∣ mersenneProd K) :
    (M / 2) ^ S.card < 2 ^ (K * (K + 1) / 2) := by
  calc
    (M / 2) ^ S.card = ∏ _p ∈ S, M / 2 := by simp
    _ ≤ ∏ p ∈ S, p := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp => (hm p hp).le)
    _ ≤ mersenneProd K := Nat.le_of_dvd (prod_pos fun _ hk => mersenne_factor_pos hk) hd
    _ < _ := mersenne_prod_lt_pow_tri K hK

/-! ## Progressions of class-group centers -/

/-- Over a full period, a character sum is the period on characters trivial at the generator
and vanishes on the other characters. -/
theorem progression_char_sum_eq_ite {G : Type*} [Group G]
    (c : G →* ℂ) (g : G) (K : ℕ) :
    (∑ j ∈ range (orderOf g), c (g ^ (K + j))) = if c g = 1 then (orderOf g : ℂ) else 0 := by
  classical
  simp_rw [pow_add, map_mul, map_pow, ← mul_sum]
  split_ifs with h
  · simp [h]
  · have hroot : (c g) ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
    have hgeom := geom_sum_mul (c g) (orderOf g)
    rw [hroot, sub_self, mul_eq_zero] at hgeom
    simp [hgeom.resolve_right (sub_ne_zero.mpr h)]

/-- Translating a finite family of words along a full period multiplies its character sum
by the character sum of the progression, counting every word index. -/
theorem progression_words_char_sum {G : Type*} [Group G] {I : Type*}
    (S : Finset I) (w : I → G) (c : G →* ℂ) (g : G) (K : ℕ) :
    (∑ j ∈ range (orderOf g), ∑ i ∈ S, c (g ^ (K + j) * w i)) =
      (if c g = 1 then (orderOf g : ℂ) else 0) * (∑ i ∈ S, c (w i)) := by
  simp_rw [map_mul, ← mul_sum, ← sum_mul, progression_char_sum_eq_ite]

/-- A principal generator of norm strictly below `N` has zero quadratic coefficient. -/
theorem trap_principal_gen_rational (N : ℕ) (x z : ℤ)
    (h : x ^ 2 + (N : ℤ) * z ^ 2 < N) : z = 0 := by
  by_contra hz
  have hzsq : (1 : ℤ) ≤ z ^ 2 := sq_pos_iff.mpr hz
  nlinarith [sq_nonneg x, mul_le_mul_of_nonneg_left hzsq (Int.natCast_nonneg N)]

/-- Twice the total variation distance from uniform over one cycle of length `d` after
`R = q * d + s` progression steps, with `s` residues visited once more than the others. -/
theorem progression_tv_distance_formula (R q d s : ℕ) (hR : R = q * d + s)
    (hd : 0 < d) (hpos : 0 < R) (hs : s < d) :
    ((d : ℚ) - s) * |(q : ℚ) / R - 1 / d| + (s : ℚ) * |((q : ℚ) + 1) / R - 1 / d| =
      2 * s * ((d : ℚ) - s) / (d * (R : ℚ)) := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hpos' : (0 : ℚ) < R := by exact_mod_cast hpos
  have hs' : (s : ℚ) < d := by exact_mod_cast hs
  have hR' : (R : ℚ) = q * d + s := by exact_mod_cast hR
  have hlo : (q : ℚ) / R ≤ 1 / d := (div_le_div_iff₀ hpos' hd').mpr (by linarith)
  have hhi : (1 : ℚ) / d ≤ (q + 1) / R := (div_le_div_iff₀ hd' hpos').mpr (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hlo), abs_of_nonneg (sub_nonneg.mpr hhi)]
  field_simp
  rw [hR']
  ring

#print axioms fermat_mul_lt_sq_iff
#print axioms fermat_coset_eq_image_dup
#print axioms fermat_coset_card
#print axioms fermat_dup_xor_closed
#print axioms fermat_diagonal_walsh_perfect_bias
#print axioms mersenne_fermat_block_congruence
#print axioms fermat_wide_coset_card
#print axioms resonant_primes_dvd_mersenne_prod
#print axioms mersenne_prod_lt_pow_tri
#print axioms resonant_prime_count_bound
#print axioms progression_char_sum_eq_ite
#print axioms progression_words_char_sum
#print axioms trap_principal_gen_rational
#print axioms progression_tv_distance_formula

end ShorResearch.MersenneFermatAndProgressionBarriers
