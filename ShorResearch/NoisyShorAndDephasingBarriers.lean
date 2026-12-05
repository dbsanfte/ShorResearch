import ShorResearch.AboveHalfAndLinearReadout
import ShorResearch.QuantumMagicAndXorEnergyBarriers

/-!
# Noise bounds for Shor readout and pre-QFT coherence

The squared Walsh bias on each nonempty support is the chi-square divergence of
a one-row parity readout. This identifies the spectrum controlled by the public
dither theorem. Before the QFT, depolarization damps each off-diagonal pair
according to its Hamming distance and averages over flips of the equal bits.
-/

namespace ShorResearch

open Finset
open AboveHalfAndLinearReadout SingleWalshReadout ReadoutPhaseTransition
open QuantumMagicAndXorEnergyBarriers (bitWord bitXor)

noncomputable section

/-- The weight enumerator of the squared BSC multipliers on all Walsh supports. -/
theorem bsc_walsh_weight_binom_identity (m : ℕ) (e : ℝ) :
    ∑ w ∈ range (m + 1), (m.choose w : ℝ) * (1 - 2 * e) ^ (2 * w) =
      (1 + (1 - 2 * e) ^ 2) ^ m := by
  rw [add_comm 1, add_pow]
  simp only [one_pow, mul_one, ← pow_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Squaring the positive base gives the algebraic dither threshold test. -/
theorem bsc_dithered_chisq_threshold_lt_one (e : ℝ)
    (h : (1 + (1 - 2 * e) ^ 2) ^ 2 < 2) :
    (1 + (1 - 2 * e) ^ 2) / Real.sqrt 2 < 1 := by
  rw [div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt h

/-- An exact rational crossover witness for the dithered upper bound. -/
theorem bsc_dithered_threshold_witness :
    (1 + (1 - 2 * (17821 / 100000 : ℝ)) ^ 2) / Real.sqrt 2 < 1 := by
  apply bsc_dithered_chisq_threshold_lt_one
  norm_num

/-- A uniform upper bound on nonconstant squared biases gives the weighted
Walsh bound. Only the nonnegativity of the BSC weights is needed. -/
theorem bsc_dithered_chisq_collapse_bound (m : ℕ) (e C : ℝ) (spec : Finset ℕ → ℝ)
    (hC : ∀ S ∈ (range m).powerset.erase ∅, spec S ≤ C) :
    ∑ S ∈ (range m).powerset.erase ∅, ((1 - 2 * e) ^ 2) ^ S.card * spec S ≤
      C * ((1 + (1 - 2 * e) ^ 2) ^ m - 1) := by
  let q := (1 - 2 * e) ^ 2
  have full : (∑ S ∈ (range m).powerset, q ^ S.card) = (1 + q) ^ m := by
    simpa using (prod_one_add (f := fun _ : ℕ => q) (range m)).symm
  rw [← add_sum_erase _ _ (empty_mem_powerset (range m))] at full
  simp only [card_empty, pow_zero] at full
  calc
    _ ≤ ∑ S ∈ (range m).powerset.erase ∅, q ^ S.card * C :=
      sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hC S hS) (pow_nonneg (sq_nonneg _) _)
    _ = _ := by rw [← sum_mul, eq_sub_of_add_eq' full, mul_comm]

/-- At width twice the order scale, the divisor-count bound has a single
exponential base, with the square root of two coming from the denominator. -/
theorem bsc_dithered_chisq_collapse_bound_two_mul (n : ℕ) (e d : ℝ) (hd : 0 ≤ d) :
    (4 * d / (2 : ℝ) ^ n) * ((1 + (1 - 2 * e) ^ 2) ^ (2 * n) - 1) ≤
      4 * d * ((1 + (1 - 2 * e) ^ 2) / Real.sqrt 2) ^ (2 * n) := by
  rw [div_pow, pow_mul (Real.sqrt 2), Real.sq_sqrt (by norm_num)]
  calc
    _ ≤ (4 * d / (2 : ℝ) ^ n) * (1 + (1 - 2 * e) ^ 2) ^ (2 * n) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
    _ = _ := by ring

/-- Squared Walsh bias averaged over the subgroup dither and the odd order window. -/
def ditheredShorWalshSpectrum (n : ℕ) (S : Finset ℕ) : ℝ :=
  (1 / ((oddOrders n).card : ℝ)) * ∑ r ∈ oddOrders n,
    (∑ j ∈ range (4 * 2 ^ n), walshBias (2 * n)
      (translatedLaw (2 * n) (shorOrderLaw (2 * n) r)
        (j * (2 ^ (2 * n - (n + 2)) : ℕ))) S ^ 2) / (4 * (2 : ℝ) ^ n)

private theorem translated_shor_mass (m r : ℕ) (b : ZMod (2 ^ m)) :
    ∑ x ∈ range (2 ^ m), translatedLaw m (shorOrderLaw m r) b x = 1 := by
  let Q := 2 ^ m
  have grid (f : ZMod Q → ℝ) : ∑ x ∈ range Q, f (x : ZMod Q) = ∑ z, f z := by
    apply sum_bij' (s := range Q) (t := univ) (fun x _ => (x : ZMod Q)) (fun z _ => z.val)
    · exact fun _ _ => mem_univ _
    · exact fun z _ => mem_range.mpr z.val_lt
    · exact fun _ hx => ZMod.val_natCast_of_lt (mem_range.mp hx)
    · exact fun z _ => ZMod.natCast_zmod_val z
    · intros; rfl
  let p (z : ZMod Q) := shorOrderLaw m r z.val
  calc
    _ = ∑ z, p (z + b) := grid fun z => p (z + b)
    _ = ∑ z, p z := Equiv.sum_comp (Equiv.addRight b) p
    _ = ∑ x ∈ range Q, p (x : ZMod Q) := (grid p).symm
    _ = ∑ x ∈ range Q, shorOrderLaw m r x :=
      sum_congr rfl fun x hx => congrArg (shorOrderLaw m r) (ZMod.val_natCast_of_lt (mem_range.mp hx))
    _ = 1 := ScatteredReadout.shorProb_sum_eq_one _ (by positivity : 0 < 2 ^ m)

open scoped Matrix

/-- The one-row parity matrix for a support turns the public H46 readout
bound into a per-support bound on the actual translated Shor law. -/
theorem dithered_shor_walsh_spectrum_le {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ}
    (hS : S ∈ (range (2 * n)).powerset.erase ∅) :
    ditheredShorWalshSpectrum n S ≤ 4 * maxDivisorCount (2 ^ (2 * n)) / (2 : ℝ) ^ n := by
  obtain ⟨hne, hsub⟩ := mem_erase.mp hS
  have hs := mem_powerset.mp hsub
  let A : Matrix (Fin 1) (Fin (2 * n)) (ZMod 2) := fun _ i => if i.val ∈ S then 1 else 0
  have row (v : Fin 1 → ZMod 2) (i : Fin (2 * n)) :
      (v ᵥ* A) i = if i.val ∈ S then v 0 else 0 := by
    simp [Matrix.vecMul, dotProduct, A, mul_ite]
  have inj : Function.Injective (fun v => v ᵥ* A) := by
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hne
    let i : Fin (2 * n) := ⟨j, mem_range.mp (hs hj)⟩
    intro u v h
    have huv : (u ᵥ* A) i = (v ᵥ* A) i := congrFun h i
    rw [row, row, ite_eq_left hj, ite_eq_left hj] at huv
    exact funext fun k => (Subsingleton.elim 0 k) ▸ huv
  let oneRow : Fin 1 → ZMod 2 := fun _ => 1
  have support : paritySupport (oneRow ᵥ* A) = S := by
    ext j
    simp only [paritySupport, mem_map, mem_filter, mem_univ, true_and, row]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_contra h
      exact hi (ite_eq_right h)
    · intro hj
      exact ⟨⟨j, mem_range.mp (hs hj)⟩, by simp [hj, oneRow], rfl⟩
  have onlyRow : (univ.erase (0 : Fin 1 → ZMod 2)) = {oneRow} := by decide
  have chi (r : ℕ) (b : ZMod (2 ^ (2 * n))) :
      linearChiSq (translatedLaw (2 * n) (shorOrderLaw (2 * n) r) b) A =
        walshBias (2 * n) (translatedLaw (2 * n) (shorOrderLaw (2 * n) r) b) S ^ 2 := by
    rw [linearChiSq_eq_sum_walshBias_sq _ (translated_shor_mass _ _ _) A,
      onlyRow, sum_singleton, support]
  simpa only [ditheredShorWalshSpectrum, chi, pow_one,
    show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using
    dithered_linearSubspace_half_density_mean_chiSq hn A inj

/-- The dithered Shor spectrum satisfies both the exact nonempty-support bound
and its exponential estimate. -/
theorem bsc_dithered_shor_chisq_collapse_bound {n : ℕ} (hn : 2 ≤ n) (e : ℝ) :
    let q := (1 - 2 * e) ^ 2
    let d : ℝ := maxDivisorCount (2 ^ (2 * n))
    let bound := (4 * d / (2 : ℝ) ^ n) * ((1 + q) ^ (2 * n) - 1)
    (∑ S ∈ (range (2 * n)).powerset.erase ∅, q ^ S.card * ditheredShorWalshSpectrum n S) ≤
        bound ∧ bound ≤ 4 * d * ((1 + q) / Real.sqrt 2) ^ (2 * n) :=
  ⟨bsc_dithered_chisq_collapse_bound _ e _ _ (fun _ hS => dithered_shor_walsh_spectrum_le hn hS),
    bsc_dithered_chisq_collapse_bound_two_mul n e _ (Nat.cast_nonneg _)⟩

/-- Hamming weight of a bit word. -/
def wt {m : ℕ} (u : bitWord m) : ℕ := (univ.filter fun i => u i = true).card

/-- Number of common set bits, used as the exponent of the Pauli sign. -/
def dot {m : ℕ} (v x : bitWord m) : ℕ := wt fun i => v i && x i

/-- A nonzero shift below the minimum distance cannot join two points of the code. -/
theorem preqft_linear_distance_pauli_vanish {m w : ℕ} (C : Finset (bitWord m))
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → w < wt (bitXor x y))
    (u v : bitWord m) (hu : u ≠ fun _ => false) (hw : wt u ≤ w) :
    (∑ x ∈ C, if bitXor x u ∈ C then (-1 : ℝ) ^ dot v x else 0) / C.card = 0 := by
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro x hx
  apply ite_eq_right
  intro hxu
  have cancel : bitXor x (bitXor x u) = u := by
    funext i
    simp only [bitXor]
    cases x i <;> cases u i <;> rfl
  have ne : x ≠ bitXor x u := by
    intro he
    apply hu
    rw [← cancel, ← he]
    funext i
    simp [bitXor]
  exact (not_lt_of_ge hw) (cancel ▸ hd x hx _ hxu ne)

/-- Flip the selected coordinates on which the input pair agrees. -/
def move {m : ℕ} (x y a : bitWord m) : bitWord m :=
  fun i => if x i = y i then xor (x i) (a i) else x i

/-- The natural number encoded by a word, least significant bit first. -/
def bitInt {m : ℕ} (x : bitWord m) : ℕ := ∑ i : Fin m, if x i then 2 ^ i.val else 0

/-- Flipping a shared digit changes both integer values by the same amount. -/
theorem common_bit_flip_preserves_int_diff {m : ℕ} (x y a : bitWord m) :
    (bitInt (move x y a) : ℤ) - bitInt (move y x a) = (bitInt x : ℤ) - bitInt y := by
  simp only [bitInt, Nat.cast_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [move, hx, hy]

/-- Common-bit flips preserve membership in the same residue class for every modulus. -/
theorem common_bit_flip_preserves_modEq {m : ℕ} (r : ℕ) (x y a : bitWord m) :
    bitInt (move x y a) ≡ bitInt (move y x a) [MOD r] ↔ bitInt x ≡ bitInt y [MOD r] := by
  rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd, common_bit_flip_preserves_int_diff y x a]

/-- Single-coordinate flip probability on the bits where the pair agrees. -/
def flipPr (g : ℝ) (b : Bool) : ℝ := if b then g / 2 else 1 - g / 2

/-- Independent common-bit flip weights sum to one in every dimension. -/
theorem common_bit_noise_sum_one (m : ℕ) (g : ℝ) :
    ∑ a : bitWord m, ∏ i : Fin m, flipPr g (a i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => flipPr g b)]
  simp [flipPr]

/-- On the offset-averaged residue indicator the common-bit average leaves
exactly the dephasing multiplier with phase error probability `g / 2`. -/
theorem common_bit_noise_residue_dephasing {m : ℕ} (r : ℕ) (g : ℝ) (x y : bitWord m) :
    (1 - g) ^ wt (bitXor x y) * (∑ a : bitWord m, (∏ i, flipPr g (a i)) *
      (if bitInt (move x y a) ≡ bitInt (move y x a) [MOD r] then 1 else 0)) =
    (1 - 2 * (g / 2)) ^ wt (bitXor x y) * (if bitInt x ≡ bitInt y [MOD r] then 1 else 0) := by
  simp_rw [common_bit_flip_preserves_modEq, ← sum_mul, common_bit_noise_sum_one]
  ring_nf

/-- The contribution of an ordered pair to a real matrix test after depolarization. -/
private def pairTest {m : ℕ} (g : ℝ) (x y : bitWord m) (A : bitWord m → bitWord m → ℝ) : ℝ :=
  (1 - g) ^ wt (bitXor x y) *
    ∑ a : bitWord m, (∏ i, flipPr g (a i)) * A (move x y a) (move y x a)

/-- The unhalved variational trace norm of the noisy off-diagonal part of the
uniform subset state, tested against all real Euclidean contractions. -/
def distOne {m : ℕ} (g : ℝ) (C : Finset (bitWord m)) : ℝ :=
  sSup {z | ∃ A : bitWord m → bitWord m → ℝ,
    (∀ v : bitWord m → ℝ, (∑ i, (∑ j, A i j * v j) ^ 2) ≤ ∑ j, v j ^ 2) ∧
    z = (∑ x ∈ C, ∑ y ∈ C.erase x, pairTest g x y A) / C.card}

/-- The distance enumerator bounds the variational trace norm under depolarization. -/
theorem preqft_depolarizing_trace_distance_bound {m : ℕ} (C : Finset (bitWord m))
    (g : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    distOne g C ≤ (∑ x ∈ C, ∑ y ∈ C.erase x, (1 - g) ^ wt (bitXor x y)) / C.card := by
  classical
  have nonneg (a : bitWord m) : 0 ≤ ∏ i, flipPr g (a i) := by
    apply prod_nonneg
    intro i _
    unfold flipPr
    split <;> linarith
  apply csSup_le
  · refine ⟨_, (fun _ _ => 0), ?_, rfl⟩
    intro v
    simp
    exact sum_nonneg fun _ _ => sq_nonneg _
  · rintro _ ⟨A, hA, rfl⟩
    have entry (i j : bitWord m) : A i j ≤ 1 := by
      have h := hA (fun k => if k = j then 1 else 0)
      simp [mul_ite] at h
      have hh := single_le_sum (fun (k : bitWord m) (_ : k ∈ univ) => sq_nonneg (A k j)) (mem_univ i)
      nlinarith [hh.trans h]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    apply mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hg') _)
    exact (sum_le_sum fun a _ => mul_le_of_le_one_right (nonneg a) (entry _ _)).trans
      (common_bit_noise_sum_one m g).le

/-- Binomial averaging over the retained bits in a single noisy sample. -/
theorem one_sample_noisy_list_decoding_binom (m : ℕ) (e : ℝ) :
    ∑ k ∈ range (m + 1), (m.choose k : ℝ) * (1 - 2 * e) ^ k *
      (2 * e / Real.sqrt 2) ^ (m - k) = (1 - (2 - Real.sqrt 2) * e) ^ m := by
  have h : 2 * e / Real.sqrt 2 = Real.sqrt 2 * e := by
    apply (div_eq_iff (by positivity)).2
    rw [mul_right_comm, ← sq, Real.sq_sqrt (by norm_num)]
  rw [show 1 - (2 - Real.sqrt 2) * e = (1 - 2 * e) + 2 * e / Real.sqrt 2 by rw [h]; ring,
    add_pow]
  exact sum_congr rfl fun _ _ => by ring

/-- The one-sample upper-bound base lies in the contraction range at every
positive flip probability up to one half. -/
theorem one_sample_noisy_list_decoding_base {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 2) :
    0 ≤ 1 - (2 - Real.sqrt 2) * e ∧ 1 - (2 - Real.sqrt 2) * e < 1 := by
  have hs : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor
  · nlinarith only [he', mul_nonneg (Real.sqrt_nonneg 2) he.le]
  · exact sub_lt_self _ (mul_pos (sub_pos.mpr hs) he)

/-- Geometric tail for the last `n` noise lifetimes in a `2 * n` round readout. -/
theorem griffiths_niu_round_noise_geom_tail (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (n : ℕ) :
    ∑ j ∈ range n, t ^ (n + j) ≤ t ^ n / (1 - t) := by
  simp_rw [pow_add, ← mul_sum]
  rw [le_div_iff₀ (sub_pos.mpr ht'), mul_assoc, geom_sum_mul_of_le_one ht'.le]
  exact mul_le_of_le_one_right (pow_nonneg ht _) (sub_le_self _ (pow_nonneg ht _))

/-- The rational Lyapunov radius used for undithered readout is below the dyadic scale. -/
theorem undithered_lyapunov_radius_lt_sqrt2 : (14141 : ℝ) / 10000 < Real.sqrt 2 := by
  apply Real.lt_sqrt_of_sq_lt
  norm_num

end

end ShorResearch
