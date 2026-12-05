import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Residue checks and pooled shots for quantum error correction

H72 characterizes the signed carry bursts that an odd-modulus checksum misses and
certifies the detection thresholds for four check primes. It also gives break-even
conditions for rectangular patches and flagged retries, and tracks bit flips
through Gidney's temporary logical AND erasure.

H73 bounds the fraction of clean subsets in a fixed shot pool and the probability
that independent subset trials all fail. It relates a reduction in code distance
to the logical error budget, peak qubits, and spacetime of a pooled computation.
-/

namespace ShorResearch.QecResidueChecksAndPooledShotBarriers

/-! ## Coherent residue checks and carry bursts -/

/-- Project amplitudes onto the labels where the shadow residue `c` agrees with
the data word `x` modulo `M`. -/
def residueSyndromeProject {F : Type*} [Zero F] {M : ℕ} [NeZero M]
    (ψ : ℕ → ZMod M → F) (x : ℕ) (c : ZMod M) : F :=
  letI : DecidableEq (ZMod M) := (ZMod.val_injective M).decidableEq
  if (x : ZMod M) - c = 0 then ψ x c else 0

/-- A coherent checksum preserves every amplitude of a state supported on valid labels. -/
theorem coherent_checksum_preserves_valid_state {F : Type*} [Zero F]
    {M : ℕ} [NeZero M] (ψ : ℕ → ZMod M → F)
    (h : ∀ (x : ℕ) c, (x : ZMod M) ≠ c → ψ x c = 0) :
    residueSyndromeProject ψ = ψ := by
  funext x c
  by_cases e : (x : ZMod M) = c
  · simp [residueSyndromeProject, e]
  · simp [residueSyndromeProject, sub_eq_zero, e, h x c e]

/-- Residue change when `k` consecutive bits starting at position `j` all change
in the same direction. The flag `neg` selects a decrease in the data word. -/
def carryBurstResidue (M j k : ℕ) (neg : Bool) : ZMod M :=
  let b := (2 : ZMod M) ^ j * (2 ^ k - 1)
  if neg then -b else b

/-- For odd modulus, a burst has zero syndrome exactly when its length is a
multiple of the multiplicative order of two, for either sign and any offset. -/
theorem carryBurstResidue_eq_zero_iff {M : ℕ} (hM : Odd M) (j k : ℕ) (s : Bool) :
    carryBurstResidue M j k s = 0 ↔ orderOf (2 : ZMod M) ∣ k := by
  have u : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).2
    (Nat.coprime_two_left.2 hM)
  cases s <;> simp [carryBurstResidue, (u.pow j).mul_right_eq_zero, sub_eq_zero,
    orderOf_dvd_iff_pow_eq_one]

/-- Every nonempty burst shorter than the order of two has a detectable residue. -/
theorem carry_burst_detected_of_lt_orderOf {M j k : ℕ} (hM : Odd M)
    (hk : 0 < k) (hlt : k < orderOf (2 : ZMod M)) (s : Bool) :
    carryBurstResidue M j k s ≠ 0 := fun h =>
  (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hk ((carryBurstResidue_eq_zero_iff hM j k s).1 h))

/-- A burst whose length equals the order of two leaves the residue unchanged. -/
theorem carry_burst_aliases_at_orderOf {M : ℕ} (hM : Odd M) (j : ℕ) (s : Bool) :
    carryBurstResidue M j (orderOf (2 : ZMod M)) s = 0 :=
  (carryBurstResidue_eq_zero_iff hM j _ s).2 dvd_rfl

/-- Powers of two equal one in the residue ring exactly at the corresponding
natural-number congruences. -/
private theorem two_pow_eq_one_iff_modEq (M k : ℕ) :
    (2 : ZMod M) ^ k = 1 ↔ 2 ^ k ≡ 1 [MOD M] := by
  simpa using (ZMod.natCast_eq_natCast_iff (2 ^ k) 1 M)

/-- Certify the order by checking the proposed exponent and its quotients by
each of its prime divisors. -/
private theorem orderOf_two_of_primeFactor_checks (M n : ℕ) (hn : 0 < n)
    (h : 2 ^ n ≡ 1 [MOD M])
    (t : ∀ p ∈ n.primeFactors, ¬ 2 ^ (n / p) ≡ 1 [MOD M]) :
    orderOf (2 : ZMod M) = n :=
  orderOf_eq_of_pow_and_pow_div_prime hn ((two_pow_eq_one_iff_modEq M n).2 h) fun p hp hd e =>
    t p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩) ((two_pow_eq_one_iff_modEq M _).1 e)

/-- The four checksum moduli are prime. -/
theorem check_primes_prime : Nat.Prime 11 ∧ Nat.Prime 29 ∧ Nat.Prime 61 ∧ Nat.Prime 2053 := by
  norm_num

/-- The first undetected positive burst lengths for the four check primes are
10, 28, 60, and 2052, respectively. -/
theorem check_primes_orderOf_two :
    orderOf (2 : ZMod 11) = 10 ∧ orderOf (2 : ZMod 29) = 28 ∧
    orderOf (2 : ZMod 61) = 60 ∧ orderOf (2 : ZMod 2053) = 2052 := by
  refine ⟨orderOf_two_of_primeFactor_checks _ _ (by decide) (by decide) ?_,
    orderOf_two_of_primeFactor_checks _ _ (by decide) (by decide) ?_,
    orderOf_two_of_primeFactor_checks _ _ (by decide) (by decide) ?_,
    orderOf_two_of_primeFactor_checks _ _ (by decide) ?_ ?_⟩
  · intro p hp
    simp [Nat.primeFactors] at hp
    rcases hp with rfl | rfl <;> decide
  · intro p hp
    simp [Nat.primeFactors] at hp
    rcases hp with rfl | rfl <;> decide
  · intro p hp
    simp [Nat.primeFactors] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · rw [show 2052 = 114 * 18 by decide, pow_mul]
    decide
  · intro p hp
    simp [Nat.primeFactors] at hp
    rcases hp with rfl | rfl | rfl
    · rw [show 2052 / 2 = 57 * 18 by decide, pow_mul]
      decide
    · rw [show 2052 / 3 = 38 * 18 by decide, pow_mul]
      decide
    · decide

/-- A rectangular patch uses less area than a square patch precisely below
the given threshold on the fractional checksum overhead `η`. -/
theorem rect_patch_area_break_even (x z d η : ℚ) (hxz : 0 < x * z) :
    2 * x * z * (1 + η) < 2 * d ^ 2 ↔ η < d ^ 2 / (x * z) - 1 := by
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hxz]
  constructor <;> intro h <;> nlinarith

/-- With area ratio `a` and duration ratio `t`, full-duration retries save volume
exactly when the flag probability `r` is below `1 - a * t`. -/
theorem flag_retry_volume_break_even (a t r : ℚ) (hr : r < 1) :
    a * t / (1 - r) < 1 ↔ r < 1 - a * t := by
  rw [div_lt_one (by linarith : 0 < 1 - r)]
  constructor <;> intro h <;> linarith

/-! ## Sign propagation through AND erasure -/

/-- Exponent of the sign after X-basis erasure of target `t` with outcome `m`
and controlled-Z feed-forward on controls `a` and `b`. -/
def andErasureSignBit (m t a b : Bool) : Bool := m && (t ^^ (a && b))

/-- Flipping the first control after computing the AND leaves a sign determined
by the measurement outcome and the second control. -/
theorem and_erasure_control_X_sign (m a b : Bool) :
    andErasureSignBit m (a && b) (!a) b = (m && b) := by decide +revert

/-- Flipping the computed AND target leaves a sign determined by the outcome alone. -/
theorem and_erasure_target_X_sign (m a b : Bool) :
    andErasureSignBit m (!(a && b)) a b = m := by decide +revert

/-- Flipping a computational bit toggles its X-basis bra sign exponent by the outcome bit. -/
theorem x_basis_bra_flip_sign (m t : Bool) :
    (m && (!t)) = ((m && t) ^^ m) := by decide +revert

/-! ## Clean subsets and repeated trials -/

/-- After shifting both pool sizes by the subset size, each successive binomial
ratio contributes at least the factor `(a + 1) / (b + 1)`. -/
private theorem shifted_choose_ratio_bound (a b : ℕ) (hab : a ≤ b) (k : ℕ) :
    (((a : ℝ) + 1) / (b + 1)) ^ k * ((b + k).choose k : ℝ) ≤
      ((a + k).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have recu (n : ℕ) :
        (((n + k + 1).choose (k + 1) : ℕ) : ℝ) * (k + 1) =
          (n + k + 1 : ℝ) * ((n + k).choose k : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (n + k) k).symm
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have step : (((a : ℝ) + 1) / (b + 1)) * (b + k + 1) ≤ a + k + 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (b : ℝ) + 1)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hab') (Nat.cast_nonneg (α := ℝ) k)]
    rw [Nat.add_succ, Nat.add_succ, pow_succ]
    apply le_of_mul_le_mul_right (a := (k : ℝ) + 1) _ (by positivity)
    calc
      _ = ((((a : ℝ) + 1) / (b + 1)) * (b + k + 1)) *
          ((((a : ℝ) + 1) / (b + 1)) ^ k * ((b + k).choose k : ℝ)) := by
        rw [mul_assoc (_ * _) _ _, recu b]
        ring
      _ ≤ (a + k + 1 : ℝ) * ((a + k).choose k : ℝ) :=
        mul_le_mul step ih (by positivity) (by positivity)
      _ = _ := (recu a).symm

/-- For a fixed pool of `M` shots with `G` clean shots, the fraction of clean
`K`-subsets is at least the smallest successive clean-draw probability to the power `K`. -/
theorem hypergeom_clean_subset_ge_pow (G M K : ℕ) (h : K ≤ G) (h' : G ≤ M) :
    (((G - K + 1 : ℕ) : ℝ) / ((M - K + 1 : ℕ) : ℝ)) ^ K ≤
      (G.choose K : ℝ) / (M.choose K : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast Nat.choose_pos (h.trans h'))).2
  have bound := shifted_choose_ratio_bound (G - K) (M - K) (Nat.sub_le_sub_right h' K) K
  rw [Nat.sub_add_cancel h, Nat.sub_add_cancel (h.trans h')] at bound
  simpa using bound

/-- If the failure events factor over finite intersections and each has probability
at most `1 - p`, then all `R` trials fail with probability at most `exp (-R * p)`. -/
theorem subsample_failure_le_exp {Ω : Type*} (R : ℕ) (P : Set Ω → ℝ)
    (bad : Fin R → Set Ω) (p : ℝ) (hp : p ≤ 1)
    (hq : ∀ i, 0 ≤ P (bad i) ∧ P (bad i) ≤ 1 - p)
    (indep : ∀ s : Finset (Fin R),
      P (⋂ i ∈ s, bad i) = ∏ i ∈ s, P (bad i)) :
    P (⋂ i, bad i) ≤ (1 - p) ^ R ∧ (1 - p) ^ R ≤ Real.exp (-(R : ℝ) * p) := by
  have joint : P (⋂ i, bad i) = ∏ i, P (bad i) := by
    simpa using indep Finset.univ
  constructor
  · rw [joint]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => (hq i).1) (fun i _ => (hq i).2)
  · calc
      _ ≤ (Real.exp (-p)) ^ R := by
        apply pow_le_pow_left₀ (sub_nonneg.mpr hp)
        linarith [Real.add_one_le_exp (-p)]
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-! ## Code distance, pooled spacetime, and factor verification -/

/-- Reducing the code distance by `2 * k` multiplies the logical error term by `L ^ k`. -/
theorem code_distance_relaxation_identity (L d k : ℝ) (h : 1 < L) :
    L ^ (-(d - 2 * k + 1) / 2) = L ^ k * L ^ (-(d + 1) / 2) := by
  rw [← Real.rpow_add (by linarith : 0 < L)]
  congr 1
  ring

/-- A baseline logical error bound `t` transfers to the relaxed distance when
the new budget `α` covers `L ^ k * t`. -/
theorem code_distance_relaxation_budget (C L d k t α : ℝ) (h : 1 < L)
    (base : C * L ^ (-(d + 1) / 2) ≤ t) (budget : L ^ k * t ≤ α) :
    C * L ^ (-(d - 2 * k + 1) / 2) ≤ α := by
  rw [code_distance_relaxation_identity L d k h, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left base (Real.rpow_nonneg (by linarith) _)).trans budget

/-- When the physical qubit count scales as squared distance, this is its exact
ratio after reducing distance `d` by `2 * k`. -/
theorem quadratic_physical_qubit_ratio (d k : ℝ) (hd : d ≠ 0) :
    (d - 2 * k) ^ 2 / d ^ 2 = 1 - 4 * k / d + 4 * k ^ 2 / d ^ 2 := by
  field_simp
  ring

/-- Pooling beats both the all-clean baseline and `B` retry batches in peak
qubits and spacetime exactly when the pooled distance is below the retry
distance and the shot multiplier `m` is below both spacetime thresholds. -/
theorem pooled_spacetime_dominance_iff (d k c α t₁ t₀ D tᵣ B : ℝ)
    (hk : 0 < k) (hp : 0 < d - 2 * k) (hD : 0 ≤ D) (ht : 0 < t₁) :
    let W := (d - 2 * k) ^ 2 * t₁
    let m := c / (1 - α)
    ((d - 2 * k) ^ 2 < d ^ 2 ∧ (d - 2 * k) ^ 2 < D ^ 2 ∧
      m * W < d ^ 2 * t₀ ∧ m * W < B * D ^ 2 * tᵣ) ↔
      (d - 2 * k < D ∧ m < min (d ^ 2 * t₀ / W) (B * D ^ 2 * tᵣ / W)) := by
  dsimp only
  have h : (d - 2 * k) ^ 2 < d ^ 2 := by nlinarith [mul_pos hk hp, sq_nonneg k]
  have hw : 0 < (d - 2 * k) ^ 2 * t₁ := mul_pos (pow_pos hp _) ht
  simp only [h, true_and, sq_lt_sq₀ hp.le hD, lt_min_iff, lt_div_iff₀ hw]

/-- A candidate strictly between one and `N` that divides `N` certifies a
factorization with both factors greater than one. -/
theorem verified_factor_sound (N p : ℕ) (lo : 1 < p) (hi : p < N) (dv : p ∣ N) :
    ∃ q, 1 < p ∧ 1 < q ∧ N = p * q := by
  obtain ⟨q, rfl⟩ := dv
  refine ⟨q, lo, ?_, rfl⟩
  by_contra! h
  exact hi.not_ge (by simpa using Nat.mul_le_mul_left p h)

end ShorResearch.QecResidueChecksAndPooledShotBarriers
