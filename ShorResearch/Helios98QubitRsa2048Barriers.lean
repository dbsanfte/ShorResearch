import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# H85 bounds for a 98-qubit processor and RSA-2048

The coding bounds take the Singleton and Rains inequalities as hypotheses.
The register bounds count distinguishable states, and the smoothness bounds
count integers representable over a fixed family of generators.
-/

namespace ShorResearch.Helios98QubitRsa2048Barriers

open Finset

/-- The Singleton inequality bounds logical width under the data-only,
reused CSS ancilla, and parallel ancilla budgets for 98 physical qubits. -/
theorem helios_css_ancilla_singleton_floors (n k d : ℕ)
    (h : k + 2 * (d - 1) ≤ n) (hn : n ≤ 98) :
    k + 2 * (d - 1) ≤ 98 ∧ (50 ≤ d → k = 0) ∧
    (3 * n - k ≤ 196 → k + 3 * (d - 1) ≤ 98) ∧
    (2 * n - k ≤ 98 → k + 4 * (d - 1) ≤ 98 ∧ (25 ≤ d → k ≤ 2) ∧
      (26 ≤ d → k = 0) ∧ (11 ≤ d → k ≤ 58)) := by
  omega

/-- Under the Singleton and Rains inequalities, a parallel ancilla layout
on 98 qubits has zero logical qubits at distance 25 or greater. -/
theorem helios_parallel_distance_25 (n k d : ℕ)
    (h : k + 2 * (d - 1) ≤ n) (ha : 2 * n - k ≤ 98)
    (hr : 0 < k → 6 * ((d - 1) / 2) ≤ n + 1) (hd : 25 ≤ d) : k = 0 := by
  omega

/-- With independent per-gate fault probability `79 / 100000`, the probability
of zero faults falls below the displayed bounds at 10000 and 50000 gates. -/
theorem helios_unencoded_survival_collapse :
    (1 - 79 / 100000 : ℚ) ^ 10000 < 37 / 100000 ∧
    (1 - 79 / 100000 : ℚ) ^ 50000 < 1 / 10 ^ 17 := by
  let x : ℚ := 1 - 79 / 100000
  have hx : 0 ≤ x := by norm_num [x]
  have h₁ : x ^ 100 ≤ 924012 / 1000000 := by decide +kernel
  have h₂ : x ^ 10000 < 37 / 100000 := calc
    _ = (x ^ 100) ^ 100 := pow_mul x 100 100
    _ ≤ (924012 / 1000000 : ℚ) ^ 100 := pow_le_pow_left₀ (pow_nonneg hx _) h₁ _
    _ < _ := by decide +kernel
  refine ⟨h₂, ?_⟩
  calc
    x ^ 50000 = (x ^ 10000) ^ 5 := pow_mul x 10000 5
    _ ≤ (37 / 100000 : ℚ) ^ 5 := pow_le_pow_left₀ (pow_nonneg hx _) h₂.le _
    _ < _ := by decide +kernel

/-- Encoding more residues than there are bins forces a collision. -/
theorem streaming_residue_pigeonhole_collision {r b : ℕ} (f : Fin r → Fin b)
    (h : b < r) : ¬ Function.Injective f := by
  intro hf
  have hcard := Fintype.card_le_of_injective f hf
  exact h.not_ge (by simpa using hcard)

/-- Cauchy–Schwarz bounds the sum of squared fiber sizes of a residue encoding. -/
theorem fiber_collision_mass {r b : ℕ} (f : Fin r → Fin b) :
    r ^ 2 ≤ b * ∑ j, (univ.filter (fun i => f i = j)).card ^ 2 := by
  let c (j : Fin b) := (univ.filter (fun i => f i = j)).card
  have hs : r = ∑ j, c j := by
    simpa [c] using (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
      (fun _ _ => mem_univ _))
  simpa [← hs, c] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := c))

/-- A register requiring at least 1024 or 2048 simultaneous qubits exceeds
every budget of at most 98 qubits. -/
theorem control_vs_work_98q_shortfall (k m : ℕ) (hk : k ≤ 98) :
    98 < 1024 ∧ 98 < 2048 ∧
    (1024 ≤ m → ¬ m ≤ k) ∧ (2048 ≤ m → ¬ m ≤ k) := by
  omega

/-- For at least 100 independently decomposed wire cuts of norm three, the
squared product norm exceeds both reference powers of two. -/
theorem wire_cutting_sampling_explosion {K : ℕ} (h : 100 ≤ K) :
    2 ^ 116 < (2 ^ 316 : ℕ) ∧ (2 ^ 316 : ℕ) < 9 ^ K ∧ 3 ^ (2 * K) = 9 ^ K := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · exact lt_of_lt_of_le (by decide +kernel : 2 ^ 316 < (9 : ℕ) ^ 100)
      (Nat.pow_le_pow_right (by decide : 0 < 9) h)
  · exact pow_mul 3 2 K

/-- Any classical algorithm meeting an output and cost specification also
witnesses that specification in the sum of classical and hybrid algorithms. -/
theorem complexity_honesty_barrier {A H X Y : Type}
    (runA : A → X → Y) (runH : H → X → Y)
    (costA : A → X → ℕ) (costH : H → X → ℕ)
    (spec : (X → Y) → (X → ℕ) → Prop)
    (h : ∃ a, spec (runA a) (costA a)) :
    ∃ s : A ⊕ H, spec (Sum.elim runA runH s) (Sum.elim costA costH s) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨Sum.inl a, ha⟩

/-- An orthonormal family of residue states on `q` qubits has size at most `2 ^ q`. -/
theorem orthogonal_register_width {r q : ℕ}
    (v : Fin r → EuclideanSpace ℂ (Fin (2 ^ q)))
    (h : Orthonormal ℂ v) : r ≤ 2 ^ q := by
  simpa using h.linearIndependent.fintype_card_le_finrank

/-- Capacity for all basis states of an `m`-qubit register requires at least `m` qubits. -/
theorem exact_register_arity {m q : ℕ} (h : (2 : ℕ) ^ m ≤ 2 ^ q) : m ≤ q :=
  (Nat.pow_le_pow_iff_right (by decide)).mp h

/-- If at least `b * t` inputs occupy `b` bins and `b` is positive, some bin
contains at least `t` inputs. -/
theorem large_fiber {r b t : ℕ} (f : Fin r → Fin b) (hb : 0 < b)
    (hr : b * t ≤ r) : ∃ j, t ≤ (univ.filter (fun i => f i = j)).card := by
  by_contra! hn
  have hs := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin b)))
    univ_nonempty (fun i _ => hn i)
  simp at hs hlt
  omega

/-- Mapping `2 ^ 2040` residues to 98-bit labels puts at least `2 ^ 1942`
residues in a single fiber. -/
theorem fiber_2040 (f : Fin (2 ^ 2040) → Fin (2 ^ 98)) :
    ∃ j, 2 ^ 1942 ≤ (univ.filter (fun i => f i = j)).card := by
  apply large_fiber f (by positivity)
  rw [← pow_add]

/-- Nonnegative exponent tuples of length `m` with coordinate sum at most `B`. -/
abbrev Tuples (m B : ℕ) := {e : Fin m → ℕ // ∑ i, e i ≤ B}

/-- Every coordinate of a bounded exponent tuple takes one of `B + 1` values. -/
instance (m B : ℕ) : Finite (Tuples m B) := by
  let f (e : Tuples m B) (i : Fin m) : Fin (B + 1) :=
    ⟨e.val i, Nat.lt_succ_of_le ((single_le_sum
      (fun j _ => Nat.zero_le (e.val j)) (mem_univ i)).trans e.property)⟩
  exact Finite.of_injective f (fun x y h => Subtype.ext
    (funext fun i => congrArg Fin.val (congrFun h i)))

/-- Stars and bars bounds the number of exponent tuples of total degree at most `B`. -/
theorem stars_bars (m B : ℕ) : Nat.card (Tuples m B) ≤ (B + m).choose m := by
  induction m generalizing B with
  | zero =>
    rw [Nat.card_of_subsingleton (⟨0, by simp⟩ : Tuples 0 B), Nat.choose_zero_right]
  | succ m ih =>
    let join (s : (i : Fin (B + 1)) × Tuples m i.val) : Tuples (m + 1) B :=
      ⟨Fin.cons (B - s.1.val) s.2.val, by
        rw [Fin.sum_univ_succ]
        simpa using (show B - s.1.val + ∑ i, s.2.val i ≤ B by
          have := s.2.property
          have := s.1.isLt
          omega)⟩
    have onto : Function.Surjective join := by
      intro e
      have h := e.property
      rw [Fin.sum_univ_succ] at h
      refine ⟨⟨⟨B - e.val 0, by omega⟩, ⟨fun i => e.val i.succ, by dsimp; omega⟩⟩, ?_⟩
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change B - (B - e.val 0) = e.val 0
        omega
      · rfl
    calc
      _ ≤ _ := Nat.card_le_card_of_surjective join onto
      _ = _ := Nat.card_sigma
      _ ≤ ∑ i : Fin (B + 1), (i.val + m).choose m := sum_le_sum fun i _ => ih i.val
      _ = _ := (Fin.sum_univ_eq_sum_range (fun j => (j + m).choose m) _).trans
        (Nat.sum_range_add_choose B m)

/-- Integers at most `2 ^ B` representable as products of powers of the given generators. -/
def smoothSet {m : ℕ} (p : Fin m → ℕ) (B : ℕ) : Set ℕ :=
  {u : ℕ | u ≤ 2 ^ B ∧ ∃ e : Fin m → ℕ, u = ∏ i, p i ^ e i}

/-- With every generator at least two, each represented integer up to `2 ^ B`
comes from a tuple of total degree at most `B`, giving a binomial count bound. -/
theorem smooth_count {m B : ℕ} (p : Fin m → ℕ) (hp : ∀ i, 2 ≤ p i) :
    Nat.card (smoothSet p B) ≤ (B + m).choose m := by
  classical
  let val (e : Tuples m B) := ∏ i, p i ^ e.val i
  have hs : smoothSet p B ⊆ Set.range val := by
    rintro u ⟨hu, e, rfl⟩
    have h : 2 ^ (∑ i, e i) ≤ ∏ i, p i ^ e i := by
      rw [← prod_pow_eq_pow_sum univ e 2]
      exact prod_le_prod fun i _ => Nat.pow_le_pow_left (hp i) _
    exact ⟨⟨e, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans hu)⟩, rfl⟩
  calc
    _ ≤ _ := Nat.card_mono (Set.finite_range val) hs
    _ ≤ _ := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := val))
    _ ≤ _ := stars_bars m B

/-- For 98 generators, the binomial count bounds give density exponents
542 at width 1024 and 1468 at width 2048. -/
theorem schnorr_98_smoothness_impossibility :
    Nat.choose (1024 + 98) 98 * 2 ^ 542 < 2 ^ 1024 ∧
    Nat.choose (2048 + 98) 98 * 2 ^ 1468 < 2 ^ 2048 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- The same binomial counts give the stronger density exponents 548 and 1478. -/
theorem smooth_density_stronger :
    Nat.choose (1024 + 98) 98 * 2 ^ 548 < 2 ^ 1024 ∧
    Nat.choose (2048 + 98) 98 * 2 ^ 1478 < 2 ^ 2048 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Numerator of the H81 ambiguity probability with denominator `2 * 30000000 ^ d`,
conversion percentage `s`, `d` remaining sites, and initial count difference `z`.
A terminal tie contributes half as much as a negative difference. -/
def ambiguityNum (s : ℕ) : ℕ → ℤ → ℕ
  | 0, z => if z < 0 then 2 else if z = 0 then 1 else 0
  | d + 1, z =>
    29976300 * ambiguityNum s d (z + 1) +
      (79 * (100 - s)) * ambiguityNum s d (z - 1) +
      (23700 - 79 * (100 - s)) * ambiguityNum s d z

/-- The H81 ambiguity probability from zero initial difference is at most `10⁻¹⁵`. -/
def passes (s d : ℕ) : Prop := ambiguityNum s d 0 * 10 ^ 15 ≤ 2 * 30000000 ^ d

/-- For each listed conversion percentage, the displayed distance passes the
ambiguity test and the preceding distance fails it. -/
theorem ambiguity_thresholds :
    ∀ z ∈ ([(0, 9), (90, 8), (95, 7), (98, 7), (99, 6)] : List (ℕ × ℕ)),
      ¬ passes z.1 (z.2 - 1) ∧ passes z.1 z.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro z (rfl | rfl | rfl | rfl | rfl) <;> unfold passes <;> decide +kernel

/-- The two-thirds-success query inequality yields lower bounds of 1753413056
queries at width 64 and 229823356100962 queries at width 98. -/
theorem query_floor_64_98 (T : ℕ) :
    (2 * 2 ^ 64 ≤ 3 * (2 * T + 1) ^ 2 → 1753413056 ≤ T) ∧
    (2 * 2 ^ 98 ≤ 3 * (2 * T + 1) ^ 2 → 229823356100962 ≤ T) := by
  constructor <;> intro h <;> by_contra! ht
  · have h' : 2 * T + 1 ≤ 2 * 1753413055 + 1 := by omega
    have := Nat.pow_le_pow_left h' 2
    omega
  · have h' : 2 * T + 1 ≤ 2 * 229823356100961 + 1 := by omega
    have := Nat.pow_le_pow_left h' 2
    omega

/-- For any 98 generators at least two, their products have uniform density
below `2⁻⁵⁴⁸` up to `2 ^ 1024` and below `2⁻¹⁴⁷⁸` up to `2 ^ 2048`. -/
theorem smooth_density_98 (p : Fin 98 → ℕ) (hp : ∀ i, 2 ≤ p i) :
    Nat.card (smoothSet p 1024) * 2 ^ 548 < 2 ^ 1024 ∧
    Nat.card (smoothSet p 2048) * 2 ^ 1478 < 2 ^ 2048 := by
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (smooth_count p hp)) smooth_density_stronger.1,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (smooth_count p hp)) smooth_density_stronger.2⟩

/-- The triangular count for orders up to `2 ^ 98` is less than a `2⁻⁸²⁷`
fraction of `2 ^ 1023`, the numerical step in the random-base order bound. -/
theorem random_base_small_order_exponent_bound :
    ((2 : ℕ) ^ 98 * (2 ^ 98 + 1) / 2) * 2 ^ 827 < 2 ^ 1023 := by
  decide +kernel

end ShorResearch.Helios98QubitRsa2048Barriers
