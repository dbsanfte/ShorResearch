import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Bidegree SOS and carry boundaries

Substituting an operand product for each AND wire gives separate degree budgets in the
two operand registers. H67 transfers the raw SOS existence bound of H41 to these budgets
on the same input point set. The raw existence theorem is an explicit hypothesis.

The finite checks cover the low-bit aliases, Walsh residual margin, and dual identity
for 65011. For H67's fixed ruler, the positivity inequality requires width at least 4129
and the uniform prefix comparison first succeeds at 6161. The carry lemma gives the
moment obstruction used at column 1058.
-/

namespace ShorResearch.BidegreeSosAndCarryBoundaryBarriers

open MvPolynomial

variable {ι : Type*}

/-- Sum of the exponents in the register selected by the Boolean tag `b`. -/
def registerWeight (tag : ι → Bool) (s : ι →₀ ℕ) (b : Bool) : ℕ :=
  s.sum fun i e => if tag i = b then e else 0

/-- Every support monomial uses degree at most `a` in the first register and `b` in the second. -/
def HasBidegree (tag : ι → Bool) (p : MvPolynomial ι ℚ) (a b : ℕ) : Prop :=
  ∀ s ∈ p.support, registerWeight tag s false ≤ a ∧ registerWeight tag s true ≤ b

/-- The two register weights partition the degree of each monomial. -/
theorem totalDegree_le_of_hasBidegree {tag : ι → Bool} {p : MvPolynomial ι ℚ} {a b : ℕ}
    (h : HasBidegree tag p a b) : p.totalDegree ≤ a + b := by
  classical
  apply Finset.sup_le
  intro s hs
  obtain ⟨hx, hy⟩ := h s hs
  refine le_trans (le_of_eq ?_) (Nat.add_le_add hx hy)
  unfold registerWeight Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases e : tag i <;> simp [e]

/-- A normalized raw SOS functional tests squares of polynomials of total degree at most
`k` and annihilates multiples of `g` with multiplier degree at most `2 * k - 2`. -/
def RawSosFunctional (g : MvPolynomial ι ℚ) (k : ℕ)
    (L : MvPolynomial ι ℚ →ₗ[ℚ] ℚ) : Prop :=
  L 1 = 1 ∧ (∀ p, p.totalDegree ≤ k → 0 ≤ L (p * p)) ∧
    (∀ q, q.totalDegree ≤ 2 * k - 2 → L (g * q) = 0)

/-- The bidegree-`(2d, 2d)` model tests squares with roots of bidegree `(d, d)`
and multiples of `g` with multiplier bidegree `(2d - 1, 2d - 1)`. -/
def BidegreeSosModel (tag : ι → Bool) (g : MvPolynomial ι ℚ) (d : ℕ)
    (L : MvPolynomial ι ℚ →ₗ[ℚ] ℚ) : Prop :=
  L 1 = 1 ∧ (∀ p, HasBidegree tag p d d → 0 ≤ L (p * p)) ∧
    (∀ q, HasBidegree tag q (2 * d - 1) (2 * d - 1) → L (g * q) = 0)

/-- A functional respects an input point set if it annihilates polynomials vanishing there. -/
def RespectsPointSet (S : Set (ι → ℚ)) (L : MvPolynomial ι ℚ →ₗ[ℚ] ℚ) : Prop :=
  ∀ p, (∀ z ∈ S, MvPolynomial.eval z p = 0) → L p = 0

/-- Raw SOS tests at half-degree `2 * d` imply the bidegree tests, with each tested
multiple of a bidegree-`(1, 1)` constraint having total degree at most `4 * d`. -/
theorem bidegree_restriction_of_raw_sos {tag : ι → Bool} {d : ℕ} (hd : 0 < d)
    (g : MvPolynomial ι ℚ) (hg : HasBidegree tag g 1 1)
    (L : MvPolynomial ι ℚ →ₗ[ℚ] ℚ) (hn : L 1 = 1)
    (hs : ∀ p : MvPolynomial ι ℚ, p.totalDegree ≤ 2 * d → 0 ≤ L (p * p))
    (he : ∀ q : MvPolynomial ι ℚ, q.totalDegree ≤ 4 * d - 2 → L (g * q) = 0) :
    L 1 = 1 ∧ (∀ p, HasBidegree tag p d d → 0 ≤ L (p * p)) ∧
    (∀ q, HasBidegree tag q (2 * d - 1) (2 * d - 1) →
      (g * q).totalDegree ≤ 4 * d ∧ L (g * q) = 0) := by
  refine ⟨hn, ?_, ?_⟩
  · intro p hp
    have := totalDegree_le_of_hasBidegree hp
    exact hs p (by omega)
  · intro q hq
    have := totalDegree_le_of_hasBidegree hg
    have := totalDegree_le_of_hasBidegree hq
    have := totalDegree_mul g q
    exact ⟨by omega, he q (by omega)⟩

/-- Representatives agreeing at every allowed input have the same moment. -/
theorem respectsPointSet_congr {S : Set (ι → ℚ)} {L : MvPolynomial ι ℚ →ₗ[ℚ] ℚ}
    (h : RespectsPointSet S L) {p q : MvPolynomial ι ℚ}
    (e : ∀ z ∈ S, MvPolynomial.eval z p = MvPolynomial.eval z q) : L p = L q := by
  have hsub := h (p - q) (fun z hz => by simp [e z hz])
  simpa [map_sub, sub_eq_zero] using hsub

/-- H41's raw existence bound at half-degree `2 * d` supplies a feasible functional for
the AND-wire input model at bidegree `(2d, 2d)`, preserving the point set of low aliases. -/
theorem sqrt_degree_bidegree_sos_family {tag : ι → Bool} (band : ℕ → ℤ → Prop)
    (S : ℕ → ℤ → Set (ι → ℚ)) (g : ℕ → ℤ → MvPolynomial ι ℚ)
    (hg : ∀ n N, HasBidegree tag (g n N) 1 1)
    (raw : ∀ n N k, band n N → 65536 * (k + 1) ^ 2 ≤ n →
      ∃ L, RespectsPointSet (S n N) L ∧ RawSosFunctional (g n N) k L)
    {n d : ℕ} {N : ℤ} (hd : 0 < d) (hb : band n N) (hw : 65536 * (2 * d + 1) ^ 2 ≤ n) :
    ∃ L, RespectsPointSet (S n N) L ∧ BidegreeSosModel tag (g n N) d L := by
  obtain ⟨L, hS, hn, hs, he⟩ := raw n N (2 * d) hb hw
  obtain ⟨hnorm, hsquare, hmul⟩ := bidegree_restriction_of_raw_sos hd (g n N) (hg n N)
    L hn hs (fun q hq => he q (by omega))
  exact ⟨L, hS, hnorm, hsquare, fun q hq => (hmul q hq).2⟩

/-- The conditional Gram range estimate retains the lower product bound `a * b`
when the product of the two spans is at most `4 * a * b`. -/
theorem bidegree_sos_cond_range_lower_bound (a b U V SU SV : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (_hSU : 0 ≤ SU) (_hSV : 0 ≤ SV) (hspan : SU * SV ≤ 4 * a * b) :
    0 ≤ a * V + b * U - Real.sqrt (SU * SV * U * V) := by
  apply sub_nonneg.mpr
  apply (Real.sqrt_le_left (by positivity)).mpr
  have hscaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hspan hU) hV
  nlinarith only [hscaled, sq_nonneg (a * V - b * U)]

/-- Every odd target has two odd representatives modulo eight whose product represents it. -/
theorem odd_mod8_factor_congruence (N : ℤ) (h : Odd N) :
    ∃ a b : ℤ, (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) ∧
      (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7) ∧ a * b ≡ N [ZMOD 8] := by
  refine ⟨1, N % 8, Or.inl rfl, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := h
    omega
  · change (1 * (N % 8)) % 8 = N % 8
    simp

/-- Using the same odd residue for both factors gives product one modulo eight. -/
theorem odd_sq_mod8_eq_one :
    ∀ a : Fin 8, a.val % 2 = 1 → (a.val * a.val) % 8 = 1 := by decide

/-- For odd operands, bits one and two of the product are the respective operand-bit
sums modulo two. -/
theorem odd_product_low_bit_aliases : ∀ a b : Fin 8, a.val % 2 = 1 → b.val % 2 = 1 →
    (a.val * b.val / 2 % 2 = (a.val / 2 + b.val / 2) % 2) ∧
    (a.val * b.val / 4 % 2 = (a.val / 4 + b.val / 4) % 2) := by decide

/-- A residual with Walsh coefficient norm below the margin cannot cancel that margin
and a nonnegative sum of squares when all character moments have absolute value at most one. -/
theorem walsh_residual_margin_refutation (s : Finset ι) (r m : ι → ℚ) {M v : ℚ}
    (hm : ∀ i ∈ s, |m i| ≤ 1) (hv : 0 ≤ v) (he : -M = v + ∑ i ∈ s, r i * m i)
    (hlt : ∑ i ∈ s, |r i| < M) : False := by
  have h := Finset.sum_le_sum (s := s) (fun i hi =>
    show -(r i * m i) ≤ |r i| from (neg_le_abs _).trans (by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (hm i hi) (abs_nonneg (r i))))
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- The sixteen low marks in H67's ruler for the raw half-degree-four construction. -/
def lowRulerMarks : List ℕ :=
  [0, 1, 19, 39, 60, 76, 93, 116, 138, 162, 187, 217, 245, 260, 287, 313]

/-- Each positive difference between low ruler marks occurs just once. -/
theorem lowRulerMarks_differences_nodup :
    (lowRulerMarks.flatMap fun a => (lowRulerMarks.filter (· < a)).map (fun b => a - b)).Nodup := by
  decide

/-- Numerator of the sum of the low ruler weights `2⁻ʲ` over the common denominator `2^313`. -/
def lowRulerNumerator : ℕ := (lowRulerMarks.map fun j => (1 : ℕ) <<< (313 - j)).sum

/-- H41's uniform prefix-crossing comparison at the lower edge of the band for the fixed ruler. -/
def uniformPrefixCrosses (n : ℕ) : Prop :=
  let Z := (1 : ℕ) <<< 1371
  let s := Z * ((1 : ℕ) <<< 313)
  let C := (128 * (1 + 513 ^ 2) * s) ^ 2 * Z
  25 * lowRulerNumerator * (Z * C + 1) ^ 2 ≤ 49 * ((1 : ℕ) <<< 313) * ((1 : ℕ) <<< (2 * n - 2))

/-- Decide the prefix criterion by comparing its two natural-number sides. -/
instance instDecidableUniformPrefixCrosses (n : ℕ) : Decidable (uniformPrefixCrosses n) := by
  unfold uniformPrefixCrosses
  infer_instance

/-- The uniform prefix comparison fails at width 6160 and succeeds at width 6161. -/
theorem uniformPrefixCrosses_threshold_6161 :
    ¬uniformPrefixCrosses 6160 ∧ uniformPrefixCrosses 6161 := by decide

/-- For this ruler, H41's sufficient positivity inequality requires at least 4129 operand bits. -/
theorem fixed_ruler_min_width_4129 {n : ℕ} (h : 64 * (1 + 513 ^ 2) * 2 ^ (3 * 1368) < 2 ^ n) :
    4129 ≤ n := by
  by_contra! hn
  have hn' : n ≤ 4128 := Nat.le_of_lt_succ hn
  apply (not_lt_of_ge (Nat.pow_le_pow_right Nat.zero_lt_two hn')) (lt_of_le_of_lt ?_ h)
  calc
    2 ^ 4128 = 2 ^ 24 * 2 ^ (3 * 1368) := pow_add 2 24 (3 * 1368)
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- In the even carry equation at column 1058, the digit tests force every carry moment
to vanish, hence the input moment `u` must also vanish. -/
theorem even_carry_column_forces_zero (s : Finset ι) (w c uc cc : ι → ℚ) (u : ℚ)
    (h : u = 2 * ∑ i ∈ s, w i * c i)
    (hn : ∀ i ∈ s, 0 ≤ c i) (hu : ∀ i ∈ s, uc i ≤ c i)
    (hc : ∀ i ∈ s, c i ≤ cc i) (he : ∀ i ∈ s, uc i = 2 * cc i) : u = 0 := by
  have hzero (i : ι) (hi : i ∈ s) : c i = 0 := by
    linarith [hn i hi, hu i hi, hc i hi, he i hi]
  rw [h, Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, mul_zero]), mul_zero]

/-- The eight-bit-operand target 65011 is prime. -/
theorem prime_65011 : Nat.Prime 65011 := by norm_num

/-- The Boolean low alias gives a dual identity for 65011 with constant gap 496
and two terms expressed using the operand upper endpoints. -/
theorem hand_sos_dual_65011 (u A B : ℚ) (hu : u * u = u) :
    -(A * B - 65011) = 496 + (253 + 2 * u - A) * (255 - 2 * u) + A * (255 - 2 * u - B) := by
  nlinarith [hu]

end ShorResearch.BidegreeSosAndCarryBoundaryBarriers
