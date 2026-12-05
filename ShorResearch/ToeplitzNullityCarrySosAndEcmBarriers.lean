import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.LinearCombination

/-!
# Binary Toeplitz nullity, Boolean carries, and ECM barriers

For a binary Toeplitz convolution, partitioning the supported inputs by their first
nonzero bit gives an exact average kernel cardinality for any choice of observed rows.
Distinguishable completion rows also give a joint bit bound for overlapping encoders.

The carry identities relate Boolean adder and AND wires to the underlying operand bits.
A dyadic interval oracle recovers the least proper divisor with an exact query count.
The final results give the genus-dependent ECM inequality, count generic-group collisions
under a divisor cap, and identify the first factorial sharing a factor with a modulus.
-/

namespace ShorResearch

section Toeplitz

/-- A binary coefficient stream, with the constant coefficient at index zero. -/
abbrev BinStream := ℕ → ZMod 2

/-- Each pair flags a free input and an observed output at the same index. -/
abbrev ToeplitzMask := List (Bool × Bool)

/-- Prepend a coefficient at index zero and shift the old stream up one index. -/
def prependBit (v : ZMod 2) (x : BinStream) : BinStream
  | 0 => v
  | i + 1 => x i

/-- The coefficients of the formal power series product over the binary field. -/
def binConv (x h : BinStream) : BinStream
  | 0 => x 0 * h 0
  | i + 1 => x (i + 1) * h 0 + binConv x (fun j => h (j + 1)) i

/-- Prepending zero to an input shifts its convolution by one position. -/
theorem binConv_shift (x h : BinStream) (i : ℕ) :
    binConv (prependBit 0 x) h (i + 1) = binConv x h i := by
  induction i generalizing h with
  | zero => simp [binConv, prependBit]
  | succ i ih =>
    exact congrArg (fun z => x (i + 1) * h 0 + z) (ih (fun j => h (j + 1)))

/-- Uniform average over the first `n` coefficients, with a zero tail. -/
def uniformPrefixAvg : ℕ → (BinStream → ℚ) → ℚ
  | 0, g => g 0
  | n + 1, g =>
    (uniformPrefixAvg n (fun h => g (prependBit 0 h)) +
      uniformPrefixAvg n (fun h => g (prependBit 1 h))) / 2

/-- Sum over zero-padded inputs supported on the free positions of the mask. -/
def maskedInputSum : ToeplitzMask → (BinStream → ℚ) → ℚ
  | [], g => g 0
  | (free, _) :: t, g => maskedInputSum t (fun x => g (prependBit 0 x)) +
      if free then maskedInputSum t (fun x => g (prependBit 1 x)) else 0

/-- Indicator that a single output vanishes when observed. -/
def obsGate (observed : Bool) (v : ZMod 2) : ℚ :=
  if observed && decide (v ≠ 0) then 0 else 1

/-- Indicator that every observed coefficient of the output stream vanishes. -/
def obsMaskInd : ToeplitzMask → BinStream → ℚ
  | [], _ => 1
  | (_, observed) :: t, y => obsGate observed (y 0) * obsMaskInd t (fun i => y (i + 1))

/-- Count the mask positions satisfying the given predicate. -/
def maskCount (f : Bool × Bool → Bool) (t : ToeplitzMask) : ℕ := (t.filter f).length

/-- A constant scalar factors out of the uniform prefix average. -/
theorem uniformPrefixAvg_mul (n : ℕ) (k : ℚ) (g : BinStream → ℚ) :
    uniformPrefixAvg n (fun h => k * g h) = k * uniformPrefixAvg n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [uniformPrefixAvg]
    rw [ih, ih]
    ring

/-- The uniform prefix average has total mass one. -/
theorem uniformPrefixAvg_one (n : ℕ) : uniformPrefixAvg n (fun _ => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [uniformPrefixAvg, ih]

/-- Each free input bit doubles the sum of a constant over the supported words. -/
theorem maskedInputSum_const (t : ToeplitzMask) (k : ℚ) :
    maskedInputSum t (fun _ => k) = 2 ^ maskCount Prod.fst t * k := by
  induction t with
  | nil => simp [maskedInputSum, maskCount]
  | cons a t ih =>
    obtain ⟨free, observed⟩ := a
    cases free <;> simp [maskedInputSum, maskCount, ih, pow_succ]
    ring

/-- Averaging over multipliers commutes with summing over supported inputs. -/
theorem uniformPrefixAvg_maskedInputSum_swap (t : ToeplitzMask) (n : ℕ)
    (g : BinStream → BinStream → ℚ) :
    uniformPrefixAvg n (fun h => maskedInputSum t (fun x => g h x)) =
      maskedInputSum t (fun x => uniformPrefixAvg n (fun h => g h x)) := by
  have midpoint (u v : BinStream → ℚ) :
      maskedInputSum t (fun x => (u x + v x) / 2) =
        (maskedInputSum t u + maskedInputSum t v) / 2 := by
    induction t generalizing u v with
    | nil => rfl
    | cons a t ih =>
      obtain ⟨free, observed⟩ := a
      cases free <;> simp only [maskedInputSum, Bool.false_eq_true, ite_false, ite_true, add_zero]
      all_goals simp_rw [ih]
      all_goals ring
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [uniformPrefixAvg]
    rw [ih, ih, midpoint]

/-- With constant input coefficient one, each observed equation halves the average,
even in the presence of an arbitrary additive offset. -/
theorem toeplitz_unit_prefix_avg (t : ToeplitzMask) (n : ℕ) (hn : t.length ≤ n)
    (x off : BinStream) (hx : x 0 = 1) :
    uniformPrefixAvg n (fun h => obsMaskInd t (fun i => binConv x h i + off i)) =
      (1 / 2 : ℚ) ^ maskCount Prod.snd t := by
  induction t generalizing n off with
  | nil => simpa [obsMaskInd, maskCount] using uniformPrefixAvg_one n
  | cons a t ih =>
    obtain ⟨free, observed⟩ := a
    cases n with
    | zero => simp at hn
    | succ n =>
      have step (v : ZMod 2) :
          uniformPrefixAvg n (fun h =>
            obsMaskInd ((free, observed) :: t) (fun i => binConv x (prependBit v h) i + off i)) =
            obsGate observed (v + off 0) * (1 / 2 : ℚ) ^ maskCount Prod.snd t := by
        have eqn (h : BinStream) :
            obsMaskInd ((free, observed) :: t) (fun i => binConv x (prependBit v h) i + off i) =
              obsGate observed (v + off 0) *
                obsMaskInd t (fun i => binConv x h i + (x (i + 1) * v + off (i + 1))) := by
          simp only [obsMaskInd, binConv, prependBit, hx, one_mul]
          apply congrArg (fun y => obsGate observed (v + off 0) * obsMaskInd t y)
          funext i
          ac_rfl
        simp_rw [eqn]
        rw [uniformPrefixAvg_mul, ih n (by simpa using hn)]
      simp only [uniformPrefixAvg]
      rw [step, step]
      have casesBit := (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (off 0)
      have one : (1 + 1 : ZMod 2) = 0 := by decide
      rcases casesBit with h | h <;> cases observed <;>
        simp [obsGate, h, maskCount, pow_succ, one] <;> norm_num <;> ring

/-- Expected contributions of nonzero words, indexed by their first nonzero input bit.
Each later free bit doubles the count and each observation at or after the pivot halves it. -/
def toeplitzPivotTerms : ToeplitzMask → List ℚ
  | [] => []
  | (free, observed) :: t =>
    (if free then [(2 : ℚ) ^ maskCount Prod.fst t *
      (1 / 2 : ℚ) ^ maskCount Prod.snd ((free, observed) :: t)] else []) ++ toeplitzPivotTerms t

/-- The zero input contributes one. Each possible first nonzero bit contributes its pivot term. -/
theorem toeplitz_expected_count (t : ToeplitzMask) (n : ℕ) (hn : t.length ≤ n) :
    uniformPrefixAvg n (fun h => maskedInputSum t (fun x => obsMaskInd t (binConv x h))) =
      1 + (toeplitzPivotTerms t).sum := by
  rw [uniformPrefixAvg_maskedInputSum_swap]
  induction t generalizing n with
  | nil => simp [maskedInputSum, obsMaskInd, uniformPrefixAvg_one, toeplitzPivotTerms]
  | cons a t ih =>
    obtain ⟨free, observed⟩ := a
    have zeroHead (x h : BinStream) :
        obsMaskInd ((free, observed) :: t) (binConv (prependBit 0 x) h) =
          obsMaskInd t (binConv x h) := by
      simp only [obsMaskInd, binConv_shift]
      simp [binConv, prependBit, obsGate]
    have oneHead (x : BinStream) :
        uniformPrefixAvg n (fun h => obsMaskInd ((free, observed) :: t)
          (binConv (prependBit 1 x) h)) =
            (1 / 2 : ℚ) ^ maskCount Prod.snd ((free, observed) :: t) := by
      simpa using toeplitz_unit_prefix_avg ((free, observed) :: t) n hn (prependBit 1 x) 0 rfl
    have hlen : t.length ≤ n := (Nat.le_succ t.length).trans hn
    simp only [maskedInputSum, zeroHead, oneHead, maskedInputSum_const, ih n hlen]
    cases free <;> simp [toeplitzPivotTerms]
    ring

/-- Dimension of the coordinate space indexed by the free input bits. -/
def maskFreeDim : ToeplitzMask → ℕ
  | [] => 0
  | (false, _) :: t => maskFreeDim t
  | (true, _) :: t => maskFreeDim t + 1

/-- Scatter a vector of free bits into a zero-padded stream supported on the input mask. -/
def scatterFree : (t : ToeplitzMask) → (Fin (maskFreeDim t) → ZMod 2) → BinStream
  | [], _ => 0
  | (false, _) :: t, v => prependBit 0 (scatterFree t v)
  | (true, _) :: t, v =>
    prependBit (v (0 : Fin (maskFreeDim t + 1))) (scatterFree t (fun j => v j.succ))

private theorem maskedInputSum_eq_sum (t : ToeplitzMask) (g : BinStream → ℚ) :
    maskedInputSum t g = ∑ v : Fin (maskFreeDim t) → ZMod 2, g (scatterFree t v) := by
  induction t generalizing g with
  | nil =>
    change g 0 = ∑ _v : Fin 0 → ZMod 2, g 0
    simp
  | cons a t ih =>
    obtain ⟨free, observed⟩ := a
    cases free
    · change maskedInputSum t (fun x => g (prependBit 0 x)) + 0 =
        ∑ v : Fin (maskFreeDim t) → ZMod 2, g (prependBit 0 (scatterFree t v))
      rw [add_zero, ih]
    · change maskedInputSum t (fun x => g (prependBit 0 x)) +
          maskedInputSum t (fun x => g (prependBit 1 x)) =
        ∑ v : Fin (maskFreeDim t + 1) → ZMod 2,
          g (prependBit (v 0) (scatterFree t (fun i => v i.succ)))
      rw [ih, ih, ← (Fin.consEquiv (fun _ : Fin (maskFreeDim t + 1) => ZMod 2)).sum_comp,
        Fintype.sum_prod_type]
      change _ = ∑ a : Fin 2, _
      rw [Fin.sum_univ_two]
      simp [Fin.consEquiv]
      rfl

private theorem scatterFree_smul_add (t : ToeplitzMask) (v w : Fin (maskFreeDim t) → ZMod 2)
    (a : ZMod 2) : scatterFree t (a • v + w) = a • scatterFree t v + scatterFree t w := by
  induction t with
  | nil => simp [scatterFree]
  | cons i t ih =>
    obtain ⟨free, observed⟩ := i
    cases free
    · funext j
      cases j with
      | zero => simp [scatterFree, prependBit]
      | succ j => exact congrFun (ih v w) j
    · funext j
      cases j with
      | zero => rfl
      | succ j => exact congrFun (ih (fun i => v i.succ) (fun i => w i.succ)) j

private theorem binConv_smul_add (x y h : BinStream) (a : ZMod 2) (i : ℕ) :
    binConv (a • x + y) h i = a * binConv x h i + binConv y h i := by
  induction i generalizing h with
  | zero => simp [binConv, add_mul, mul_assoc]
  | succ i ih =>
    simp only [binConv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
    ring

/-- The homogeneous equations selected by the observed output flags. -/
def obsVanish : ToeplitzMask → BinStream → Prop
  | [], _ => True
  | (_, observed) :: t, y => (observed = true → y 0 = 0) ∧ obsVanish t (fun i => y (i + 1))

private theorem obsVanish_smul_add (t : ToeplitzMask) (x y : BinStream) (a : ZMod 2)
    (hx : obsVanish t x) (hy : obsVanish t y) : obsVanish t (a • x + y) := by
  induction t generalizing x y with
  | nil => trivial
  | cons b t ih =>
    exact ⟨fun h => by simp [hx.1 h, hy.1 h],
      ih (fun i => x (i + 1)) (fun i => y (i + 1)) hx.2 hy.2⟩

private theorem obsVanish_zero (t : ToeplitzMask) : obsVanish t 0 := by
  induction t with
  | nil => trivial
  | cons b t ih => exact ⟨fun _ => rfl, ih⟩

private theorem obsMaskInd_eq_ite (t : ToeplitzMask) (x : BinStream) :
    obsMaskInd t x = (open scoped Classical in if obsVanish t x then 1 else 0) := by
  classical
  induction t generalizing x with
  | nil => simp [obsMaskInd, obsVanish]
  | cons b t ih =>
    obtain ⟨free, observed⟩ := b
    cases observed <;> by_cases h : x 0 = 0 <;> simp [obsMaskInd, obsVanish, obsGate, h, ih]

/-- Kernel of the observed Toeplitz equations on vectors of free input coefficients. -/
def toeplitzKernel (t : ToeplitzMask) (h : BinStream) :
    Submodule (ZMod 2) (Fin (maskFreeDim t) → ZMod 2) := by
  let f := fun v => binConv (scatterFree t v) h
  have lin (v w : Fin (maskFreeDim t) → ZMod 2) (a : ZMod 2) :
      f (a • v + w) = a • f v + f w := by
    funext i
    simp only [f, scatterFree_smul_add, binConv_smul_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have fz : f 0 = 0 := by simpa using lin 0 0 1
  exact
    { carrier := {v | obsVanish t (f v)}
      zero_mem' := by
        change obsVanish t (f 0)
        rw [fz]
        exact obsVanish_zero t
      add_mem' := fun {v w} hv hw => by
        have hvw := obsVanish_smul_add t (f v) (f w) 1 hv hw
        rw [← lin] at hvw
        simpa using hvw
      smul_mem' := fun a v hv => by
        have hav := obsVanish_smul_add t (f v) (f 0) a hv (fz ▸ obsVanish_zero t)
        rw [← lin] at hav
        simpa using hav }

private theorem toeplitz_kernel_count (t : ToeplitzMask) (h : BinStream) :
    maskedInputSum t (fun x => obsMaskInd t (binConv x h)) =
      (2 : ℚ) ^ Module.finrank (ZMod 2) (toeplitzKernel t h) := by
  classical
  rw [maskedInputSum_eq_sum]
  simp_rw [obsMaskInd_eq_ite]
  change (∑ v : Fin (maskFreeDim t) → ZMod 2, if v ∈ toeplitzKernel t h then (1 : ℚ) else 0) = _
  rw [Finset.sum_boole]
  have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := toeplitzKernel t h)
  simpa [Fintype.card_subtype, ZMod.card] using congrArg (fun k : ℕ => (k : ℚ)) hc

/-- The expected power of two of the binary kernel dimension equals one plus the pivot sum. -/
theorem toeplitz_expected_two_pow_nullity (t : ToeplitzMask) :
    uniformPrefixAvg t.length (fun h => (2 : ℚ) ^ Module.finrank (ZMod 2) (toeplitzKernel t h)) =
      1 + (toeplitzPivotTerms t).sum := by
  simpa only [toeplitz_kernel_count] using toeplitz_expected_count t t.length le_rfl

end Toeplitz

section Encoders

/-- The delivered message bits and directly read bits visible to a cluster for one probe. -/
abbrev ClusterSeen {E : Type*} (s : Finset E) (d : ℕ) := (s → Bool) × (Fin d → Bool)

/-- Distinguishable completion rows require distinct joint transcripts. Pairwise disjoint
sets of affected message bits allow the per-probe lower bounds to be added. -/
theorem overlapping_encoder_joint_bits_lower {P E T : Type*} [Fintype P] [DecidableEq E]
    (s : P → Finset E) (need direct : P → ℕ)
    (msg : (i : P) → Fin (2 ^ need i) → ClusterSeen (s i) (direct i))
    (test : (i : P) → Fin (2 ^ need i) → T → Bool)
    (decode : (i : P) → ClusterSeen (s i) (direct i) → T → Bool)
    (ok : ∀ i x z, test i x z = decode i (msg i x) z)
    (sep : ∀ i x y, x ≠ y → ∃ z, test i x z ≠ test i y z)
    (hd : Pairwise fun i j => Disjoint (s i) (s j)) :
    ∑ i, need i ≤ (Finset.univ.biUnion s).card + ∑ i, direct i := by
  rw [Finset.card_biUnion (fun _ _ _ _ hij => hd hij), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have inj : Function.Injective (msg i) := by
    intro x y h
    by_contra ne
    obtain ⟨z, hz⟩ := sep i x y ne
    exact hz (by rw [ok, ok, h])
  have hc := Fintype.card_le_of_injective _ inj
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa [ClusterSeen, pow_add] using hc

/-- Seven cells leave a strict gap between the collision and completion exponents. -/
theorem seven_cell_overlap_margin : (1 / 2 + 1 / 7 : ℚ) < 1 - 2 / 7 := by norm_num

/-- At the optimizing bias, the average entropy loss enters the wire bound with factor √2 + 1. -/
theorem average_entropy_wire_upgrade (I m E : ℝ)
    (cut : 2 * (1 - 2 * (Real.sqrt 2 - 1)) * m - E ≤ (Real.sqrt 2 - 1) * I) :
    2 * (Real.sqrt 2 - 1) * m ≤ I + (Real.sqrt 2 + 1) * E := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h := mul_le_mul_of_nonneg_left cut (show 0 ≤ Real.sqrt 2 + 1 by positivity)
  nlinarith only [h, congrArg (fun z : ℝ => z * m) hs, congrArg (fun z : ℝ => z * I) hs]

/-- Both branches of the single-multiplier demand are bounded by √2 − 1 at their common peak. -/
theorem single_multiplier_bias_exact_max (p : ℝ) (hp : 0 < p) (hhalf : p ≤ 1 / 2) :
    (p ≤ 1 - 1 / Real.sqrt 2 → p / (1 - p) ≤ Real.sqrt 2 - 1) ∧
    (1 - 1 / Real.sqrt 2 ≤ p → 1 / (2 * p * (1 - p)) - 2 ≤ Real.sqrt 2 - 1) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hcomp : 0 < 1 - p := by linarith
  constructor
  · intro h
    have hfrac : 1 / Real.sqrt 2 ≤ 1 - p := by linarith
    apply (div_le_iff₀ hcomp).2
    linarith only [(div_le_iff₀ hs).mp hfrac]
  · intro h
    have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := (div_eq_iff hs.ne').2 (by nlinarith)
    rw [hinv] at h
    have hroot : 1 ≤ Real.sqrt 2 := by nlinarith
    have hprod : Real.sqrt 2 - 1 ≤ 2 * p * (1 - p) := by
      nlinarith only [hs2, mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ Real.sqrt 2 / 2 - p by linarith)]
    have hrecip : 1 / (2 * p * (1 - p)) ≤ Real.sqrt 2 + 1 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [hs2, mul_le_mul_of_nonneg_left hprod (show 0 ≤ Real.sqrt 2 + 1 by positivity)]
    linarith

end Encoders

section BooleanCarries

/-- Search an interval of width `2 ^ k` by querying its lower half at each step.
Return the surviving integer and the number of oracle queries. -/
def prefixSeek (ask : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ × ℕ
  | 0, l => (l, 0)
  | k + 1, l =>
    let v := prefixSeek ask k (if ask k l then l else l + 2 ^ k)
    (v.1, v.2 + 1)

/-- A nontrivial positive divisor strictly below the target. -/
def ProperDivisor (N a : ℕ) : Prop := 1 < a ∧ a < N ∧ a ∣ N

/-- An exact interval oracle recovers the least proper divisor in exactly one query per bit. -/
theorem prefix_oracle_exact_factor_recovery {N p : ℕ} (hp : ProperDivisor N p)
    (hm : ∀ a, ProperDivisor N a → p ≤ a) (ask : ℕ → ℕ → Bool)
    (ok : ∀ k l, ask k l = true ↔ ∃ a, ProperDivisor N a ∧ l ≤ a ∧ a < l + 2 ^ k)
    (k l : ℕ) (hl : l ≤ p) (hu : p < l + 2 ^ k) : prefixSeek ask k l = (p, k) := by
  induction k generalizing l with
  | zero =>
    simp only [pow_zero] at hu
    have : l = p := by omega
    simp [prefixSeek, this]
  | succ k ih =>
    rw [pow_succ] at hu
    by_cases h : ask k l = true
    · obtain ⟨a, ha, _, hb⟩ := (ok k l).mp h
      simp [prefixSeek, h, ih l hl ((hm a ha).trans_lt hb)]
    · have hn : l + 2 ^ k ≤ p := by
        by_contra! hh
        exact h ((ok k l).mpr ⟨p, hp, hl, hh⟩)
      have hu' : p < l + 2 ^ k + 2 ^ k := by omega
      simp [prefixSeek, h, ih _ hn hu']

/-- The bitwise OR and AND together retain the sum of the two binary operands. -/
theorem single_pin_sum_of_factors_identity {n : ℕ} (x y : Fin n → Bool) :
    (∑ i : Fin n, 2 ^ i.val * (x i).toNat) + (∑ i : Fin n, 2 ^ i.val * (y i).toNat) =
      ∑ i : Fin n, 2 ^ i.val * (((x i || y i).toNat) + ((x i && y i).toNat)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.mul_add]
  cases x i <;> cases y i <;> rfl

/-- Booleanity of the sum wire and the carry gives the adder's carry equation. -/
theorem bool_adder_carry_determination (T c : ℚ) (hc : c ^ 2 = c)
    (hs : (T - 2 * c) ^ 2 = T - 2 * c) : T * (T - 1) + (6 - 4 * T) * c = 0 := by
  linear_combination hs - 4 * hc

/-- The first column cannot have a Boolean carry equal to one half. -/
theorem column_one_carry_obstruction (c : ℚ) (hb : c * c = c) (he : (2 : ℚ) = 1 + 2 * c) :
    False := by nlinarith

/-- Complementary terms in column three reduce to twice the shared bit. -/
theorem col3_mod16_reduction (t u : ℚ) : t * (1 - u) + u * t + t = 2 * t := by ring

/-- The additional Boolean cross term in column four vanishes. -/
theorem col4_mod16_reduction (t u v : ℚ) (hu : u ^ 2 = u) :
    t * (1 - v) + u * (1 - u) + v * t + t = 2 * t := by
  linear_combination -hu

/-- The scalar product on the fractional slice exceeds the target 131071 by 1550. -/
theorem slice_131071_scalar_product_gap :
    (271 : ℚ) ^ 2 + 2 * 271 * 240 * (3 / 8) + 21760 * (3 / 8) + 35840 * (1 / 16) - 131071 =
      1550 := by norm_num

/-- The AND-wire sign is a product of operand signs. It squares to one, cancels its
first operand sign, and permits rematching the two pairs of operands. -/
theorem and_wire_sign_rematching (xi xk yj yl : ℚ) (hi : xi ^ 2 = xi) (_hk : xk ^ 2 = xk)
    (hj : yj ^ 2 = yj) (_hl : yl ^ 2 = yl) :
    let T (a b : ℚ) := 1 - 2 * a - 2 * b + 4 * (a * b)
    T xi yj ^ 2 = 1 ∧ T xi yj * (1 - 2 * xi) = 1 - 2 * yj ∧
      T xi yj * T xk yl = T xi yl * T xk yj := by
  intro T
  have factor (a b : ℚ) : T a b = (1 - 2 * a) * (1 - 2 * b) := by dsimp [T]; ring
  have signSq (a : ℚ) (ha : a ^ 2 = a) : (1 - 2 * a) ^ 2 = 1 := by linear_combination 4 * ha
  simp only [factor]
  refine ⟨by rw [mul_pow, signSq _ hi, signSq _ hj, one_mul], ?_, by ring⟩
  linear_combination (1 - 2 * yj) * signSq _ hi

end BooleanCarries

section ECM

/-- Balancing the smoothness bound and the expected search cost gives the quadratic estimate. -/
theorem ecm_genus_g_quadratic_minimax (g Λ b u h t : ℝ) (hb : 0 < b)
    (hu : u = g * Λ / b) (_hh : 0 ≤ h) (ht : b + u * h ≤ t) : 4 * g * Λ * h ≤ t ^ 2 := by
  have balance : 4 * g * Λ * h = 4 * b * (u * h) := by
    linear_combination -4 * h * (eq_div_iff hb.ne').mp hu
  rw [balance]
  by_cases hs : 0 ≤ u * h
  · have hn : 0 ≤ b + u * h := by linarith
    nlinarith only [sq_nonneg (b - u * h),
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t + (b + u * h) by linarith)]
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_ge hs), sq_nonneg t]

/-- The square-root coefficient increases strictly with nonnegative genus. -/
theorem ecm_genus_strict_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.sqrt (2 * a) < Real.sqrt (2 * b) :=
  Real.sqrt_lt_sqrt (by positivity) (by linarith)

open Finset

/-- Each pair of unequal integer handles contributes at most the divisor cap among
the candidate orders, and there are at most `T.choose 2` such pairs. -/
theorem generic_group_prime_collision_bound {T M K : ℕ} (c : Fin T → ℤ) (P : Finset ℕ)
    (height : ∀ i j, i < j → (c i - c j).natAbs ≤ M)
    (cap : ∀ d : ℕ, 0 < d → d ≤ M → (P.filter (· ∣ d)).card ≤ K) :
    (P.filter fun p => ∃ i j, i < j ∧ c i ≠ c j ∧ p ∣ (c i - c j).natAbs).card ≤
      T.choose 2 * K := by
  classical
  let pairs := (univ ×ˢ univ : Finset (Fin T × Fin T)).filter (fun e => e.1 < e.2)
  let divisors (e : Fin T × Fin T) :=
    if c e.1 = c e.2 then ∅ else P.filter (· ∣ (c e.1 - c e.2).natAbs)
  have cover : (P.filter fun p => ∃ i j, i < j ∧ c i ≠ c j ∧ p ∣ (c i - c j).natAbs) ⊆
      pairs.biUnion divisors := by
    intro p hp
    obtain ⟨hpP, i, j, hij, hne, hd⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨(i, j), by simpa [pairs] using hij, by simp [divisors, hne, hpP, hd]⟩
  have bound (e) (he : e ∈ pairs) : (divisors e).card ≤ K := by
    by_cases h : c e.1 = c e.2
    · simp [divisors, h]
    · simp only [divisors, h, ↓reduceIte]
      exact cap _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr h)) (height _ _ (mem_filter.mp he).2)
  have count : pairs.card = T.choose 2 := by
    simpa [pairs] using (card_product_filter_lt (s := (univ : Finset (Fin T))))
  calc
    _ ≤ (pairs.biUnion divisors).card := card_le_card cover
    _ ≤ ∑ e ∈ pairs, (divisors e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ pairs, K := sum_le_sum bound
    _ = _ := by simp [count]

/-- The factorial residue is coprime to the modulus exactly below its least prime factor. -/
theorem factorial_mod_coprime_iff_lt_minFac {N M : ℕ} (hN : 1 < N) :
    Nat.gcd (M.factorial % N) N = 1 ↔ M < N.minFac := by
  rw [← Nat.gcd_rec]
  exact Nat.coprime_factorial_iff (by omega)

/-- At the first noncoprime factorial, the gcd is exactly the least prime factor. -/
theorem factorial_mod_minFac_exact {N p : ℕ} (hN : 1 < N) (hp : p = N.minFac) :
    Nat.gcd (p.factorial % N) N = p := by
  have hpos : 0 < p := hp ▸ Nat.minFac_pos N
  have hd : p ∣ N := hp ▸ Nat.minFac_dvd N
  have hc : N.Coprime (p - 1).factorial := (Nat.coprime_factorial_iff (by omega)).2 (by omega)
  have hf : p.factorial = p * (p - 1).factorial := by
    cases p with
    | zero => omega
    | succ k => exact Nat.factorial_succ k
  rw [← Nat.gcd_rec, Nat.gcd_comm, hf, hc.symm.gcd_mul_right_cancel, Nat.gcd_eq_left hd]

/-- Between the prime factors of a semiprime, the factorial gcd equals the smaller prime. -/
theorem factorial_mod_semiprime_interval_exact {p q M : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h₁ : p ≤ M) (h₂ : M < q) : Nat.gcd (M.factorial % (p * q)) (p * q) = p := by
  have hc := hq.coprime_factorial_of_lt h₂
  rw [← Nat.gcd_rec, hc.gcd_mul_right_cancel, Nat.gcd_eq_left (hp.dvd_factorial.mpr h₁)]

end ECM

end ShorResearch
