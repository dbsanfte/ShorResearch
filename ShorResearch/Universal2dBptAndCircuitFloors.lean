import Mathlib.Tactic

/-!
# Finite 2D stabilizer bounds and circuit failure floors

H83's geometric input is the bipartition inequality for each translated cut.
The position map records the residue of each occupied site, so distinct qubits
may have the same residue. The noise calculations use independent locations at
fault probability (1/1000).
-/

namespace ShorResearch.Universal2dBptAndCircuitFloors

/-- If every translate of a window contains at least `k` sites, summing over offsets
counts each of the `n` sites exactly `W.card` times. -/
theorem translates {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {n k : ℕ} (W : Finset G) (pos : Fin n → G)
    (cuts : ∀ u : G, k ≤ ∑ x, if pos x - u ∈ W then 1 else 0) :
    k * Fintype.card G ≤ W.card * n := by
  have frequency (x : Fin n) :
      (∑ u : G, if pos x - u ∈ W then 1 else 0 : ℕ) = W.card := by
    calc
      _ = ∑ y : G, if y ∈ W then 1 else 0 :=
        (Equiv.subLeft (pos x)).sum_comp (fun y => if y ∈ W then 1 else 0)
      _ = W.card := by simp
  calc
    k * Fintype.card G = ∑ _ : G, k := by simp [Nat.mul_comm]
    _ ≤ ∑ u, ∑ x, if pos x - u ∈ W then 1 else 0 :=
      Finset.sum_le_sum fun u _ => cuts u
    _ = ∑ x, ∑ u, if pos x - u ∈ W then 1 else 0 := Finset.sum_comm
    _ = W.card * n := by
      simp_rw [frequency]
      simp [Nat.mul_comm]

/-- Each site belongs to the corner window on `t ^ 2` of the `s ^ 2` torus offsets. -/
theorem corners {s t n k : ℕ} [NeZero s] (I : Finset (ZMod s))
    (size : I.card = t) (pos : Fin n → ZMod s × ZMod s)
    (cuts : ∀ u, k ≤ ∑ x, if pos x - u ∈ I ×ˢ I then 1 else 0) :
    k * s ^ 2 ≤ t ^ 2 * n := by
  simpa [Fintype.card_prod, ZMod.card, size, pow_two] using translates (I ×ˢ I) pos cuts

/-- Period of the corner partition at distance `d` and corridor width `t`. -/
def side (d t : ℕ) : ℕ := t + (d - 1) / (4 * t)

/-- The corner inequality gives the 2D BPT coefficient `16 * t ^ 4` for generators
in boxes of side `t + 1`. At small distances the dimension bound suffices. -/
theorem bpt {k n d t : ℕ} (ht : 0 < t) (kn : k ≤ n)
    (cornerBound : 4 * t ^ 2 < d → k * side d t ^ 2 ≤ t ^ 2 * n) :
    k * d ^ 2 ≤ 16 * t ^ 4 * n := by
  by_cases h : 4 * t ^ 2 < d
  · have hdiv := Nat.lt_mul_div_succ (d - 1) (show 0 < 4 * t by omega)
    have hside : d ≤ 4 * t * side d t := by
      unfold side
      rw [Nat.mul_add]
      rw [Nat.mul_add] at hdiv
      have := Nat.le_mul_of_pos_right (4 * t) ht
      omega
    calc
      k * d ^ 2 ≤ k * (4 * t * side d t) ^ 2 :=
        Nat.mul_le_mul_left k (Nat.pow_le_pow_left hside 2)
      _ = (4 * t) ^ 2 * (k * side d t ^ 2) := by ring
      _ ≤ (4 * t) ^ 2 * (t ^ 2 * n) := Nat.mul_le_mul_left _ (cornerBound h)
      _ = 16 * t ^ 4 * n := by ring
  · calc
      k * d ^ 2 ≤ n * (4 * t ^ 2) ^ 2 :=
        Nat.mul_le_mul kn (Nat.pow_le_pow_left (Nat.le_of_not_gt h) 2)
      _ = 16 * t ^ 4 * n := by ring

/-- Averaging the corridor columns over one horizontal period gives the finite strip bound. -/
theorem strip_averaging {k n d t : ℕ} (ht : 0 < t)
    (I : Finset (ZMod (t + (d - 1) / t))) (size : I.card = t)
    (pos : Fin n → ZMod (t + (d - 1) / t))
    (cuts : ∀ u, k ≤ ∑ x, if pos x - u ∈ I then 1 else 0) :
    k * (t + (d - 1) / t) ≤ t * n := by
  let : NeZero (t + (d - 1) / t) := ⟨(Nat.add_pos_left ht _).ne'⟩
  simpa [ZMod.card, size] using translates I pos cuts

/-- For unit corridors, distance at least ten and 1,024 logical qubits require
at least 10,240 data qubits. -/
theorem strips {k n d t : ℕ} (cut : k * (t + (d - 1) / t) ≤ t * n)
    (ht : t = 1) (width : 1024 ≤ k) (dist : 10 ≤ d) : 10240 ≤ n := by
  subst t
  have hd : 1 + (d - 1) = d := by omega
  exact (Nat.mul_le_mul width dist).trans (by simpa only [Nat.div_one, hd, Nat.one_mul] using cut)

/-- For the unit-width strip bound, allocating one ancilla per independent check
gives the stated total-site floors at distances ten, seven and six. -/
theorem strips_parallel_ancilla_floors {k n d N : ℕ} (width : 1024 ≤ k)
    (cut : k * d ≤ n) (ancillas : 2 * n - k ≤ N) :
    (10 ≤ d → 19456 ≤ N) ∧ (7 ≤ d → 13312 ≤ N) ∧ (6 ≤ d → 11264 ≤ N) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hd <;>
    have := (Nat.mul_le_mul_left k hd).trans cut <;> omega

/-- Twice the trinomial failure numerator at distance `d`. Votes for, against and
neutral have weights `a`, `b` and `c`. A loss counts twice and a tie counts once. -/
def twiceNum (d a b c : ℕ) : ℕ :=
  ((List.range (d + 1)).map fun i =>
    ((List.range (d - i + 1)).map fun j =>
      (if i < j then 2 else if i = j then 1 else 0) *
        d.choose i * (d - i).choose j * a ^ i * b ^ j * c ^ (d - i - j)).sum).sum

/-- The trinomial failure probability exceeds `10⁻¹⁵` after clearing denominators. -/
def above (d a b c : ℕ) : Prop :=
  2 * (a + b + c) ^ d < 10 ^ 15 * twiceNum d a b c

instance (d a b c : ℕ) : Decidable (above d a b c) :=
  inferInstanceAs (Decidable (_ < _))

/-- Adjacent distances straddle the failure threshold for data exposure (10, 7, 6)
and one CNOT layer (8, 6, 6), in order of 0%, 98% and 99% erasure conversion. -/
theorem crossings :
    (above 9 2997 1 2 ∧ ¬ above 10 2997 1 2) ∧
    (above 6 149850 1 149 ∧ ¬ above 7 149850 1 149) ∧
    (above 5 299700 1 299 ∧ ¬ above 6 299700 1 299) ∧
    (above 7 14985 1 14 ∧ ¬ above 8 14985 1 14) ∧
    (above 5 749250 1 749 ∧ ¬ above 6 749250 1 749) ∧
    (above 5 1498500 1 1499 ∧ ¬ above 6 1498500 1 1499) := by decide

/-- Total sites for 1,024 compact rotated patches at the three data-exposure crossings. -/
theorem patches :
    (1024 * (2 * 10 ^ 2 - 1) : ℕ) = 203776 ∧
    (1024 * (2 * 7 ^ 2 - 1) : ℕ) = 99328 ∧
    (1024 * (2 * 6 ^ 2 - 1) : ℕ) = 72704 := by decide

/-- Cleared-denominator BCH certificate. The hidden-Z rate over 121 idles and 135
CNOTs exceeds 47/1000, where the 16-flip term alone exceeds the failure budget. -/
theorem bchCert :
    1000 * 1498 ^ 121 * 7492 ^ 135 < (906 * 1499 ^ 121 * 7493 ^ 135 : ℕ) ∧
    1000 ^ 31 < (10 ^ 15 * (31 : ℕ).choose 16 * 47 ^ 16 * 953 ^ 15) := by decide

/-- The hidden-Z binomial tail for one weight-256 BCH basis interval exceeds `10⁻¹⁵`. -/
theorem bch_tail_floor :
    let q : ℚ := (1 - (1498 / 1499) ^ 121 * (7492 / 7493) ^ 135) / 2
    1 / 10 ^ 15 <
      ∑ j ∈ Finset.Icc 16 31, ((31 : ℕ).choose j : ℚ) * q ^ j * (1 - q) ^ (31 - j) := by
  intro q
  have hq : (47 / 1000 : ℚ) ≤ q := by norm_num [q]
  have hc : (9 / 10 : ℚ) ≤ 1 - q := by norm_num [q]
  have hq₀ : 0 ≤ q := le_trans (by norm_num : (0 : ℚ) ≤ 47 / 1000) hq
  have hc₀ : 0 ≤ 1 - q := le_trans (by norm_num : (0 : ℚ) ≤ 9 / 10) hc
  calc
    (1 / 10 ^ 15 : ℚ) < ((31 : ℕ).choose 16 : ℚ) * (47 / 1000) ^ 16 * (9 / 10) ^ 15 :=
      by norm_num [show (31 : ℕ).choose 16 = 300540195 by decide]
    _ ≤ ((31 : ℕ).choose 16 : ℚ) * q ^ 16 * (1 - q) ^ 15 := by gcongr
    _ ≤ _ := Finset.single_le_sum
      (f := fun j => ((31 : ℕ).choose j : ℚ) * q ^ j * (1 - q) ^ (31 - j))
      (fun j _ => by positivity) (Finset.mem_Icc.mpr (by decide : 16 ≤ 16 ∧ 16 ≤ 31))

/-- The chance of at least one bare-ancilla CNOT fault exceeds 15% at weight 168
and 22% at weight 256, by bounding the complementary no-fault probabilities. -/
theorem anyFault :
    100 * 999 ^ 168 < (85 * 1000 ^ 168 : ℕ) ∧
    100 * 999 ^ 256 < (78 * 1000 ^ 256 : ℕ) := by decide

/-- Covering every coordinate in each CSS basis with independent checks of weight
at most twelve bounds the encoded dimension and gives two finite data-qubit floors. -/
theorem css_weight_12_coverage_floor {n k rX rZ : ℕ} (kn : k ≤ n)
    (coverX : n ≤ 12 * rX) (coverZ : n ≤ 12 * rZ) (rank : rX + rZ = n - k) :
    6 * k ≤ 5 * n ∧ (1024 ≤ k → 1229 ≤ n) ∧ (1200 ≤ k → 1440 ≤ n) := by
  omega

end ShorResearch.Universal2dBptAndCircuitFloors
