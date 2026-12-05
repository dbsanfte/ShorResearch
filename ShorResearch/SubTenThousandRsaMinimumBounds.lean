import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Bounds for RSA-2048 layouts below 10,000 physical sites

H81 counts data qubits, syndrome ancillas and hot tiles under specified layout
conventions. The binary CSS results justify two ingredients of its memory ledgers:
the ranks of the hypergraph-product checks and the maximum weight needed for an
individual logical representative when stabilizers cover every coordinate.
-/

namespace ShorResearch.SubTenThousandRsaMinimumBounds

open Matrix
open scoped Kronecker

/-- Physical data-qubit floor for a BPT inequality with positive locality constant. -/
theorem bpt_bound {k d c N : ℚ} (hc : 0 < c) (h : k * d ^ 2 ≤ c * N) :
    k * d ^ 2 / c ≤ N :=
  (div_le_iff₀ hc).2 (by simpa [mul_comm] using h)

/-- Data-only floors when each of at least 1,024 patches uses at least `d ^ 2` sites. -/
theorem bpt_2d_impossibility_sub10k {k d N : ℕ}
    (hk : 1024 ≤ k) (h : k * d ^ 2 ≤ N) :
    (4 ≤ d → 10000 < N) ∧ (11 ≤ d → 123904 ≤ N) ∧ (25 ≤ d → 640000 ≤ N) := by
  have step (a : ℕ) (ha : a ≤ d) : 1024 * a ^ 2 ≤ N :=
    (Nat.mul_le_mul hk (Nat.pow_le_pow_left ha 2)).trans h
  exact ⟨fun hd => lt_of_lt_of_le (by decide : 10000 < 1024 * 4 ^ 2) (step 4 hd),
    step 11, step 25⟩

/-- Compact rotated patches exceed the cap from distance three onward. The floors
at distances six, seven and ten use H81's necessary distances for 99% erasure
conversion, 98% conversion and pure Pauli noise, respectively. -/
theorem compact_rotated_patch_2d_floors :
    1024 * (2 * 3 ^ 2 - 1) = 17408 ∧ 10000 < 17408 ∧
    1024 * (2 * 6 ^ 2 - 1) = 72704 ∧
    1024 * (2 * 7 ^ 2 - 1) = 99328 ∧
    1024 * (2 * 10 ^ 2 - 1) = 203776 ∧
    ∀ k d N : ℕ, 1024 ≤ k → k * (2 * d ^ 2 - 1) ≤ N → 3 ≤ d → 10000 < N := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro k d N hk h hd
  have hpatch := Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd 2)) 1
  exact lt_of_lt_of_le (by decide : 10000 < 1024 * (2 * 3 ^ 2 - 1))
    ((Nat.mul_le_mul hk hpatch).trans h)

/-- Two sufficient hot-patch counts and distances for the hot ALU alone to exceed the cap. -/
theorem hybrid_hot_alu_floor {k d N : ℕ} (h : 2 * k * d ^ 2 ≤ N) :
    (50 ≤ k → 11 ≤ d → 10000 < N) ∧ (100 ≤ k → 8 ≤ d → 10000 < N) := by
  have step (a b : ℕ) (ha : a ≤ k) (hb : b ≤ d) : 2 * a * b ^ 2 ≤ N :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) (Nat.pow_le_pow_left hb 2)).trans h
  exact ⟨fun hk hd =>
    lt_of_lt_of_le (by decide : 10000 < 2 * 50 * 11 ^ 2) (step 50 11 hk hd),
    fun hk hd =>
    lt_of_lt_of_le (by decide : 10000 < 2 * 100 * 8 ^ 2) (step 100 8 hk hd)⟩

/-- Gidney tile areas, the cost of three operands plus a twelve-tile factory,
and the cost of fifty hot tiles, at distances 25, 11 and 9. -/
theorem serial_three_tile_factory_floor :
    2 * (25 + 1) ^ 2 = 1352 ∧ 2 * (11 + 1) ^ 2 = 288 ∧ 2 * (9 + 1) ^ 2 = 200 ∧
    3 * 1352 = 4056 ∧ 12 * 1352 = 16224 ∧ 4056 + 16224 = 20280 ∧ 10000 < 20280 ∧
    3 * 288 + 12 * 288 = 4320 ∧ 4320 < 10000 ∧
    3 * 200 + 12 * 200 = 3000 ∧ 3000 < 10000 ∧
    50 * 1352 = 67600 ∧ 50 * 288 = 14400 ∧ 50 * 200 = 10000 := by
  decide

/-- Rate threshold for a CSS memory with one ancilla per independent check. -/
theorem css_parallel_rate_threshold {n k M : ℚ} (hn : 0 < n) (hk : 0 < k)
    (hM : 0 ≤ M) : 2 * n - k ≤ M ↔ 2 * k / (M + k) ≤ k / n := by
  rw [div_le_div_iff₀ (by linarith : 0 < M + k) hn]
  constructor <;> intro h
  · nlinarith [mul_nonneg (show 0 ≤ M + k - 2 * n by linarith) hk.le]
  · by_contra! hh
    nlinarith [mul_pos (show 0 < 2 * n - k - M by linarith) hk]

/-- Exact rates for 1,200 logical qubits in 7,000 sites, with parallel independent
checks or with 500 reusable ancillas. -/
theorem css_rate_numerical_thresholds :
    (2 * 1200 / (7000 + 1200) : ℚ) = 12 / 41 ∧
    (1200 / (7000 - 500) : ℚ) = 12 / 65 := by
  norm_num

/-- Charging one ancilla per independent check doubles the Singleton redundancy floor. -/
theorem css_singleton_physical_floor {k n d : ℕ} (hk : k ≤ n)
    (h : 2 * (d - 1) ≤ n - k) : k + 4 * (d - 1) ≤ 2 * n - k := by
  omega

/-- Join two binary matrices horizontally along their common row index. -/
def joinCols {a b c : Type*} (U : Matrix a b (ZMod 2)) (V : Matrix a c (ZMod 2)) :
    Matrix a (b ⊕ c) (ZMod 2) := fun i => Sum.elim (U i) (V i)

private theorem join_mul {a b c f : Type*} [Fintype b] [Fintype c]
    (U : Matrix a b (ZMod 2)) (V : Matrix a c (ZMod 2))
    (W : Matrix f b (ZMod 2)) (Y : Matrix f c (ZMod 2)) :
    joinCols U V * (joinCols W Y).transpose = U * W.transpose + V * Y.transpose := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, joinCols]

/-- The X and Z checks of a binary hypergraph product are orthogonal. -/
theorem hgp_css_orthogonality {r s m n : ℕ}
    (A : Matrix (Fin r) (Fin m) (ZMod 2)) (B : Matrix (Fin s) (Fin n) (ZMod 2)) :
    joinCols (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) (ZMod 2)))
      ((1 : Matrix (Fin r) (Fin r) (ZMod 2)) ⊗ₖ B.transpose) *
    (joinCols ((1 : Matrix (Fin m) (Fin m) (ZMod 2)) ⊗ₖ B)
      (A.transpose ⊗ₖ (1 : Matrix (Fin s) (Fin s) (ZMod 2)))).transpose = 0 := by
  rw [join_mul]
  simp only [← kroneckerMap_transpose, transpose_one, transpose_transpose,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  ext i j
  simp [← two_mul, show (2 : ZMod 2) = 0 by decide]

private theorem join_rank {a b c : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [Fintype c] (U : Matrix a b (ZMod 2)) (V : Matrix a c (ZMod 2))
    (W : Matrix b a (ZMod 2)) (h : U * W = 1) :
    (joinCols U V).rank = Fintype.card a := by
  apply le_antisymm (rank_le_card_height _)
  have eqn : joinCols U V *
      (joinCols W.transpose (0 : Matrix a c (ZMod 2))).transpose = 1 := by
    rw [join_mul]
    simpa using h
  have hle := rank_mul_le_left (joinCols U V)
    (joinCols W.transpose (0 : Matrix a c (ZMod 2))).transpose
  rwa [eqn, rank_one] at hle

/-- Right inverses of both classical checks give full row rank in each CSS sector. -/
theorem hgp_full_ranks {r s m n : ℕ}
    (A : Matrix (Fin r) (Fin m) (ZMod 2)) (B : Matrix (Fin s) (Fin n) (ZMod 2))
    (U : Matrix (Fin m) (Fin r) (ZMod 2)) (W : Matrix (Fin n) (Fin s) (ZMod 2))
    (ha : A * U = 1) (hb : B * W = 1) :
    let I := fun t : ℕ => (1 : Matrix (Fin t) (Fin t) (ZMod 2))
    (joinCols (A ⊗ₖ I n) (I r ⊗ₖ B.transpose)).rank = r * n ∧
    (joinCols (I m ⊗ₖ B) (A.transpose ⊗ₖ I s)).rank = m * s := by
  dsimp only
  constructor
  · convert join_rank _ _ (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) (ZMod 2))) ?_ using 1
    · simp
    · rw [← mul_kronecker_mul, ha, Matrix.one_mul, one_kronecker_one]
  · convert join_rank _ _ ((1 : Matrix (Fin m) (Fin m) (ZMod 2)) ⊗ₖ W) ?_ using 1
    · simp
    · rw [← mul_kronecker_mul, hb, Matrix.one_mul, one_kronecker_one]

/-- The Hamming weight of a binary vector counts its nonzero coordinates. -/
def hammingWeight {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- If the stabilizers cover every coordinate, each binary coset has a
representative occupying at most half the coordinates. -/
theorem exists_low_weight_coset_rep {n : ℕ} (S : AddSubgroup (Fin n → ZMod 2))
    (hcover : ∀ i : Fin n, ∃ s ∈ S, s i ≠ 0) (x : Fin n → ZMod 2) :
    ∃ s ∈ S, 2 * hammingWeight (x + s) ≤ n := by
  classical
  let occupied (i : Fin n) (s : S) : ℕ := if x i + s.val i ≠ 0 then 1 else 0
  have balance (i : Fin n) : (∑ s : S, 2 * occupied i s) = Fintype.card S := by
    obtain ⟨v, hv, hvi⟩ := hcover i
    let t : S := ⟨v, hv⟩
    -- Translating by t toggles coordinate i and permutes the stabilizers.
    calc
      (∑ s : S, 2 * occupied i s) = 2 * (∑ s : S, occupied i s) := (Finset.mul_sum ..).symm
      _ = (∑ s : S, occupied i s) + ∑ s : S, occupied i ((Equiv.addRight t) s) := by
        rw [Equiv.sum_comp (Equiv.addRight t) (occupied i), two_mul]
      _ = ∑ _s : S, 1 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s _
        change (if x i + s.val i ≠ 0 then 1 else 0) +
          (if x i + (s.val i + v i) ≠ 0 then 1 else 0) = 1
        rw [← add_assoc]
        have flip : ∀ a b : ZMod 2, b ≠ 0 →
            (if a ≠ 0 then 1 else 0) + (if a + b ≠ 0 then 1 else 0) = (1 : ℕ) := by decide
        exact flip _ _ hvi
      _ = Fintype.card S := by simp
  have total : (∑ s : S, 2 * hammingWeight (x + s.val)) = ∑ _s : S, n := by
    simp only [hammingWeight, Finset.card_filter]
    change (∑ s : S, 2 * ∑ i, occupied i s) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [balance, Nat.mul_comm]
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty total.le
  exact ⟨s.val, s.property, hs⟩

/-- With 152 workspace qubits, the rounded Ekerå input registers first fit the
1,224 logical slots of the 9,739-site layout at positive parameter 43. -/
theorem cain_9739_ekera_width_crossing :
    let m := fun s : ℕ => 1024 + 2 * ((1024 + s - 1) / s)
    m 42 + 152 = 1226 ∧ 1224 < m 42 + 152 ∧
    m 43 + 152 = 1224 ∧ m 43 + 152 ≤ 1224 ∧
    m 64 + 152 = 1208 ∧ m 64 + 152 ≤ 1224 ∧
    (∀ s : ℕ, 0 < s → s < 43 → 1224 < m s + 152) ∧
    (∀ s : ℕ, 43 ≤ s → m s + 152 ≤ 1224) := by
  dsimp only
  have fits (s : ℕ) (hs : 0 < s) :
      1024 + 2 * ((1024 + s - 1) / s) + 152 ≤ 1224 ↔ 43 ≤ s := by
    have hdiv := Nat.div_le_iff_le_mul_add_pred (a := 1024 + s - 1) (c := 24) hs
    omega
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    fun s hs hlt => lt_of_not_ge (fun h => hlt.not_ge ((fits s hs).mp h)),
    fun s hs => (fits s (by omega)).mpr hs⟩

/-- Exact HGP and BCH parameters, memory and machine site totals, maximum
representative weights, and the remaining 80 sites under the strict cap. -/
theorem hgp_and_sub10k_ledger_params :
    31 ^ 2 + 10 ^ 2 = 1061 ∧ 21 ^ 2 = 441 ∧ 3 * (2 * 1061 - 441) = 5043 ∧
    63 ^ 2 + 18 ^ 2 = 4293 ∧ 45 ^ 2 = 2025 ∧ 2 * 4293 - 2025 = 6561 ∧
    53 ^ 2 + 18 ^ 2 = 3133 ∧ 35 ^ 2 = 1225 ∧ 2 * 3133 - 1225 = 5041 ∧
    5 * 241 = 1205 ∧ 5 * (2 * 511 - 241) = 3905 ∧ 4350 + 1563 = 5913 ∧
    5913 + 367 + 2565 + 894 = 9739 ∧
    (4350 + 1575) + 4 * 13 + (64 * 13 + 1) + (2175 + 7 + 1) = 8993 ∧
    8993 + 511 + 270 = 9774 ∧ 8993 + 5 * (126 + 63) = 9938 ∧
    (4350 + 1575) + (511 + 270) + (511 + 270 + 1) + (2175 + 255 + 1) = 9919 ∧
    9919 + 80 = 9999 ∧ 4350 / 2 = 2175 ∧ 511 / 2 = 255 ∧ 9919 < 10000 := by
  decide

end ShorResearch.SubTenThousandRsaMinimumBounds
