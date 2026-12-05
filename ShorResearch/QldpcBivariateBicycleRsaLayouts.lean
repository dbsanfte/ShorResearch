import Mathlib.Tactic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-!
# Bivariate bicycle checks and RSA-2048 memory layouts

H80 constructs the X and Z checks from two binary convolution kernels. Reindexing
one convolution sum proves CSS orthogonality on any finite additive abelian group,
including the product of cyclic groups used for a bivariate bicycle code.

The layout counts use 12 storage slots per block for the raw compression ratios
and 11 for the whole-machine estimates, which reserve one slot for processing.
The final inequalities bound the Gross code's erasure moment and compare the
single-chain factors in H80's code-capacity model.
-/

namespace ShorResearch.QldpcBivariateBicycleRsaLayouts

/-- In characteristic two, the two orders of a product in a commutative ring sum to zero. -/
theorem bb_css_orthogonality {R : Type*} [CommRing R] [CharP R 2] (A B : R) :
    A * B + B * A = 0 := by
  rw [mul_comm B A, CharTwo.add_self_eq_zero]

/-- The binary convolution matrix for kernel `a` has entry `a (i - j)` in row `i`, column `j`. -/
def groupConvMatrix {G : Type*} [Sub G] (a : G → ZMod 2) : Matrix G G (ZMod 2) :=
  fun i j => a (i - j)

/-- Join two binary check matrices horizontally, indexing the left and right columns by a sum. -/
def horizCheckJoin {G : Type*} (A B : Matrix G G (ZMod 2)) : Matrix G (G ⊕ G) (ZMod 2) :=
  fun i => Sum.elim (A i) (B i)

/-- Over a finite additive abelian group, the checks `H_X = [A | B]` and
`H_Z = [Bᵀ | Aᵀ]` built from convolution matrices satisfy `H_X * H_Zᵀ = 0`. -/
theorem bb_css_matrix_orthogonality {G : Type*} [Fintype G] [AddCommGroup G]
    (a b : G → ZMod 2) :
    horizCheckJoin (groupConvMatrix a) (groupConvMatrix b) *
      (horizCheckJoin (groupConvMatrix b).transpose (groupConvMatrix a).transpose).transpose = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, horizCheckJoin, groupConvMatrix,
    Matrix.transpose_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
  have hconv : (∑ t : G, a (i - t) * b (t - j)) = ∑ t : G, b (i - t) * a (t - j) := by
    apply Fintype.sum_equiv ((Equiv.subLeft i).trans (Equiv.addRight j))
    intro t
    change a (i - t) * b (t - j) = b (i - (i - t + j)) * a (i - t + j - j)
    rw [show i - (i - t + j) = t - j by abel, add_sub_cancel_right, mul_comm]
  rw [hconv, CharTwo.add_self_eq_zero]

/-- The bivariate bicycle checks are orthogonal on the torus with periods `l` and `m`. -/
theorem bb_torus_css_orthogonality (l m : ℕ) [NeZero l] [NeZero m]
    (a b : ZMod l × ZMod m → ZMod 2) :
    horizCheckJoin (groupConvMatrix a) (groupConvMatrix b) *
      (horizCheckJoin (groupConvMatrix b).transpose (groupConvMatrix a).transpose).transpose = 0 :=
  bb_css_matrix_orthogonality a b

/-- Installed qubits for `K` cold slots at positive capacity `k` per block.
Each whole block uses `n` data and `n` check qubits, and `q` covers the shared interface. -/
def bbColdStorageQubits (K k n q : ℕ) : ℕ := ((K + k - 1) / k) * (2 * n) + q

/-- For positive capacity `k`, the rounded-up block count is the least count covering `K` slots. -/
theorem bb_block_count_minimal (K k b : ℕ) (hk : 0 < k) :
    (K + k - 1) / k ≤ b ↔ K ≤ b * k := by
  rw [Nat.div_le_iff_le_mul_add_pred hk, Nat.mul_comm k b]
  omega

/-- With all 12 slots usable, 1,280 slots take 107 blocks. The three block sizes
require 30,816, 61,632, and 77,040 physical qubits before the interface allowance. -/
theorem bb_rsa2048_cold_blocks (q : ℕ) :
    (1280 + 12 - 1) / 12 = (107 : ℕ) ∧
    bbColdStorageQubits 1280 12 144 q = 30816 + q ∧
    bbColdStorageQubits 1280 12 288 q = 61632 + q ∧
    bbColdStorageQubits 1280 12 360 q = 77040 + q := by
  norm_num [bbColdStorageQubits]

/-- Relative to 550,400 planar cold qubits, the three raw compression ratios
round to 17.86, 8.93, and 7.14 respectively. -/
theorem bb_cold_compression_ratios :
    (550400 / 30816 : ℚ) = 17200 / 963 ∧
    (550400 / 61632 : ℚ) = 8600 / 963 ∧
    (550400 / 77040 : ℚ) = 6880 / 963 := by
  norm_num

/-- Exact thresholds on the interface allowance for each cold layout to beat 550,400 qubits. -/
theorem bb_cold_saving_iff (q : ℕ) :
    (bbColdStorageQubits 1280 12 144 q < 550400 ↔ q < 519584) ∧
    (bbColdStorageQubits 1280 12 288 q < 550400 ↔ q < 488768) ∧
    (bbColdStorageQubits 1280 12 360 q < 550400 ↔ q < 473360) := by
  obtain ⟨_, h144, h288, h360⟩ := bb_rsa2048_cold_blocks q
  rw [h144, h288, h360]
  omega

/-- Qubits for one active port, including a processing unit of size `u`, a bridge
of length `2 * d - 1`, and two distance-`d` patches for staging and routing. -/
def bbActivePortQubits (u d : ℕ) : ℕ := u + (2 * d - 1) + 2 * (2 * (d + 1) ^ 2)

/-- Site counts for the six-port (`N`, `E`) and one-port (`S`, `T`) RSA-2048 layouts.
The six-port totals use less than 49% and one eighth of Gidney's 897,864 sites,
respectively. Each erasure-converted site in `E` and `T` uses two bare rails. -/
theorem bb_rsa2048_whole_machine_footprints :
    let N := bbColdStorageQubits 1280 11 288 (6 * bbActivePortQubits 158 25) + 257 * 1352
    let E := bbColdStorageQubits 1280 11 144 (6 * bbActivePortQubits 90 11) + 257 * 288
    let S := bbColdStorageQubits 1100 11 288 (bbActivePortQubits 158 25) + 143 * 1352
    let T := bbColdStorageQubits 1100 11 144 (bbActivePortQubits 90 11) + 143 * 288
    N = 432322 ∧ E = 111834 ∧ S = 253847 ∧ T = 70671 ∧
      (N : ℚ) / 897864 < 49 / 100 ∧ (E : ℚ) / 897864 < 1 / 8 ∧
      2 * E = 223668 ∧ 2 * T = 141342 := by
  norm_num [bbColdStorageQubits, bbActivePortQubits]

/-- The six-port erasure layout can add 3,165 or 18,165 sites under the two
strict ceilings. The one-port layout can add 9,328 sites and stay below 80,000. -/
theorem bb_erasure_footprint_headroom (r : ℕ) :
    (111834 + r < 115000 ↔ r < 3166) ∧
    (111834 + r < 130000 ↔ r < 18166) ∧
    (70671 + r < 80000 ↔ r < 9329) := by
  omega

/-- The factorial sum bounding the twelfth binomial moment of the Gross block's
weighted fault count in one erasure exposure is less than `16 / 10^17`. -/
theorem gross_erasure_moment_bound :
    (∑ j ∈ Finset.range 7,
      (0.14688 : ℚ) ^ (12 - 2 * j) * (0.00288 : ℚ) ^ j /
        ((Nat.factorial (12 - 2 * j) : ℚ) * Nat.factorial j)) < 16 / 10 ^ 17 := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Squared inequalities certify downward rounding of the unflagged chain base
to 0.0632 and upward rounding of the erasure-converted base to 0.00992. -/
theorem erasure_chain_base_rounding :
    (0.0632 : ℚ) ^ 2 < 4 * 0.001 * 0.999 ∧
    4 * (0.00002 : ℚ) * 0.999 < (0.00992 - 0.00098) ^ 2 := by
  norm_num

/-- At distance 12, erasure conversion reduces the rounded single-chain factor
by more than four billion. -/
theorem gross_code_erasure_gain :
    (0.00992 : ℚ) ^ 12 < (0.0632 : ℚ) ^ 12 / 4_000_000_000 := by
  norm_num

end ShorResearch.QldpcBivariateBicycleRsaLayouts
