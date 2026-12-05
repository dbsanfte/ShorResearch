import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Tensor-network rank barriers and the number field sieve minimax bound

A separator bounds the rank of a tensor-network cut. Square Vandermonde minors
and Sylvester's inequality give post-QFT cut ranks in two rectangular regimes.
For a sum of product states, the local correlation matrix factors through pairs
of summand indices.

The number field sieve results relate integral polynomial heights and resultants
to a continuous cubic budget. Two explicit quadratics distinguish the common-root
resultant from the two resultants against a sieve polynomial.
-/

namespace ShorResearch

open scoped Matrix
open Finset

noncomputable section

section Separators

/-- A cut through `s` bonds of dimension `χ` factors through a space of dimension `χ ^ s`. -/
theorem tensor_network_separator_rank_bound {L R : Type*} [Fintype R] {s χ : ℕ}
    (X : Matrix L (Fin (χ ^ s)) ℂ) (Y : Matrix (Fin (χ ^ s)) R ℂ) {h : ℝ}
    (hh : h ≤ ((X * Y).rank : ℝ)) : h ≤ (χ : ℝ) ^ s := by
  have bound := (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width
  simp only [Fintype.card_fin] at bound
  exact hh.trans (by exact_mod_cast bound)

/-- Inverting the rank bound on a grid cut gives a lower bound on its bond dimension. -/
theorem peps_grid_bond_lower_bound {h χ : ℝ} {l : ℕ} (hh : 0 ≤ h) (hc : 0 ≤ χ)
    (hb : h ≤ χ ^ (l + 1)) : h ^ ((l + 1 : ℝ)⁻¹) ≤ χ := by
  apply (Real.rpow_inv_le_iff_of_pos hh hc (by positivity)).2
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast]
  exact hb

/-- A polynomial bond dimension requires cut width at least the log-rank divided by log-bond. -/
theorem poly_bond_cut_width_lower_bound {h m K s : ℝ} (hh : 0 < h) (hm : 0 < m)
    (hd : 0 < K * Real.log m) (hb : h ≤ (m ^ K) ^ s) :
    Real.log h / (K * Real.log m) ≤ s := by
  apply (div_le_iff₀ hd).2
  have hlog := Real.log_le_log hh hb
  rw [Real.log_rpow (Real.rpow_pos_of_pos hm K), Real.log_rpow hm] at hlog
  linarith only [hlog]

end Separators

section Vandermonde

/-- The rectangular Vandermonde matrix on the nodes `a`, with powers from zero to `M - 1`. -/
def vandermondeRect {I : Type*} (M : ℕ) (a : I → ℂ) : Matrix I (Fin M) ℂ :=
  fun i j => a i ^ j.val

/-- The geometric sum on each cut entry factors through the two Vandermonde matrices. -/
theorem vandermonde_post_qft_factorization {L R : Type*} (M : ℕ) (a : L → ℂ) (b : R → ℂ) :
    (fun i k => ∑ j : Fin M, (a i * b k) ^ j.val) =
      vandermondeRect M a * (vandermondeRect M b).transpose := by
  ext i k
  simp [Matrix.mul_apply, vandermondeRect, mul_pow, Matrix.transpose_apply]

/-- Distinct nodes on each side make the square post-QFT product nonsingular. -/
theorem vandermonde_post_qft_square_full_rank {B : ℕ} (a b : Fin B → ℂ)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (vandermondeRect B a * (vandermondeRect B b).transpose).rank = B := by
  change (Matrix.vandermonde a * (Matrix.vandermonde b).transpose).rank = B
  have hd : (Matrix.vandermonde a * (Matrix.vandermonde b).transpose).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr ha)
      (Matrix.det_vandermonde_ne_zero_iff.mpr hb)
  simpa using Matrix.rank_of_det_ne_zero hd

/-- Selecting the first `M` nodes on each side gives a nonsingular minor of size `M`. -/
theorem vandermonde_post_qft_rank_eq_M_of_le {M B : ℕ} (hMB : M ≤ B) (a b : Fin B → ℂ)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (vandermondeRect M a * (vandermondeRect M b).transpose).rank = M := by
  let e := Fin.castLE hMB
  have he : Function.Injective e := Fin.castLE_injective hMB
  let A := vandermondeRect M a
  let C := (vandermondeRect M b).transpose
  apply le_antisymm ((Matrix.rank_mul_le_left A C).trans A.rank_le_width)
  calc
    M = (vandermondeRect M (a ∘ e) * (vandermondeRect M (b ∘ e)).transpose).rank :=
      (vandermonde_post_qft_square_full_rank _ _ (ha.comp he) (hb.comp he)).symm
    _ ≤ _ := (A * C).rank_submatrix_le e e

private theorem vandermonde_full_row_rank {B M : ℕ} (hBM : B ≤ M)
    (a : Fin B → ℂ) (ha : Function.Injective a) : (vandermondeRect M a).rank = B := by
  apply le_antisymm (Matrix.rank_le_height _)
  calc
    B = (Matrix.vandermonde a).rank := by
      simpa using (Matrix.rank_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr ha)).symm
    _ ≤ _ := (vandermondeRect M a).rank_submatrix_le id (Fin.castLE hBM)

/-- Rank–nullity on the image of the right factor gives Sylvester's rank inequality. -/
private theorem sylvester_rank_inequality {B M : ℕ}
    (X : Matrix (Fin B) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin B) ℂ) :
    X.rank + Y.rank ≤ M + (X * Y).rank := by
  let f := X.mulVecLin
  let W := LinearMap.range Y.mulVecLin
  have hker : Module.finrank ℂ (f.domRestrict W).ker ≤ Module.finrank ℂ f.ker := by
    rw [← Submodule.finrank_map_subtype_eq W, LinearMap.ker_domRestrict,
      Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have hX : X.rank + Module.finrank ℂ f.ker = M := by
    simpa [Matrix.rank, f] using f.finrank_range_add_finrank_ker
  have hXY : (X * Y).rank + Module.finrank ℂ (f.domRestrict W).ker = Y.rank := by
    have hrange : (X * Y).mulVecLin.range = (f.domRestrict W).range := by
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_domRestrict]
    change Module.finrank ℂ (X * Y).mulVecLin.range + _ = _
    rw [hrange]
    exact (f.domRestrict W).finrank_range_add_finrank_ker
  omega

/-- With at least `B` columns, each factor has full row rank before transposing the right one. -/
theorem vandermonde_post_qft_sylvester_lower_bound {B M : ℕ} (hBM : B ≤ M) (_hMB : M ≤ 2 * B)
    (a b : Fin B → ℂ) (ha : Function.Injective a) (hb : Function.Injective b) :
    2 * B - M ≤ (vandermondeRect M a * (vandermondeRect M b).transpose).rank := by
  have h := sylvester_rank_inequality (vandermondeRect M a) (vandermondeRect M b).transpose
  rw [Matrix.rank_transpose, vandermonde_full_row_rank hBM a ha,
    vandermonde_full_row_rank hBM b hb] at h
  omega

end Vandermonde

section Correlations

variable {L R P T : Type*}

/-- The matrix element of the operator `O` between the bra of `x` and the ket of `y`. -/
def pauliBracket {I : Type*} [Fintype I] (x y : I → ℂ) (O : Matrix I I ℂ) : ℂ :=
  star x ⬝ᵥ (O *ᵥ y)

/-- The coordinate vector of a pure tensor in a product basis. -/
def tensorProdVec (u : L → ℂ) (v : R → ℂ) (z : L × R) : ℂ := u z.1 * v z.2

/-- The Kronecker product of two local operators in the product basis. -/
def kronOp (O : Matrix L L ℂ) (N : Matrix R R ℂ) : Matrix (L × R) (L × R) ℂ :=
  fun z w => O z.1 w.1 * N z.2 w.2

variable [Fintype L] [Fintype R]

private theorem pauliBracket_tensor (a c : L → ℂ) (b d : R → ℂ)
    (O : Matrix L L ℂ) (N : Matrix R R ℂ) :
    pauliBracket (tensorProdVec a b) (tensorProdVec c d) (kronOp O N) =
      pauliBracket a c O * pauliBracket b d N := by
  have hvec : kronOp O N *ᵥ tensorProdVec c d = tensorProdVec (O *ᵥ c) (N *ᵥ d) := by
    funext z
    simp only [Matrix.mulVec, dotProduct, tensorProdVec, kronOp, Fintype.sum_prod_type,
      Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [pauliBracket, hvec]
  simp only [pauliBracket, dotProduct, Pi.star_apply, tensorProdVec, star_mul,
    Fintype.sum_prod_type, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A decomposition into `D` product vectors bounds the local correlation rank by `D ^ 2`. -/
theorem camps_pauli_correlation_rank_le_sq [Fintype T] {D : ℕ} (ψ : L × R → ℂ)
    (a : Fin D → L → ℂ) (b : Fin D → R → ℂ)
    (hs : ∀ z, ψ z = ∑ j, tensorProdVec (a j) (b j) z)
    (O : P → Matrix L L ℂ) (N : T → Matrix R R ℂ) :
    (Matrix.of fun p t => pauliBracket ψ ψ (kronOp (O p) (N t))).rank ≤ D ^ 2 := by
  let X : Matrix P (Fin D × Fin D) ℂ := fun p ij => pauliBracket (a ij.1) (a ij.2) (O p)
  let Y : Matrix (Fin D × Fin D) T ℂ := fun ij t => pauliBracket (b ij.1) (b ij.2) (N t)
  have hψ : ψ = ∑ j, tensorProdVec (a j) (b j) := by
    funext z
    simpa only [Finset.sum_apply] using hs z
  have hfactor : (Matrix.of fun p t => pauliBracket ψ ψ (kronOp (O p) (N t))) = X * Y := by
    ext p t
    rw [Matrix.of_apply, hψ, pauliBracket, star_sum, Matrix.mulVec_sum, sum_dotProduct]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [dotProduct_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact pauliBracket_tensor _ _ _ _ _ _
  rw [hfactor]
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
    (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width

/-- A simultaneous unitary change of state and observable preserves the expectation. -/
theorem camps_unitary_conjugation_invariance {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℂ) (U O : Matrix I I ℂ) (hU : U.conjTranspose * U = 1) :
    pauliBracket (U *ᵥ x) (U *ᵥ x) (U * O * U.conjTranspose) = pauliBracket x x O := by
  unfold pauliBracket
  rw [Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (U * O), hU, Matrix.mul_one,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Invertible changes of the two local operator bases preserve correlation rank. -/
theorem camps_local_basis_change_rank_eq [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]
    (C : Matrix P T ℂ) (U : Matrix P P ℂ) (V : Matrix T T ℂ) (hu : U.det ≠ 0) (hv : V.det ≠ 0) :
    (U * C * V).rank = C.rank := by
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hv,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hu]

/-- Reduction of the unit-sphere equation modulo four forces a primitive denominator to be odd. -/
theorem camps_bloch_denominator_odd {a b c d : ℤ} (hs : a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2)
    (hp : ¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d)) : Odd d := by
  have hmod := congrArg (· % 4) hs
  rw [Int.add_emod, Int.add_emod (a ^ 2), Int.sq_emod_four, Int.sq_emod_four,
    Int.sq_emod_four, Int.sq_emod_four] at hmod
  rw [Int.odd_iff]
  omega

/-- The lower and upper exponential bounds on the odd support size force zero nullity. -/
theorem camps_nullity_squeeze_zero {ν u : ℕ} (_hu : 1 ≤ u) (h₃ : 3 ^ ν ≤ u) (h₂ : u ≤ 2 ^ ν) :
    ν = 0 := by
  by_contra hn
  exact (not_lt_of_ge (h₃.trans h₂)) (Nat.pow_lt_pow_left (by decide) hn)

end Correlations

section Sieve

open Polynomial

/-- A common root modulo `N` makes the integral Bézout combination for the resultant divisible. -/
theorem nfs_common_root_dvd_resultant (f g : ℤ[X]) (N m : ℤ)
    (hd : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0) (hf : N ∣ f.eval m) (hg : N ∣ g.eval m) :
    N ∣ f.resultant g f.natDegree g.natDegree := by
  obtain ⟨p, q, _, _, h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl hd
  have he := congrArg (Polynomial.eval m) h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at he
  exact he ▸ dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left hg _)

/-- The maximum absolute value of a coefficient of an integer polynomial, including the zero case. -/
def polyMaxCoeff (f : ℤ[X]) : ℕ :=
  (range (f.natDegree + 1)).sup fun i => (f.coeff i).natAbs

/-- A nonzero evaluation divisible by `N` bounds its size by the polynomial height and degree. -/
theorem nfs_height_degree_tradeoff (f : ℤ[X]) (N m : ℤ) (hm : 1 ≤ m.natAbs)
    (hv : f.eval m ≠ 0) (h : N ∣ f.eval m) :
    N.natAbs ≤ (f.natDegree + 1) * polyMaxCoeff f * m.natAbs ^ f.natDegree := by
  refine (Nat.le_of_dvd (Int.natAbs_pos.mpr hv) (Int.natAbs_dvd_natAbs.mpr h)).trans ?_
  have hterm (i : ℕ) (hi : i ∈ range (f.natDegree + 1)) :
      |f.coeff i * m ^ i| ≤ (polyMaxCoeff f : ℤ) * |m| ^ f.natDegree := by
    have hcoeff : (f.coeff i).natAbs ≤ polyMaxCoeff f :=
      Finset.le_sup (f := fun j => (f.coeff j).natAbs) hi
    have hprod := Nat.mul_le_mul hcoeff (pow_le_pow_right₀ hm (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [abs_mul, abs_pow]
    simpa only [Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs] using
      (show (((f.coeff i).natAbs * m.natAbs ^ i : ℕ) : ℤ) ≤
        ((polyMaxCoeff f * m.natAbs ^ f.natDegree : ℕ) : ℤ) by exact_mod_cast hprod)
  have hsum := (Finset.abs_sum_le_sum_abs (fun i => f.coeff i * m ^ i) _).trans
    (Finset.sum_le_card_nsmul _ _ _ hterm)
  rw [← Polynomial.eval_eq_sum_range] at hsum
  simp only [card_range, nsmul_eq_mul] at hsum
  zify
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Int.natCast_natAbs, mul_assoc] using hsum

/-- In dimension at least two, the isotropic dimension factor lies in `[1/2, 1)`. -/
theorem nfs_dimension_factor_bounds {k : ℝ} (hk : 2 ≤ k) :
    1 / 2 ≤ (k - 1) / k ∧ (k - 1) / k < 1 := by
  have hp : 0 < k := by linarith
  exact ⟨(le_div_iff₀ hp).2 (by linarith), (div_lt_iff₀ hp).2 (by linarith)⟩

/-- The dimension factor is strictly increasing on positive dimensions. -/
theorem nfs_dimension_factor_strict_mono {j k : ℝ} (hj : 0 < j) (hk : j < k) :
    (j - 1) / j < (k - 1) / k := by
  apply (div_lt_div_iff₀ hj (hj.trans hk)).2
  nlinarith

/-- The larger degree times the total log-height dominates the two cross-weighted heights. -/
theorem nfs_height_split_max_degree {d₁ d₂ r₁ r₂ Λ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (h : Λ ≤ d₂ * r₁ + d₁ * r₂) : Λ ≤ max d₁ d₂ * (r₁ + r₂) := by
  rw [mul_add]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right ..) h₁)
    (mul_le_mul_of_nonneg_right (le_max_left ..) h₂))

/-- A bound on the sum of two nonnegative costs bounds four times their product. -/
theorem nfs_amgm_balance {a c z : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a + c ≤ z) :
    4 * a * c ≤ z ^ 2 := by
  have hs := (sq_le_sq₀ (add_nonneg ha hc) ((add_nonneg ha hc).trans h)).2 h
  nlinarith [sq_nonneg (a - c)]

/-- Under the linear cap, the parabola peaks at the reciprocal of `max 2 w`. -/
theorem nfs_omega_peak_max {x w : ℝ} (cap : x * w ≤ 1) :
    x * (1 - x) ≤ (1 / max 2 w) * (1 - 1 / max 2 w) := by
  rcases le_total w 2 with h | h
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (2 * x - 1)]
  · rw [max_eq_right h]
    have hp : 0 < w := by linarith
    have hx : x ≤ 1 / w := (le_div_iff₀ hp).2 cap
    have hu : 1 / w ≤ 1 / 2 := (div_le_div_iff₀ hp (by norm_num)).2 (by linarith)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1 - 1 / w - x by linarith)]

/-- The simultaneous sieve and linear-algebra budgets imply a cubic bound on the product of costs. -/
theorem nfs_universal_cubic_minimax {a c b v t w : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hv : 0 < v) (hvt : v ≤ t) (cap : w * b ≤ t) (budget : a * v + c ≤ 3 * b * (v - b)) :
    4 * (a * c) ≤ 9 * t ^ 3 * ((1 / max 2 w) * (1 - 1 / max 2 w)) ^ 2 := by
  have ht := hv.trans_le hvt
  have hs : a * v ≤ (3 * b) * v := by nlinarith only [budget, hc, sq_nonneg b]
  have he : a * t + c ≤ 3 * b * (t - b) := by
    nlinarith only [budget, mul_nonneg (sub_nonneg.mpr (le_of_mul_le_mul_right hs hv))
      (sub_nonneg.mpr hvt)]
  have hx : b / t * w ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    linarith
  let y := (1 / max 2 w) * (1 - 1 / max 2 w)
  have hq : b * (t - b) ≤ t ^ 2 * y := calc
    _ = t ^ 2 * ((b / t) * (1 - b / t)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (nfs_omega_peak_max hx) (sq_nonneg t)
  have hsum : a * t + c ≤ 3 * (t ^ 2 * y) := by linarith
  have hprod := nfs_amgm_balance (mul_nonneg ha ht.le) hc hsum
  apply le_of_mul_le_mul_right (a := t) _ ht
  change 4 * (a * c) * t ≤ 9 * t ^ 3 * y ^ 2 * t
  nlinarith only [hprod]

/-- For exponent two, the cubic bound simplifies to the integer coefficients 64 and 9. -/
theorem nfs_cubic_minimax_omega_two {a c b v t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hv : 0 < v) (hvt : v ≤ t) (cap : 2 * b ≤ t) (budget : a * v + c ≤ 3 * b * (v - b)) :
    64 * (a * c) ≤ 9 * t ^ 3 := by
  have h := nfs_universal_cubic_minimax ha hc hv hvt cap budget
  norm_num at h
  linarith

/-- The quadratics share a root modulo `N` and have resultant `N ^ 2`, while both
resultants against the sieve polynomial `X` equal one. -/
theorem nfs_quadratic_unit_resultant_counterexample (N : ℤ) :
    let f₁ : ℤ[X] := X ^ 2 + C (N - 2) * X + 1
    let f₂ : ℤ[X] := X ^ 2 + C (2 * N - 2) * X + 1
    (N ∣ f₁.eval 1 ∧ N ∣ f₂.eval 1) ∧ f₁.resultant f₂ 2 2 = N ^ 2 ∧
      f₁.resultant X 2 1 = 1 ∧ f₂.resultant X 2 1 = 1 := by
  intro f₁ f₂
  have unitRes (u : ℤ) : (X ^ 2 + C u * X + 1).resultant X 2 1 = 1 := by
    have hd : (X ^ 2 + C u * X + 1).natDegree ≤ 2 := by compute_degree
    have h := resultant_X_sub_C_right (X ^ 2 + C u * X + 1) 2 0 hd
    rw [C_0, sub_zero] at h
    simpa using h
  refine ⟨⟨?_, ?_⟩, ?_, unitRes _, unitRes _⟩
  · have heval : f₁.eval 1 = N := by simp [f₁]; ring
    rw [heval]
  · have heval : f₂.eval 1 = 2 * N := by simp [f₂]; ring
    rw [heval]
    exact dvd_mul_left N 2
  · have hdiff : f₂ = C N * X + f₁ * 1 := by
      dsimp [f₁, f₂]
      simp only [map_sub, map_mul, map_ofNat]
      ring
    have hd : f₁.natDegree ≤ 2 := by dsimp [f₁]; compute_degree
    have hlead : f₁.coeff 2 = 1 := by
      simp only [f₁, coeff_add, coeff_X_pow_self, coeff_C_mul_X, coeff_one]
      norm_num
    rw [hdiff, resultant_add_mul_right _ _ _ _ _ (by simp) hd, resultant_C_mul_right,
      resultant_add_right_deg f₁ X 2 1 1 (by simp), hlead, unitRes]
    ring

/-- Additivity determines the polynomial on natural scalars, an infinite set in characteristic zero. -/
theorem char_zero_additive_polynomial_linear {K : Type*} [Field K] [CharZero K] (F : K[X])
    (hadd : ∀ x y : K, F.eval (x + y) = F.eval x + F.eval y) :
    F = C (F.coeff 1) * X := by
  have hnat (n : ℕ) : F.eval (n : K) = F.eval 1 * n := by
    induction n with
    | zero => simpa using (hadd 0 0).symm
    | succ n ih => rw [Nat.cast_succ, hadd, ih, mul_add, mul_one]
  have hpoly : F = C (F.eval 1) * X := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
    rintro _ ⟨n, rfl⟩
    simpa using hnat n
  have hcoeff := congrArg (fun p : K[X] => p.coeff 1) hpoly
  simpa [hcoeff] using hpoly

end Sieve

end

end ShorResearch
