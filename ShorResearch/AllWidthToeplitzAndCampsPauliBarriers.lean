import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# All-width Toeplitz residues and CAMPS Pauli barriers

Walsh orthogonality on a virtual qubit register gives Pauli Parseval on each XOR
diagonal of a Hermitian matrix. Summing the diagonals relates cut purity to the
total Pauli energy. The resulting bond bound includes the sharp dyadic rounding
constant. A separate moment inequality gives the limitation of the global
fourth-moment bound for pure states.

For the Toeplitz reduction, translated three-term polynomials pair to a scalar
matrix in characteristic two. Reduction to the identity certifies nonvanishing
of the lifted determinant. The final identity evaluates the block-projection
factor at the exponential cutoff used for Clifford-augmented MPS (CAMPS).
-/

namespace ShorResearch

open Finset

/-- A computational basis word on a virtual subsystem of `k` qubits. -/
abbrev VirtualWord (k : ℕ) := Fin k → Bool

/-- The Walsh character indexed by `v`, evaluated at the basis word `x`. -/
def virtualWalshChar {k : ℕ} (v x : VirtualWord k) : ℂ :=
  ∏ i, if v i && x i then -1 else 1

/-- Translate a basis word by the bitwise XOR mask `a`. -/
def virtualXorShift {k : ℕ} (a x : VirtualWord k) : VirtualWord k :=
  fun i => xor (a i) (x i)

/-- The Walsh coefficient of the XOR diagonal indexed by `a`, with the unit
phase of the Hermitian Pauli omitted. -/
def pauliCoord {k : ℕ} (R : Matrix (VirtualWord k) (VirtualWord k) ℂ)
    (a b : VirtualWord k) : ℂ :=
  ∑ x, virtualWalshChar b x * R x (virtualXorShift a x)

/-- The Walsh characters distinguish basis words by orthogonality. -/
theorem virtual_walsh_orthogonality {k : ℕ} (x y : VirtualWord k) :
    ∑ v : VirtualWord k, virtualWalshChar v x * virtualWalshChar v y =
      if x = y then (2 : ℂ) ^ k else 0 := by
  let digit (v x : Bool) : ℂ := if v && x then -1 else 1
  have orth (a b : Bool) :
      ∑ v : Bool, digit v a * digit v b = if a = b then 2 else 0 := by
    cases a <;> cases b <;> norm_num [digit, Fintype.sum_bool]
  change (∑ v : VirtualWord k, (∏ i, digit (v i) (x i)) * ∏ i, digit (v i) (y i)) = _
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i v => digit v (x i) * digit v (y i))]
  simp_rw [orth]
  split_ifs with h
  · subst y
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- The unnormalized Walsh transform scales the bilinear pairing by `2 ^ k`. -/
theorem virtual_walsh_parseval {k : ℕ} (f g : VirtualWord k → ℂ) :
    (∑ b, (∑ x, virtualWalshChar b x * f x) * ∑ y, virtualWalshChar b y * g y) =
      (2 : ℂ) ^ k * ∑ x, f x * g x := by
  simp only [sum_mul, mul_sum]
  calc
    _ = ∑ y, ∑ x, (∑ b, virtualWalshChar b y * virtualWalshChar b x) * (f x * g y) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_mul]
      exact sum_congr rfl fun b _ => by ring
    _ = _ := by simp [virtual_walsh_orthogonality, ite_mul]

/-- For a Hermitian matrix the squared Pauli norms sum to the dimension times
the trace of its square. -/
theorem pauli_coord_purity_identity {k : ℕ} (R : Matrix (VirtualWord k) (VirtualWord k) ℂ)
    (hR : R.IsHermitian) :
    (∑ a, ∑ b, ‖pauliCoord R a b‖ ^ 2) = (2 : ℝ) ^ k * (R * R).trace.re := by
  have hsign (b x : VirtualWord k) :
      (starRingEnd ℂ) (virtualWalshChar b x) = virtualWalshChar b x := by
    simp [virtualWalshChar, apply_ite]
  have hentry (x y : VirtualWord k) : (starRingEnd ℂ) (R x y) = R y x := hR.apply y x
  have hrow (a : VirtualWord k) :
      ∑ b, pauliCoord R a b * (starRingEnd ℂ) (pauliCoord R a b) =
        (2 : ℂ) ^ k * ∑ x, R x (virtualXorShift a x) * R (virtualXorShift a x) x := by
    simpa only [pauliCoord, map_sum, map_mul, hsign, hentry] using
      virtual_walsh_parseval (fun x => R x (virtualXorShift a x))
        (fun x => R (virtualXorShift a x) x)
  have htranslate (x : VirtualWord k) :
      ∑ a, R x (virtualXorShift a x) * R (virtualXorShift a x) x = ∑ y, R x y * R y x := by
    let shift (a : VirtualWord k) := virtualXorShift a x
    have hinv : Function.Involutive shift := by
      intro a
      funext i
      dsimp [shift, virtualXorShift]
      cases x i <;> cases a i <;> rfl
    exact Equiv.sum_comp (hinv.toPerm shift) (fun y => R x y * R y x)
  have htrace : (↑(∑ a, ∑ b, ‖pauliCoord R a b‖ ^ 2 : ℝ) : ℂ) =
      (2 : ℂ) ^ k * (R * R).trace := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', hrow, ← mul_sum]
    congr 1
    rw [sum_comm]
    simp only [htranslate, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hdim : (2 : ℂ) ^ k = ((2 : ℝ) ^ k : ℝ) := by norm_cast
  rw [hdim] at htrace
  simpa only [Complex.ofReal_re, Complex.re_ofReal_mul] using congrArg Complex.re htrace

/-- Bounding each squared nonidentity coefficient bounds the normalized cut purity. -/
theorem pauli_cut_purity_upper_bound {ι : Type*} [DecidableEq ι] (W : Finset ι) (o : ι)
    (k : ℕ) (v : ι → ℝ) {ε p : ℝ} (hc : W.card = 4 ^ k) (ho : o ∈ W)
    (hi : v o = 1) (he : 0 ≤ ε) (hb : ∀ i ∈ W.erase o, |v i| ≤ ε)
    (hp : p = (∑ i ∈ W, (v i) ^ 2) / (2 : ℝ) ^ k) :
    p ≤ 1 / (2 : ℝ) ^ k + (2 : ℝ) ^ k * ε ^ 2 := by
  have hs := sum_le_sum (s := W.erase o) (g := fun _ => ε ^ 2)
    (fun i h => (sq_le_sq).2 (by simpa [abs_of_nonneg he] using hb i h))
  have hn : ((W.erase o).card : ℝ) ≤ (4 : ℝ) ^ k := by
    exact_mod_cast (card_le_card (erase_subset o W)).trans_eq hc
  rw [sum_const, nsmul_eq_mul] at hs
  have h := hs.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg ε))
  rw [hp, ← add_sum_erase W _ ho, hi]
  apply (div_le_iff₀ (by positivity)).2
  have hfour : (4 : ℝ) ^ k = (2 : ℝ) ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [hfour] at h
  field_simp
  nlinarith

/-- The nonidentity Pauli norm bound controls purity for every trace-one Hermitian matrix. -/
theorem physical_pauli_cut_purity_bound {k : ℕ} (R : Matrix (VirtualWord k) (VirtualWord k) ℂ)
    (hR : R.IsHermitian) (ht : R.trace = 1) {ε : ℝ} (he : 0 ≤ ε)
    (hb : ∀ a b : VirtualWord k, (a, b) ≠ ((fun _ => false), (fun _ => false)) →
      ‖pauliCoord R a b‖ ≤ ε) :
    (R * R).trace.re ≤ 1 / (2 : ℝ) ^ k + (2 : ℝ) ^ k * ε ^ 2 := by
  let o : VirtualWord k := fun _ => false
  have hc : (univ : Finset (VirtualWord k × VirtualWord k)).card = 4 ^ k := by
    simp [VirtualWord, ← mul_pow]
  have hi : ‖pauliCoord R o o‖ = 1 := by
    have hshift (x : VirtualWord k) : virtualXorShift o x = x := by
      funext i
      exact Bool.false_xor _
    have hid : pauliCoord R o o = R.trace := by
      simp [pauliCoord, hshift, virtualWalshChar, o, Matrix.trace, Matrix.diag_apply]
    simp [hid, ht]
  apply pauli_cut_purity_upper_bound univ (o, o) k (fun p => ‖pauliCoord R p.1 p.2‖)
    hc (mem_univ _) hi he
  · intro p h
    simpa only [abs_norm] using hb p.1 p.2 (mem_erase.mp h).1
  · rw [Fintype.sum_prod_type, pauli_coord_purity_identity R hR,
      mul_div_cancel_left₀ _ (by positivity)]

/-- Dyadic rounding of the cut dimension gives the sharp purity factor `5 / 2`
and hence the corresponding fidelity-dependent bond lower bound. -/
theorem camps_pauli_max_bond_lower_sharp {x ε p η D : ℝ} (hx : 0 < x) (he : 0 < ε)
    (hd : 0 < D) (lo : 1 / (2 * ε) ≤ x) (hi : x ≤ 1 / ε)
    (hp : p ≤ 1 / x + x * ε ^ 2) (hf : η ^ 2 / D ≤ p) :
    1 / x + x * ε ^ 2 ≤ (5 / 2) * ε ∧ 2 * η ^ 2 / (5 * ε) ≤ D := by
  have hlo := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp lo
  have hhi := (le_div_iff₀ he).mp hi
  have hquad := mul_nonneg (show 0 ≤ 2 * (x * ε) - 1 by linarith)
    (show 0 ≤ 2 - x * ε by linarith)
  have hcut : 1 / x + x * ε ^ 2 ≤ (5 / 2) * ε := by
    apply (le_sub_iff_add_le).mp
    apply (div_le_iff₀ hx).2
    nlinarith [hquad]
  refine ⟨hcut, (div_le_iff₀ (by positivity)).2 ?_⟩
  have h := (div_le_iff₀ hd).mp (hf.trans (hp.trans hcut))
  linarith

/-- The dyadic purity bound also implies the bond lower bound with denominator `3 * ε`. -/
theorem camps_pauli_max_bond_lower_third {x ε p η D : ℝ} (hx : 0 < x) (he : 0 < ε)
    (hd : 0 < D) (lo : 1 / (2 * ε) ≤ x) (hi : x ≤ 1 / ε)
    (hp : p ≤ 1 / x + x * ε ^ 2) (hf : η ^ 2 / D ≤ p) :
    η ^ 2 / (3 * ε) ≤ D := by
  have h := (camps_pauli_max_bond_lower_sharp hx he hd lo hi hp hf).2
  apply (div_le_iff₀ (by positivity)).2
  have hbond := (div_le_iff₀ (by positivity : 0 < 5 * ε)).mp h
  nlinarith [mul_pos he hd]

/-- Signed Clifford relabeling preserves the squared energy on any finite set of labels. -/
theorem clifford_signed_relabeling_energy_invariant {ι κ : Type*} (e : ι ≃ κ)
    (W : Finset ι) (v : ι → ℝ) (w : κ → ℝ) (h : ∀ i, |w (e i)| = |v i|) :
    (∑ j ∈ W.map e.toEmbedding, (w j) ^ 2) = ∑ i ∈ W, (v i) ^ 2 := by
  rw [sum_map]
  apply sum_congr rfl
  intro i _
  change w (e i) ^ 2 = v i ^ 2
  rw [← sq_abs (w (e i)), h i, sq_abs]

/-- The pure-state lower bound on the global fourth moment makes the Hölder
estimate at least as large as the bond-one threshold on every cut. -/
theorem pure_state_t2_holder_trivial_barrier (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (S₂ : ℝ) (hS : ((2 : ℝ) ^ m - 1) / (2 ^ m + 1) ≤ S₂) :
    ((2 : ℝ) ^ k - 1) ^ 2 ≤ ((4 : ℝ) ^ k - 1) * S₂ := by
  have hcut := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkm
  have hdim := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  rw [pow_one] at hdim
  have hratio : ((2 : ℝ) ^ k - 1) / (2 ^ k + 1) ≤ (2 ^ m - 1) / (2 ^ m + 1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have hbound := (div_le_iff₀ (by positivity)).mp (hratio.trans hS)
  have hfour : (4 : ℝ) ^ k = (2 : ℝ) ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [hfour]
  nlinarith [mul_le_mul_of_nonneg_left hbound (show 0 ≤ (2 : ℝ) ^ k - 1 by linarith)]

/-- Coefficient at degree `t` after translating the terms in degrees `0, s, 2s` by `j`. -/
def threeTermCoeff {R : Type*} [AddMonoid R] (a b c : R) (s j t : ℕ) : R :=
  (if t = j then a else 0) + (if t = j + s then b else 0) +
    (if t = j + 2 * s then c else 0)

/-- At every width `d ≤ s`, the characteristic-two Toeplitz residue is scalar diagonal. -/
theorem toeplitz_char_two_residue_diagonal {R : Type*} [CommRing R] [CharP R 2]
    (u : R) (s d i j : ℕ) (hi : i < d) (hj : j < d) (hd : d ≤ s) :
    (∑ t ∈ range (2 * s + d),
      threeTermCoeff (1 : R) 0 1 s i t * threeTermCoeff (1 + u) u 1 s j t) =
      if i = j then u else 0 := by
  have hfirst : i ∈ range (2 * s + d) := mem_range.mpr (by omega)
  have hlast : i + 2 * s ∈ range (2 * s + d) := mem_range.mpr (by omega)
  have endpoints (t : ℕ) : threeTermCoeff (1 : R) 0 1 s i t =
      (if t = i then 1 else 0) + (if t = i + 2 * s then 1 else 0) := by
    simp [threeTermCoeff]
  simp_rw [endpoints, add_mul, ite_mul, one_mul, zero_mul]
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left hfirst, ite_eq_left hlast]
  by_cases hij : i = j
  · subst j
    simp [threeTermCoeff, show s ≠ 0 by omega, show 2 * s ≠ s by omega]
    linear_combination CharP.cast_eq_zero R 2
  · simp [threeTermCoeff, hij, show i ≠ j + s by omega, show i ≠ j + 2 * s by omega,
      show i + 2 * s ≠ j by omega, show i + 2 * s ≠ j + s by omega]

/-- A matrix reducing to the identity lifts to a nonzero determinant under an
injective field embedding, even after scaling by a nonzero scalar. -/
theorem toeplitz_residue_det_nonzero_lift {K F : Type*} [Field K] [Field F] (n : ℕ)
    (R : Type*) [CommRing R] (inc : R →+* K) (red : R →+* F)
    (hinj : Function.Injective inc) (u : K) (hu : u ≠ 0) (L : Matrix (Fin n) (Fin n) R)
    (h : red.mapMatrix L = 1) : (u • inc.mapMatrix L).det ≠ 0 := by
  have hred : red L.det = 1 := by rw [RingHom.map_det, h, Matrix.det_one]
  have hdet : L.det ≠ 0 := by
    intro hz
    simp [hz] at hred
  rw [Matrix.det_smul, ← RingHom.map_det]
  exact mul_ne_zero (pow_ne_zero _ hu) (fun hz => hdet (hinj (hz.trans inc.map_zero.symm)))

/-- For a positive block count, the inverse cutoff factors cancel one quarter
of the register exponent in the block-projection estimate. -/
theorem camps_block_projection_exponent_cancel (L : ℕ) (hL : 0 < L) (m : ℝ) :
    let cutoff := (2 : ℝ) ^ (-m / (4 * L))
    cutoff⁻¹ ^ L * (2 : ℝ) ^ (-m / 2) = (2 : ℝ) ^ (-m / 4) := by
  dsimp only
  rw [← Real.rpow_neg (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp
  ring

end ShorResearch
