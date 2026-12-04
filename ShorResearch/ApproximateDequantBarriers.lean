import ShorResearch.WhiteBoxCircuitBarriers
import ShorResearch.ScatteredReadout

/-!
# Approximate dequantization barriers

Natural numbers label binary strings by their digits, with implicit leading zeros.
The affine-flat criterion uses closure under the ternary XOR operation. The
stabilizer fidelity and Pauli moment use the occupied orbit prefix. The
sign-quenched TV bound uses a squared geometric sum as a bounded Fourier test.
The binary-clock splice uses high-bit Hamming separation at each reached string.
For QFT₄, realignment pairs the wires after output reversal.
-/

namespace ShorResearch.ApproximateDequantBarriers

open Finset
open scoped BigOperators Matrix

open ShorResearch.WhiteBoxCircuitBarriers

/-! ## Binary Sidon incidence and stabilizer fidelity -/

/-- Distinct unordered pairs of occupied labels have distinct XOR differences. -/
def IsBinarySidon (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x ≠ y → x ^^^ y = u ^^^ v →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- A binary affine flat of dimension `d`, in ternary-operation coordinates. -/
def IsF2AffineFlat (K : Finset ℕ) (d : ℕ) : Prop :=
  K.card = 2 ^ d ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, x ^^^ y ^^^ z ∈ K

private theorem sidon_pairs {S K : Finset ℕ} {d : ℕ} (hs : IsBinarySidon S)
    (hk : IsF2AffineFlat K d) : (S ∩ K).card.choose 2 < 2 ^ d := by
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < K.card by rw [hk.1]; positivity)
  let A := S ∩ K
  let P := (A ×ˢ A).filter fun p => p.1 < p.2
  have h := card_le_card_of_injOn (s := P) (t := K.erase z)
    (fun p => p.1 ^^^ p.2 ^^^ z) (by
      rintro ⟨x,y⟩ hp
      obtain ⟨⟨hx, hy⟩, hxy⟩ : (x ∈ A ∧ y ∈ A) ∧ x < y := by simpa [P] using hp
      apply mem_erase.mpr
      refine ⟨?_, hk.2 x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 z hz⟩
      intro he
      have he' : x ^^^ y ^^^ z = 0 ^^^ z := by simpa using he
      exact hxy.ne (Nat.xor_eq_zero_iff.mp (Nat.xor_left_inj.mp he'))) (by
      rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
      simp only [P, A, coe_filter, Set.mem_ofPred_eq, mem_product, mem_inter] at hxy huv
      rcases hs x hxy.1.1.1 y hxy.1.2.1 u huv.1.1.1 v huv.1.2.1 hxy.2.ne
          (Nat.xor_left_inj.mp he) with h | h
      · exact Prod.ext h.1 h.2
      · omega)
  rw [card_erase_of_mem hz, hk.1] at h
  change ((A ×ˢ A).filter _).card ≤ _ at h
  rw [card_product_filter_lt] at h
  have : 0 < 2 ^ d := by positivity
  change A.card.choose 2 < _
  omega

/-- The sharp affine incidence bound for a binary Sidon set. -/
theorem binarySidon_flat_card_sq_le {S K : Finset ℕ} {d : ℕ} (hs : IsBinarySidon S)
    (hk : IsF2AffineFlat K d) : ((S ∩ K).card : ℝ) ^ 2 ≤ 9 / 4 * (2 : ℝ) ^ d := by
  have h := sidon_pairs hs hk
  generalize (S ∩ K).card = t at h ⊢
  suffices hn : 4 * t ^ 2 ≤ 9 * 2 ^ d by
    have hr : (4 : ℝ) * (t : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ d := by exact_mod_cast hn
    linarith
  by_cases ht : t ≤ 5
  · by_cases hd : d ≤ 3
    · interval_cases d <;> interval_cases t <;> revert h <;> decide
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ d by omega)
      interval_cases t <;> omega
  · rw [Nat.choose_two_right] at h
    have hh : t * (t - 1) ≤ 2 * 2 ^ d - 1 := by omega
    have he : t * (t - 1) + t = t * t := by
      rw [← Nat.mul_succ, show (t - 1).succ = t by omega]
    have hp := Nat.zero_le ((t - 3) * (t - 6))
    zify [show 3 ≤ t by omega, show 6 ≤ t by omega] at hp
    have hpos : 0 < 2 * 2 ^ d := by positivity
    have evenprod : 2 ∣ t * (t - 1) := by
      rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
    obtain ⟨m, hm⟩ := evenprod
    have hm' : m + 1 ≤ 2 ^ d := by omega
    zify at he hm hm' ⊢
    nlinarith

/-- Arbitrary unit phases on a uniform Sidon support obey the same fidelity bound. -/
theorem binarySidon_stabilizer_overlap_le {S K : Finset ℕ} {d : ℕ}
    (hs : IsBinarySidon S) (hk : IsF2AffineFlat K d) (hL : 0 < S.card)
    (θ φ : ℕ → ℂ) (hθ : ∀ x ∈ S, ‖θ x‖ = 1)
    (hon : ∀ x ∈ K, ‖φ x‖ = (Real.sqrt (2 ^ d))⁻¹) (hoff : ∀ x ∉ K, φ x = 0) :
    ‖∑ x ∈ S, star (φ x) * (((Real.sqrt S.card)⁻¹ : ℝ) * θ x)‖ ^ 2 ≤
      9 / (4 * (S.card : ℝ)) := by
  let f (x : ℕ) := star (φ x) * (((Real.sqrt S.card)⁻¹ : ℝ) * θ x)
  change ‖∑ x ∈ S, f x‖ ^ 2 ≤ _
  rw [← sum_subset (inter_subset_left (s₂ := K)) (f := f) (by
    intro x hx hn
    simp [f, hoff x (fun h => hn (mem_inter.mpr ⟨hx, h⟩))])]
  have H := norm_sum_le (S ∩ K) f
  have term (x : ℕ) (hx : x ∈ S ∩ K) :
      ‖f x‖ = (Real.sqrt (2 ^ d))⁻¹ * (Real.sqrt S.card)⁻¹ := by
    simp [f, hon x (mem_inter.mp hx).2, hθ x (mem_inter.mp hx).1,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [sum_congr rfl term] at H
  simp only [sum_const, nsmul_eq_mul] at H
  have h := pow_le_pow_left₀ (norm_nonneg _) H 2
  have hD : 0 < (2 : ℝ) ^ d := by positivity
  have hN : 0 < (S.card : ℝ) := by exact_mod_cast hL
  simp only [mul_pow, inv_pow, Real.sq_sqrt hD.le, Real.sq_sqrt hN.le] at h
  apply h.trans
  have hi := binarySidon_flat_card_sq_le hs hk
  field_simp
  nlinarith

/-- A unit vector's overlap witness bounds the coefficient cost of every decomposition. -/
theorem extent_lower_bound_of_fidelity {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ψ : E) (I : Finset ι) (c : ι → ℂ) (φ : ι → E)
    (hψ : ‖ψ‖ = 1) (hd : ψ = ∑ i ∈ I, c i • φ i) {F : ℝ} (hF : 0 < F)
    (hw : ∀ i ∈ I, ‖inner ℂ (φ i) ψ‖ ^ 2 ≤ F) : F⁻¹ ≤ (∑ i ∈ I, ‖c i‖) ^ 2 := by
  have he : inner ℂ ψ ψ = ∑ i ∈ I, star (c i) * inner ℂ (φ i) ψ := by
    conv_lhs => lhs; rw [hd]
    simp [sum_inner, inner_smul_left]
  have h := norm_sum_le I (fun i => star (c i) * inner ℂ (φ i) ψ)
  rw [← he, inner_self_eq_norm_sq_to_K, hψ] at h
  norm_num at h
  have h1 : 1 ≤ (∑ i ∈ I, ‖c i‖) * Real.sqrt F := by
    rw [sum_mul]
    apply h.trans (sum_le_sum ?_)
    intro i hi
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hw i hi)) (norm_nonneg _)
  have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 2
  rw [mul_pow, Real.sq_sqrt hF.le, one_pow] at h2
  rwa [inv_eq_one_div, div_le_iff₀ hF]

/-! ## Explicit affine stabilizers for orbit prefixes -/

/-- The four labels in the affine plane generated by three occupied points. -/
def xorPlane (a b c : ℕ) : Finset ℕ := {a, b, c, a ^^^ b ^^^ c}

private theorem plane_geometry {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsF2AffineFlat (xorPlane a b c) 2 := by
  have h1 : a ^^^ b ^^^ c ≠ a := by
    intro h
    have := congrArg (fun z => a ^^^ z) h
    simp [Nat.xor_assoc, Nat.xor_eq_zero_iff, hbc] at this
  have h2 : a ^^^ b ^^^ c ≠ b := by
    intro h
    rw [Nat.xor_comm a b, Nat.xor_assoc] at h
    have := congrArg (fun z => b ^^^ z) h
    simp [Nat.xor_eq_zero_iff, hac] at this
  have h3 : a ^^^ b ^^^ c ≠ c := by
    intro h
    have he : a ^^^ b ^^^ c = 0 ^^^ c := by simpa using h
    exact hab (Nat.xor_eq_zero_iff.mp (Nat.xor_left_inj.mp he))
  constructor
  · simp [xorPlane, hab, hac, hbc, h1.symm, h2.symm, h3.symm]
  · intro x hx y hy z hz
    simp only [xorPlane, mem_insert, mem_singleton] at hx hy hz ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl <;>
      simp [Nat.xor_left_comm, Nat.xor_comm]

/-- Linear fourth-root phase in the two affine coordinates. The fourth corner
carries the product of the phases on the two basis directions. -/
noncomputable def planeState (a b c : ℕ) (s t : ℂ) (x : ℕ) : ℂ :=
  (if x = a then 1 else if x = b then s else if x = c then t
    else if x = a ^^^ b ^^^ c then s*t else 0) / 2

/-- The quarter- and half-period orbit points determine a plane attaining the
Sidon bound. The two phases specifying its stabilizer both have fourth power one. -/
theorem gn_binarySidon_fidelity_exact_attained {G : Type*} [Group G] (b : G) (enc : G → ℕ)
    {j L : ℕ} (hj : 2 ≤ j) (hL : L = 2^j) (hb : L ≤ orderOf b)
    (hi : Set.InjOn enc ((fun e : ℕ => b^e) '' Set.Iio L))
    (hs : IsBinarySidon ((range L).image fun e => enc (b^e))) (h : ℕ)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ L) :
    let x := fun e : ℕ => enc (b^e)
    let s := ζ^(h*(L/4))
    let t := ζ^(h*(L/2))
    IsF2AffineFlat (xorPlane (x 0) (x (L/4)) (x (L/2))) 2 ∧ s^4 = 1 ∧ t^4 = 1 ∧
    ‖∑ e ∈ range L, star (planeState (x 0) (x (L/4)) (x (L/2)) s t (x e)) *
      (((Real.sqrt L)⁻¹ : ℝ) * ζ^(h*e))‖ ^ 2 = 9 / (4 * (L : ℝ)) := by
  let x (e : ℕ) := enc (b^e)
  let q := L/4
  let m := L/2
  have hlen : L = 2^(j-2)*4 := by rw [hL, ← show (2:ℕ)^2 = 4 by decide, ← pow_add]; congr 1; omega
  have hq : L = q*4 := by simp [q, hlen]
  have hm : L = m*2 := by omega
  have hpos : 0 < L := by rw [hL]; positivity
  have ltq : 0 < q := by omega
  have ltm : q < m := by dsimp [m]; omega
  have ltL : m < L := by omega
  have inj {i e : ℕ} (h₁ : i < L) (h₂ : e < L) : x i = x e ↔ i = e := by
    refine ⟨fun he => pow_injOn_Iio_orderOf (h₁.trans_le hb) (h₂.trans_le hb) ?_, congrArg x⟩
    exact hi ⟨i,h₁,rfl⟩ ⟨e,h₂,rfl⟩ he
  have ha := (inj hpos (ltm.trans ltL)).not.mpr ltq.ne
  have hc := (inj hpos ltL).not.mpr (ltq.trans ltm).ne
  have hd := (inj (ltm.trans ltL) ltL).not.mpr ltm.ne
  have mem (e : ℕ) (he : e < L) : x e ∈ (range L).image x := mem_image_of_mem _ (mem_range.mpr he)
  have fourth (e : ℕ) (he : e < L) : x e ≠ x 0 ^^^ x q ^^^ x m := by
    intro eq
    have heq : x 0 ^^^ x q = x e ^^^ x m := by
      rw [eq, Nat.xor_assoc (x 0 ^^^ x q), Nat.xor_self, Nat.xor_zero]
    rcases hs _ (mem 0 hpos) _ (mem q (ltm.trans ltL)) _ (mem e he) _ (mem m ltL) ha heq with h' | h'
    · exact hd h'.2
    · exact hc h'.1
  let s := ζ^(h*q)
  let t := ζ^(h*m)
  change IsF2AffineFlat _ _ ∧ s^4 = 1 ∧ t^4 = 1 ∧ _
  refine ⟨plane_geometry ha hc hd, ?_, ?_, ?_⟩
  · apply (show s^4 = ζ^(h*L) by simp only [s, ← pow_mul]; congr 1; rw [hq]; ring).trans
    rw [mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · dsimp [t]
    rw [← pow_mul, hζ.pow_eq_one_iff_dvd]
    exact ⟨h*2, by rw [hm]; ring⟩
  · let f (e : ℕ) := star (planeState (x 0) (x q) (x m) s t (x e)) *
        (((Real.sqrt L)⁻¹ : ℝ) * ζ^(h*e))
    change ‖∑ e ∈ range L, f e‖ ^ 2 = _
    have sub : ({0,q,m} : Finset ℕ) ⊆ range L := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact mem_range.mpr hpos
      · exact mem_range.mpr (ltm.trans ltL)
      · exact mem_range.mpr ltL
    rw [← sum_subset sub (by
      intro e he hn
      have H := mem_range.mp he
      simp only [mem_insert, mem_singleton, not_or] at hn
      simp [f, planeState, (inj H hpos).not.mpr hn.1, (inj H (ltm.trans ltL)).not.mpr hn.2.1,
        (inj H ltL).not.mpr hn.2.2, fourth e H])]
    have unit (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    have us : star s * s = 1 := unit _ (by simp [s, hζ.norm'_eq_one hpos.ne'])
    have ut : star t * t = 1 := unit _ (by simp [t, hζ.norm'_eq_one hpos.ne'])
    have eq : ∑ e ∈ ({0,q,m} : Finset ℕ), f e = 3 * (((Real.sqrt L)⁻¹ : ℝ) : ℂ) / 2 := by
      simp [f, planeState, ltq.ne, (ltq.trans ltm).ne, ltm.ne, Ne.symm ha, Ne.symm hc, Ne.symm hd, s, t]
      simp only [s, t, Complex.star_def, map_pow] at us ut
      linear_combination ((Real.sqrt L : ℂ)⁻¹/2) * us + ((Real.sqrt L : ℂ)⁻¹/2) * ut
    rw [eq, norm_div, norm_mul]
    simp [Real.norm_eq_abs, div_pow, mul_pow, Real.sq_sqrt, abs_of_nonneg (Real.sqrt_nonneg _)]
    ring

/-- A fourth-root affine-plane phase has constant modulus one half on its support. -/
theorem planeState_modulus (a b c x : ℕ) {s t : ℂ} (hs : s^4 = 1) (ht : t^4 = 1) :
    ‖planeState a b c s t x‖ = if x ∈ xorPlane a b c then 1/2 else 0 := by
  have unit (w : ℂ) (hw : w^4 = 1) : ‖w‖ = 1 := by
    have H := congrArg norm hw
    simp only [norm_pow, norm_one] at H
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 4 ≠ 0)).mp (H.trans (one_pow 4).symm)
  simp only [planeState, xorPlane, mem_insert, mem_singleton, norm_div]
  split_ifs <;> simp_all [unit s hs, unit t ht]

/-- The sharp Sidon fidelity bound gives the explicit lower endpoint for extent.
Only the coordinates on the occupied support are needed from the decomposition. -/
theorem binarySidon_extent_lower {ι : Type*} (I : Finset ι) (c : ι → ℂ)
    {S : Finset ℕ} (hs : IsBinarySidon S) (hL : 0 < S.card) (θ : ℕ → ℂ)
    (hθ : ∀ x ∈ S, ‖θ x‖ = 1) (φ : ι → ℕ → ℂ) (K : ι → Finset ℕ) (d : ι → ℕ)
    (flat : ∀ i ∈ I, IsF2AffineFlat (K i) (d i))
    (onK : ∀ i ∈ I, ∀ x ∈ K i, ‖φ i x‖ = (Real.sqrt (2^(d i)))⁻¹)
    (offK : ∀ i ∈ I, ∀ x ∉ K i, φ i x = 0)
    (dec : ∀ x ∈ S, (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ)*θ x = ∑ i ∈ I, c i * φ i x) :
    4*(S.card : ℝ)/9 ≤ (∑ i ∈ I, ‖c i‖)^2 := by
  let ψ : EuclideanSpace ℂ S := WithLp.toLp 2 fun x => (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ)*θ x
  let v (i : ι) : EuclideanSpace ℂ S := WithLp.toLp 2 fun x => φ i x
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast hL
  have norm1 : ‖ψ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ x : S, ‖(((Real.sqrt S.card)⁻¹ : ℝ) : ℂ)*θ x‖^2) = 1
    simp [hθ, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt, hpos.ne']
  have decomp : ψ = ∑ i ∈ I, c i • v i := by
    apply PiLp.ext
    intro x
    simpa [ψ, v] using dec x x.property
  have fidelity (i : ι) (hi : i ∈ I) : ‖inner ℂ (v i) ψ‖^2 ≤ 9/(4*(S.card : ℝ)) := by
    rw [PiLp.inner_apply]
    simp only [ψ, v, RCLike.inner_apply]
    rw [sum_coe_sort S (fun x => (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ)*θ x * (starRingEnd ℂ) (φ i x))]
    simpa only [Complex.star_def, mul_comm ((starRingEnd ℂ) (φ i _))] using
      binarySidon_stabilizer_overlap_le hs (flat i hi) hL θ (φ i) hθ (onK i hi) (offK i hi)
  have H := extent_lower_bound_of_fidelity ψ I c v norm1 decomp (by positivity) fidelity
  simpa [inv_div] using H

/-- The computational basis vector at label `z`. -/
def basisState (z x : ℕ) : ℂ := if z = x then 1 else 0

/-- The normalized stabilizer on an affine line with relative phase `(-1)^h`. -/
noncomputable def lineState (z w h : ℕ) (x : ℕ) : ℂ :=
  (basisState z x + (-1 : ℂ)^h * basisState w x) / (Real.sqrt 2 : ℂ)

/-- A prefix of length `2m` is the sum of the `m` indicated affine-line stabilizers.
Taking `label e = enc (b^e)` gives the GN decomposition. -/
theorem gn_binarySidon_extent_upper (label : ℕ → ℕ) {m : ℕ} (hm : 0 < m)
    (hi : Set.InjOn label (Set.Iio (2*m))) (h : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2*m)) :
    let c (e : ℕ) := ζ^(h*e) / (Real.sqrt m : ℂ)
    (∀ e ∈ range m, label e ≠ label (m+e) ∧ ‖c e‖ = (Real.sqrt m)⁻¹) ∧
    (∀ x, (∑ e ∈ range (2*m), ζ^(h*e) * basisState (label e) x) / (Real.sqrt (2*m) : ℂ) =
      ∑ e ∈ range m, c e * lineState (label e) (label (m+e)) h x) ∧
    (∑ e ∈ range m, ‖c e‖)^2 = (m : ℝ) := by
  let c (e : ℕ) := ζ^(h*e) / (Real.sqrt m : ℂ)
  have hp : 0 < 2*m := by omega
  have norm_c (e : ℕ) : ‖c e‖ = (Real.sqrt m)⁻¹ := by
    simp [c, hζ.norm'_eq_one hp.ne', Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have half := (hζ.pow hp (mul_comm 2 m)).eq_neg_one_of_two_right
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have he' := mem_range.mp he
    exact ⟨fun hh => (show e ≠ m+e by omega) (hi (by change e < 2*m; omega)
      (by change m+e < 2*m; omega) hh), norm_c e⟩
  · intro x
    rw [two_mul m, sum_range_add, ← sum_add_distrib, sum_div]
    apply sum_congr rfl
    intro e _
    have phase : ζ^(h*(m+e)) = (-1)^h * ζ^(h*e) := by
      rw [Nat.mul_add, pow_add, mul_comm h m, pow_mul, half]
    rw [phase, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_mul]
    dsimp only [lineState]
    ring
  · change (∑ e ∈ range m, ‖c e‖)^2 = _
    simp_rw [norm_c]
    simp [mul_pow, Real.sq_sqrt]
    field_simp

/-- Each parity-phase line in the extent decomposition is a normalized state
on a one-dimensional binary affine flat. -/
theorem lineState_normalized {z w : ℕ} (hne : z ≠ w) (h : ℕ) :
    IsF2AffineFlat {z,w} 1 ∧
    (∀ x, ‖lineState z w h x‖ = if x ∈ ({z,w} : Finset ℕ) then (Real.sqrt 2)⁻¹ else 0) ∧
    ∑ x ∈ ({z,w} : Finset ℕ), ‖lineState z w h x‖^2 = 1 := by
  have amp (x) : ‖lineState z w h x‖ = if x ∈ ({z,w} : Finset ℕ) then (Real.sqrt 2)⁻¹ else 0 := by
    by_cases hz : z=x
    · subst x
      simp [lineState, basisState, hne.symm, Real.norm_eq_abs]
    · by_cases hw : w=x
      · subst x
        simp [lineState, basisState, hne, Real.norm_eq_abs]
      · simp [lineState, basisState, hz, hw, Ne.symm hz, Ne.symm hw]
  refine ⟨⟨by simp [hne], ?_⟩, amp, ?_⟩
  · intro a ha b hb c hc
    simp only [mem_insert, mem_singleton] at ha hb hc ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp [Nat.xor_left_comm, Nat.xor_comm]
  · norm_num [amp, hne, inv_pow, Real.sq_sqrt]

/-! ## The fourth Pauli moment -/

/-- Binary digits as a bijection, including leading zero bits. -/
private noncomputable def maskBits (n : ℕ) : Fin (2^n) ≃ (Fin n → Bool) :=
  Equiv.ofBijective (fun x i => x.val.testBit i.val) <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨by
      intro x y h
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · exact congrFun h ⟨i,hi⟩
      · have H := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
        rw [Nat.testBit_lt_two_pow (x.isLt.trans_le H), Nat.testBit_lt_two_pow (y.isLt.trans_le H)],
      by simp⟩

/-- Real Walsh character determined by the phase mask `v`. -/
private noncomputable def signMask {n : ℕ} (v : Fin (2^n)) (x : ℕ) : ℝ :=
  ∏ i : Fin n, if maskBits n v i && x.testBit i then -1 else 1

private theorem sign_zero {n : ℕ} (v : Fin (2^n)) : signMask v 0 = 1 := by simp [signMask]

private theorem sign_xor {n : ℕ} (v : Fin (2^n)) (x y : ℕ) :
    signMask v x * signMask v y = signMask v (x ^^^ y) := by
  rw [signMask, signMask, ← prod_mul_distrib, signMask]
  apply prod_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases maskBits n v i <;> cases x.testBit i <;> cases y.testBit i <;> norm_num

private theorem sign_sq {n : ℕ} (v : Fin (2^n)) (x : ℕ) : signMask v x ^ 2 = 1 := by
  rw [sq, sign_xor, Nat.xor_self, sign_zero]

private theorem sign_mean {n x : ℕ} (hx : x < 2^n) :
    ∑ v : Fin (2^n), signMask v x = if x=0 then (2:ℝ)^n else 0 := by
  by_cases eq : x=0
  · simp [eq, sign_zero]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, x.testBit i = true := by
      by_contra! hn
      apply eq
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases h : i < n
      · simpa using hn ⟨i,h⟩
      · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i)))]
        simp
    rw [ite_eq_right eq]
    unfold signMask
    rw [(maskBits n).sum_comp (fun v => ∏ j : Fin n, if v j && x.testBit j then (-1 : ℝ) else 1),
      ← Fintype.prod_sum (fun (j : Fin n) (b : Bool) => if b && x.testBit j then (-1 : ℝ) else 1)]
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- The unordered pairs of distinct exponents in a prefix. -/
private def exponentPairs (L : ℕ) := ((range L) ×ˢ (range L)).filter fun p => p.1 < p.2

private theorem split_pairs {R : Type*} [AddCommMonoid R] (L : ℕ) (f : ℕ → ℕ → R) :
    ∑ i ∈ range L, ∑ j ∈ range L, f i j =
      (∑ i ∈ range L, f i i) + ∑ p ∈ exponentPairs L, (f p.1 p.2 + f p.2 p.1) := by
  let A := range L ×ˢ range L
  have split := sum_filter_add_sum_filter_not A (fun p => p.1 < p.2) (fun p => f p.1 p.2)
  have split' := sum_filter_add_sum_filter_not (A.filter fun p => ¬p.1 < p.2)
    (fun p => p.1 = p.2) (fun p => f p.1 p.2)
  have diag : ((A.filter fun p => ¬p.1 < p.2).filter fun p => p.1 = p.2) = (range L).diag := by
    ext ⟨i,j⟩; simp [A, mem_diag]; omega
  have rev : (∑ p ∈ (A.filter fun p => ¬p.1 < p.2).filter (fun p => ¬p.1 = p.2), f p.1 p.2) =
      ∑ p ∈ exponentPairs L, f p.2 p.1 := by
    apply sum_bijective Prod.swap (Equiv.prodComm ℕ ℕ).bijective
    · rintro ⟨i,j⟩
      simp [A, exponentPairs]; omega
    · intro _ _; rfl
  rw [diag, sum_diag, rev] at split'
  rw [← split', sum_product] at split
  rw [← split, sum_add_distrib]
  exact add_left_comm ..

private theorem norm_four_pair {n : ℕ} (x y : ℕ) (hx : x < 2^n) (hy : y < 2^n)
    (hne : x ≠ y) (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ v : Fin (2^n), ‖(signMask v x : ℂ)*z + (signMask v y : ℂ)*star z‖^4 =
      (2:ℝ)^n * (6+2*(z^4).re) := by
  have hz' : z.re^2 + z.im^2 = 1 := by
    have H := congrArg (fun r : ℝ => r^2) hz
    change ‖z‖^2 = (1:ℝ)^2 at H
    rw [Complex.sq_norm, Complex.normSq_apply] at H
    nlinarith
  have pt (v : Fin (2^n)) :
      ‖(signMask v x : ℂ)*z + (signMask v y : ℂ)*star z‖^4 =
      6+2*(z^4).re + (8*(z.re^2-z.im^2))*signMask v (x ^^^ y) := by
    have bin (t : ℕ) : signMask v t = 1 ∨ signMask v t = -1 := by
      rcases sq_eq_one_iff.mp (sign_sq v t) with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [← sign_xor]
    conv_lhs => rw [show 4 = 2*2 by decide, pow_mul, Complex.sq_norm]
    rcases bin x with h₁ | h₁ <;> rcases bin y with h₂ | h₂ <;>
      simp [h₁, h₂, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_succ] <;>
      nlinarith [sq_nonneg (z.re^2-z.im^2), congrArg (fun t : ℝ => t^2) hz',
        congrArg (fun t : ℝ => t*z.re^2) hz', congrArg (fun t : ℝ => t*z.im^2) hz']
  simp_rw [pt]
  rw [sum_add_distrib, ← mul_sum, sign_mean (Nat.xor_lt_two_pow hx hy)]
  simp [Nat.xor_eq_zero_iff, hne]
  ring

private theorem diag_four {n L : ℕ} (x : ℕ → ℕ) (bound : ∀ i ∈ range L, x i < 2^n)
    (δ : ℕ × ℕ → ℕ) (disp : ∀ p, δ p = x p.1 ^^^ x p.2)
    (nz : ∀ p ∈ exponentPairs L, δ p ≠ 0) (inj : Set.InjOn δ (exponentPairs L)) :
    ∑ v : Fin (2^n), (∑ i ∈ range L, signMask v (x i))^4 =
      (2 : ℝ)^n * ((L : ℝ)^2 + 4*(exponentPairs L).card) := by
  let P := exponentPairs L
  let N := (2 : ℝ)^n
  let A (v : Fin (2^n)) := ∑ p ∈ P, signMask v (δ p)
  have hb {p} (hp : p ∈ P) : δ p < 2^n := by
    obtain ⟨⟨h₁,h₂⟩,_⟩ := (by simpa only [P, exponentPairs, mem_filter, mem_product] using hp :
      (p.1 ∈ range L ∧ p.2 ∈ range L) ∧ p.1 < p.2)
    rw [disp]; exact Nat.xor_lt_two_pow (bound _ h₁) (bound _ h₂)
  have first : ∑ v, A v = 0 := by
    unfold A
    rw [sum_comm]
    exact sum_eq_zero fun p hp => (sign_mean (hb hp)).trans (ite_eq_right (nz p hp))
  have second : ∑ v, A v ^ 2 = P.card * N := by
    simp only [A, sq, sum_mul, mul_sum, sign_xor]
    rw [sum_comm]
    have row (p) (hp : p ∈ P) : ∑ v : Fin (2^n), ∑ q ∈ P, signMask v (δ q ^^^ δ p) = N := by
      rw [sum_comm, sum_eq_single p]
      · simpa [N] using sign_mean (n := n) (x := 0) (by positivity)
      · intro q hq hqp
        rw [sign_mean (Nat.xor_lt_two_pow (hb hq) (hb hp))]
        exact ite_eq_right (fun he => hqp (inj hq hp (Nat.xor_eq_zero_iff.mp he)))
      · exact fun h => (h hp).elim
    rw [sum_congr rfl row]
    simp
  have expand (v : Fin (2^n)) : (∑ i ∈ range L, signMask v (x i))^2 = (L:ℝ)+2*A v := by
    simp only [sq, sum_mul, mul_sum]
    rw [split_pairs]
    simp [sign_xor, sign_zero, A, P, disp, Nat.xor_comm, two_mul, sum_add_distrib]
  have pt (v : Fin (2^n)) : (∑ i ∈ range L, signMask v (x i))^4 =
      (L:ℝ)^2 + (4*L)*A v + 4*A v^2 := by
    rw [show 4 = 2*2 by decide, pow_mul, expand]; ring
  simp_rw [pt]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, first, second]
  simp [N]
  ring

private theorem disjoint_bins {α β : Type*} [DecidableEq β] [Fintype β]
    (P : Finset α) (d : α → β) (z : β) (nz : ∀ p ∈ P, d p ≠ z) (inj : Set.InjOn d P)
    (A : ℂ) (f : α → ℂ) :
    (∑ u : β, ‖(if u = z then A else 0) + ∑ p ∈ P, (if u = d p then f p else 0)‖^4) =
      ‖A‖^4 + ∑ p ∈ P, ‖f p‖^4 := by
  classical
  let B (u : β) := (if u = z then A else 0) + ∑ p ∈ P, (if u = d p then f p else 0)
  have Bz : B z = A := by
    have h := sum_eq_zero (s := P) (f := fun p => if z = d p then f p else 0)
      (fun p hp => ite_eq_right (nz p hp).symm)
    simp [B, h]
  have Bp (p) (hp : p ∈ P) : B (d p) = f p := by
    simp only [B, ite_eq_right (nz p hp), zero_add]
    rw [sum_eq_single p, ite_eq_left rfl]
    · intro q hq hqp
      exact ite_eq_right (fun he => hqp (inj hp hq he).symm)
    · exact fun h => (h hp).elim
  have hz : z ∉ P.image d := by
    rintro hz
    obtain ⟨p,hp,he⟩ := mem_image.mp hz
    exact nz p hp he
  change (∑ u, ‖B u‖^4) = _
  rw [← sum_subset (subset_univ (insert z (P.image d))) (by
    intro u _ hu
    simp only [mem_insert, mem_image, not_or, not_exists, not_and] at hu
    have h := sum_eq_zero (s := P) (f := fun p => if u = d p then f p else 0)
      (fun p hp => ite_eq_right (Ne.symm (hu.2 p hp)))
    simp [B, hu.1, h]), sum_insert hz, Bz, sum_image inj]
  exact congrArg (‖A‖^4 + ·) (sum_congr rfl fun p hp => by rw [Bp p hp])

/-- The inner product with a Hermitian Pauli, in computational basis coordinates.
The XOR delta selects the bit flips and the Walsh sign supplies the phase mask. -/
noncomputable def innerPauli {n : ℕ} (ψ : Fin (2^n) → ℂ) (u v : Fin (2^n)) : ℂ :=
  pauliPhase u v * ∑ z, ∑ w, if z.val ^^^ w.val = u.val then
    (signMask v z.val : ℂ) * star (ψ z) * ψ w else 0

private theorem prefix_pauli {n L : ℕ} (x : ℕ → Fin (2^n))
    (hi : Set.InjOn x (range L)) (θ : ℕ → ℂ) (ψ : Fin (2^n) → ℂ)
    (hon : ∀ e ∈ range L, ψ (x e) = θ e / (Real.sqrt L : ℂ))
    (hoff : ∀ z ∉ (range L).image x, ψ z = 0) (u v : Fin (2^n)) :
    ‖innerPauli ψ u v‖^4 =
    ‖∑ i ∈ range L, ∑ j ∈ range L, if (x i).val ^^^ (x j).val = u.val then
      (signMask v (x i).val : ℂ) * (star (θ i)*θ j) else 0‖^4 / (L:ℝ)^4 := by
  let S := (range L).image x
  let f (z w : Fin (2^n)) := if z.val ^^^ w.val = u.val then
    (signMask v z.val : ℂ)*star (ψ z)*ψ w else 0
  have rows (z : Fin (2^n)) : ∑ w, f z w = ∑ j ∈ range L, f z (x j) := by
    rw [← sum_subset (subset_univ S) (by intro w _ hw; simp [f, hoff w hw]), sum_image hi]
  have cols : ∑ z, ∑ w, f z w = ∑ i ∈ range L, ∑ j ∈ range L, f (x i) (x j) := by
    rw [← sum_subset (subset_univ S) (by intro z _ hz; simp [f, hoff z hz]), sum_image hi]
    exact sum_congr rfl fun i _ => rows (x i)
  have normphase : ‖pauliPhase u v‖ = 1 := by simp [pauliPhase]
  change ‖pauliPhase u v * (∑ z, ∑ w, f z w)‖^4 = _
  rw [norm_mul, normphase, one_mul, cols]
  have hs : (Real.sqrt L : ℂ)^2 = (L : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) L)
  have term (i) (hi' : i ∈ range L) (j) (hj : j ∈ range L) :
      f (x i) (x j) = (if (x i).val ^^^ (x j).val = u.val then
      (signMask v (x i).val : ℂ) * (star (θ i)*θ j) else 0)/(L : ℂ) := by
    simp only [f, hon i hi', hon j hj]
    split_ifs
    · rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← hs]
      ring
    · simp
  rw [sum_congr rfl (fun i hi' => sum_congr rfl (term i hi'))]
  simp only [← sum_div, norm_div, Complex.norm_natCast, div_pow]

private theorem phase_pair_sum {L : ℕ} (hL : 0 < L) (h : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ L) :
    let θ (i : ℕ) := ζ^(h*i)
    (L : ℝ) + 2 * ∑ p ∈ exponentPairs L, ((star (θ p.1)*θ p.2)^4).re =
      if L ∣ 4*h then (L : ℝ)^2 else 0 := by
  let θ (i : ℕ) := ζ^(h*i)
  let F (i j : ℕ) := ((star (θ i)*θ j)^4).re
  have diag (i) : F i i = 1 := by
    have hn : ‖θ i‖ = 1 := by simp [θ, hζ.norm'_eq_one hL.ne']
    simp [F, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
  have sym (i j : ℕ) : F j i = F i j := by
    have he : (star (θ j)*θ i)^4 = star ((star (θ i)*θ j)^4) := by
      simp [star_pow, star_mul]
    exact (congrArg Complex.re he).trans (Complex.conj_re _)
  have pairs := split_pairs L F
  simp_rw [diag] at pairs
  have row (p : ℕ × ℕ) : F p.1 p.2 + F p.2 p.1 = 2*F p.1 p.2 := by rw [sym p.1, two_mul]
  simp_rw [row] at pairs
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, ← mul_sum] at pairs
  change (L:ℝ) + 2*∑ p ∈ exponentPairs L, F p.1 p.2 = _
  rw [← pairs]
  have eq : (∑ i ∈ range L, ∑ j ∈ range L, F i j) = ‖∑ i ∈ range L, θ i ^ 4‖^2 := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), Complex.normSq_eq_conj_mul_self]
    simp only [F, mul_pow, Complex.star_def, map_pow, map_sum, mul_sum, sum_mul, Complex.re_sum]
    exact sum_comm
  rw [eq]
  have factor (i) : θ i ^ 4 = (ζ^(4*h))^i := by
    simp only [θ, ← pow_mul]; congr 1; ring
  simp_rw [factor]
  split_ifs with hd
  · simp [(hζ.pow_eq_one_iff_dvd _).mpr hd]
  · have H := geom_sum_mul (ζ^(4*h)) L
    rw [← pow_mul, mul_comm _ L, pow_mul ζ L, hζ.pow_eq_one, one_pow, sub_self] at H
    rw [(mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd _).mp hd))]
    simp

/-- The exact phase-sensitive inverse stabilizer Rényi-2 moment. The exponent map
lists the collision-free prefix in order. The result holds for any positive
length and hence for every dyadic GN round. -/
theorem binarySidon_pauli_fourth_moment {n L : ℕ} (hL : 0 < L) (h : ℕ)
    (x : ℕ → Fin (2^n)) (hi : Set.InjOn x (range L))
    (hs : IsBinarySidon ((range L).image fun i => (x i).val))
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ L) (ψ : Fin (2^n) → ℂ)
    (hon : ∀ i ∈ range L, ψ (x i) = ζ^(h*i)/(Real.sqrt L : ℂ))
    (hoff : ∀ z ∉ (range L).image x, ψ z = 0) :
    ((2:ℝ)^n)⁻¹ * ∑ u, ∑ v, ‖innerPauli ψ u v‖^4 =
      (((6 + if L ∣ 4*h then 1 else 0 : ℕ) : ℝ) * (L:ℝ)^2 - 6*L)/(L:ℝ)^4 := by
  let P := exponentPairs L
  let N := (2:ℝ)^n
  let θ (i : ℕ) := ζ^(h*i)
  let δ (p : ℕ × ℕ) : Fin (2^n) :=
    ⟨(x p.1).val ^^^ (x p.2).val, Nat.xor_lt_two_pow (x p.1).isLt (x p.2).isLt⟩
  let z (p : ℕ × ℕ) := star (θ p.1)*θ p.2
  have memP {p : ℕ × ℕ} (hp : p ∈ P) :
      (p.1 ∈ range L ∧ p.2 ∈ range L) ∧ p.1 < p.2 := by
    simpa only [P, exponentPairs, mem_filter, mem_product] using hp
  have different {p : ℕ × ℕ} (hp : p ∈ P) : (x p.1).val ≠ (x p.2).val := fun eq =>
    (memP hp).2.ne (hi (memP hp).1.1 (memP hp).1.2 (Fin.ext eq))
  have nz (p) (hp : p ∈ P) : (δ p).val ≠ 0 := mt Nat.xor_eq_zero_iff.mp (different hp)
  have inj : Set.InjOn (fun p => (δ p).val) P := by
    intro p hp q hq he
    have mem (i : ℕ) (hi' : i ∈ range L) :
        (x i).val ∈ (range L).image (fun j => (x j).val) := mem_image_of_mem _ hi'
    obtain ⟨⟨hp₁,hp₂⟩,hlt⟩ := memP hp
    obtain ⟨⟨hq₁,hq₂⟩,hlt'⟩ := memP hq
    rcases hs _ (mem _ hp₁) _ (mem _ hp₂) _ (mem _ hq₁) _ (mem _ hq₂) (different hp) he with H | H
    · exact Prod.ext (hi hp₁ hq₁ (Fin.ext H.1)) (hi hp₂ hq₂ (Fin.ext H.2))
    · have he₁ := hi hp₁ hq₂ (Fin.ext H.1)
      have he₂ := hi hp₂ hq₁ (Fin.ext H.2)
      omega
  have normθ (i) : ‖θ i‖ = 1 := by simp [θ, hζ.norm'_eq_one hL.ne']
  have diag (i) : z (i,i) = 1 := by
    simp [z, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, normθ]
  have swap (p : ℕ × ℕ) : z (p.2,p.1) = star (z p) := by simp [z, star_mul]
  let A (v : Fin (2^n)) := ∑ i ∈ range L, signMask v (x i).val
  let F (p : ℕ × ℕ) (v : Fin (2^n)) :=
    (signMask v (x p.1).val : ℂ)*z p + (signMask v (x p.2).val : ℂ)*star (z p)
  let raw (u v : Fin (2^n)) := (if u=0 then (A v : ℂ) else 0) +
    ∑ p ∈ P, if u = δ p then F p v else 0
  have normR (u v : Fin (2^n)) : ‖innerPauli ψ u v‖^4 = ‖raw u v‖^4/(L:ℝ)^4 := by
    rw [prefix_pauli x hi θ ψ hon hoff u v]
    congr 3
    rw [split_pairs]
    let g (p : ℕ × ℕ) := if (x p.1).val ^^^ (x p.2).val = u.val then
      (signMask v (x p.1).val : ℂ)*z p else 0
    change (∑ i ∈ range L, g (i,i)) + (∑ p ∈ P, (g p + g (p.2,p.1))) = _
    have d0 (i) : g (i,i) = if u=0 then (signMask v (x i).val : ℂ) else 0 := by
      simp only [g, Nat.xor_self, diag, mul_one]
      congr 1
      exact propext ⟨fun H => Fin.ext H.symm, fun H => (congrArg Fin.val H).symm⟩
    have off (p : ℕ × ℕ) : g p + g (p.2,p.1) = if u = δ p then F p v else 0 := by
      simp only [g, swap, F, Nat.xor_comm (x p.2).val (x p.1).val]
      change (if (δ p).val = u.val then _ else _) + (if (δ p).val = u.val then _ else _) = _
      by_cases e : u = δ p
      · simp [e]
      · have he : (δ p).val ≠ u.val := fun hh => e (Fin.ext hh.symm)
        simp only [ite_eq_right he, ite_eq_right e, add_zero]
    simp_rw [d0, off]
    simp [raw, A, sum_ite_irrel]
  have bins (v : Fin (2^n)) : ∑ u, ‖raw u v‖^4 = (A v)^4 + ∑ p ∈ P, ‖F p v‖^4 := by
    have H := disjoint_bins P δ 0 (fun p hp he => nz p hp (congrArg Fin.val he))
      (fun p hp q hq he => inj hp hq (congrArg Fin.val he)) (A v : ℂ) (fun p => F p v)
    simpa only [raw, Complex.norm_real, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using H
  have diagonal : ∑ v, A v^4 = N*((L:ℝ)^2+4*P.card) :=
    diag_four (fun i => (x i).val) (fun i _ => (x i).isLt) (fun p => (δ p).val)
      (fun _ => rfl) nz inj
  have perPair (p) (hp : p ∈ P) : ∑ v, ‖F p v‖^4 = N*(6+2*((z p)^4).re) :=
    norm_four_pair _ _ (x p.1).isLt (x p.2).isLt (different hp) (z p)
      (by simp [z, normθ])
  have pc : (L:ℝ)^2 = L + 2*(P.card : ℝ) := by
    have H := split_pairs (R := ℝ) L (fun _ _ => 1)
    simpa [P, sq, mul_comm, two_mul] using H
  have ph := phase_pair_sum hL h ζ hζ
  change (L:ℝ) + 2 * ∑ p ∈ P, ((z p)^4).re = _ at ph
  simp_rw [normR]
  rw [sum_comm]
  simp only [← sum_div]
  simp_rw [bins]
  rw [sum_add_distrib, diagonal, sum_comm (s := univ) (t := P), sum_congr rfl perPair, ← mul_sum,
    sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  change N⁻¹ * ((N * _ + N * _)/(L:ℝ)^4) = _
  have hN : 0 < N := by dsimp [N]; positivity
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  split_ifs at ph ⊢ <;> push_cast <;> field_simp <;> nlinarith [congrArg (fun a : ℝ => N*a) ph,
    congrArg (fun a : ℝ => N*a) pc]

/-! ## Collision multiplicities and path weights -/

/-- Ordered pairs of paths that finish at the same work-register value. -/
def collisionPairs {G : Type*} [Group G] [DecidableEq G] (a : G) (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((range Q) ×ˢ (range Q)).filter fun p => a ^ p.1 = a ^ p.2

private theorem residue_card {r K t j : ℕ} (ht : t < r) (hj : j < r) :
    ((range (K*r+t)).filter fun x => x % r = j).card = if j < t then K+1 else K := by
  have hr : 0 < r := by omega
  have bound (m : ℕ) : m*r+j < K*r+t ↔ m < (if j < t then K+1 else K) := by
    by_cases h : m < K
    · have h1 := Nat.mul_le_mul_right r (show m+1 ≤ K by omega)
      rw [Nat.add_mul, one_mul] at h1
      split <;> omega
    · by_cases eq : m = K
      · subst m
        split <;> omega
      · have h1 := Nat.mul_le_mul_right r (show K+1 ≤ m by omega)
        rw [Nat.add_mul, one_mul] at h1
        split <;> omega
  conv_rhs => rw [← card_range (if j < t then K+1 else K)]
  apply card_bij' (fun x _ => x/r) (fun m _ => m*r+j)
  · intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    apply mem_range.mpr ((bound _).mp ?_)
    rw [← he, Nat.mul_comm, Nat.div_add_mod]
    exact mem_range.mp hx
  · intro m hm
    exact mem_filter.mpr ⟨mem_range.mpr ((bound _).mpr (mem_range.mp hm)),
      by simp [Nat.add_mod, Nat.mod_eq_of_lt hj]⟩
  · intro x hx
    rw [← (mem_filter.mp hx).2, Nat.mul_comm, Nat.div_add_mod]
  · intro m _
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt hj, add_zero]

/-- Exact collision count, including a partially filled final period, and its
Cauchy–Schwarz lower bound. -/
theorem shor_collision_pair_count {G : Type*} [Group G] [DecidableEq G] (a : G)
    {Q r K t : ℕ} (hr : r = orderOf a) (ht : t < r) (hQ : Q = K*r+t) :
    (collisionPairs a Q).card = (r-t)*K^2 + t*(K+1)^2 ∧
      (Q : ℝ)^2 / r ≤ ((collisionPairs a Q).card : ℝ) := by
  have hpos : 0 < r := by omega
  have fiber (j : ℕ) : ((collisionPairs a Q).filter (fun p => p.1 % r = j)) =
      ((range Q).filter (fun x => x % r = j)) ×ˢ ((range Q).filter (fun x => x % r = j)) := by
    ext ⟨x,y⟩
    simp only [collisionPairs, mem_filter, mem_product, pow_eq_pow_iff_modEq, Nat.ModEq, ← hr]
    grind
  have count := card_eq_sum_card_fiberwise (s := collisionPairs a Q) (t := range r)
    (f := fun p => p.1 % r) (fun p _ => mem_range.mpr (Nat.mod_lt p.1 hpos))
  simp_rw [fiber, card_product, hQ, ← sq] at count
  have term (j : ℕ) (hj : j ∈ range r) :
      ((range (K*r+t)).filter (fun x => x % r = j)).card ^ 2 =
        if j < t then (K+1)^2 else K^2 := by
    rw [residue_card ht (mem_range.mp hj)]
    split <;> rfl
  rw [sum_congr rfl term, sum_ite] at count
  have left : (range r).filter (fun j => j < t) = range t := by ext; simp; omega
  have right : (range r).filter (fun j => ¬ j < t) = Ico t r := by ext; simp; omega
  rw [left, right] at count
  simp only [sum_const, card_range, Nat.card_Ico, nsmul_eq_mul] at count
  change (collisionPairs a (K*r+t)).card = t*(K+1)^2+(r-t)*K^2 at count
  rw [add_comm (t * (K+1)^2)] at count
  rw [hQ, count]
  refine ⟨rfl, ?_⟩
  push_cast [Nat.cast_sub ht.le]
  apply (div_le_iff₀ (by exact_mod_cast hpos : 0 < (r : ℝ))).mpr
  have htr : (0 : ℝ) ≤ r - t := sub_nonneg.mpr (by exact_mod_cast ht.le)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) htr]

/-- Total absolute weight of real paths before dividing by the Fourier-grid normalization. -/
noncomputable def realPathAbsSum (r Q y : ℕ) : ℝ :=
  Q + 2 * ∑ d ∈ Icc 1 ((Q-1)/r), ((Q-d*r : ℕ) : ℝ) *
    |Real.cos (2 * Real.pi * ((d*r*y : ℕ) : ℝ) / Q)|

/-- Sum of absolute complex path weights at one readout bin. -/
noncomputable def complexPathAbsMass {G : Type*} [Group G] [DecidableEq G] (a : G) (Q y : ℕ) : ℝ :=
  ∑ p ∈ collisionPairs a Q,
    ‖Complex.exp (2*Real.pi*Complex.I*((y:ℂ)*((p.1:ℂ)-p.2))/Q) / (Q:ℂ)^2‖

/-- Complex absolute mass is independent of the readout bin. Dividing by its
total mass gives the uniform sign-quenched distribution. -/
theorem shor_complex_path_abs_mass {G : Type*} [Group G] [DecidableEq G] (a : G)
    {Q : ℕ} (hQ : 0 < Q) (y : ℕ) :
    complexPathAbsMass a Q y = ((collisionPairs a Q).card : ℝ)/(Q:ℝ)^2 ∧
    complexPathAbsMass a Q y / (∑ v ∈ range Q, complexPathAbsMass a Q v) = (Q : ℝ)⁻¹ := by
  have eq (v : ℕ) : complexPathAbsMass a Q v = ((collisionPairs a Q).card : ℝ)/(Q:ℝ)^2 := by
    simp [complexPathAbsMass, Complex.norm_exp, Complex.mul_re, Complex.mul_im, div_eq_mul_inv]
  have nonempty : (0,0) ∈ collisionPairs a Q := by simp [collisionPairs, hQ]
  have hc : ((collisionPairs a Q).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨_,nonempty⟩).ne'
  simp_rw [eq]
  simp [field]

/-- The ratio of total complex absolute weight to the probability of a bin is
the collision count divided by the unnormalized signed mass. -/
theorem shor_complex_path_sign_cost {G : Type*} [Group G] [DecidableEq G] (a : G)
    {Q : ℕ} (hQ : 0 < Q) (y : ℕ) :
    complexPathAbsMass a Q y / ScatteredReadout.shorProb a Q y =
      ((collisionPairs a Q).card : ℝ) / ((Q:ℝ)^2 * ScatteredReadout.shorProb a Q y) := by
  rw [(shor_complex_path_abs_mass a hQ y).1, div_div]

private theorem lag_sum {G : Type*} [Group G] [DecidableEq G] (a : G)
    {r Q : ℕ} (hr : r = orderOf a) (hp : 0 < r) (f : ℕ → ℝ) (g : ℕ × ℕ → ℝ)
    (sym : ∀ x y, g (x,y) = g (y,x)) (lag : ∀ x s, g (x,x+s) = f s) :
    ∑ p ∈ collisionPairs a Q, g p =
      Q*f 0 + 2*∑ d ∈ Icc 1 ((Q-1)/r), ((Q-d*r : ℕ) : ℝ) * f (d*r) := by
  let C := collisionPairs a Q
  let s := C.filter (fun p => p.1 < p.2)
  let v := C.filter (fun p => ¬ p.1 < p.2)
  let bot := v.filter (fun p => p.1 ≠ p.2)
  have diag : v.filter (fun p => ¬ p.1 ≠ p.2) = (range Q).diag := by
    ext ⟨x,y⟩
    simp [v, C, collisionPairs, mem_diag]
    grind
  have rev : ∑ p ∈ bot, g p = ∑ p ∈ s, g p := by
    apply sum_bijective Prod.swap (Equiv.prodComm ℕ ℕ).bijective
    · rintro ⟨x,y⟩
      simp [bot, v, C, s, collisionPairs]
      grind
    · rintro ⟨x,y⟩ _
      exact sym x y
  have hd : ∑ p ∈ (range Q).diag, g p = Q*f 0 := by
    rw [sum_diag]
    simpa using sum_congr (s₁ := range Q) rfl (fun i _ => show g (i,i) = f 0 by simpa using lag i 0)
  have full := sum_filter_add_sum_filter_not C (fun p => p.1 < p.2) g
  have lower := sum_filter_add_sum_filter_not v (fun p => p.1 ≠ p.2) g
  change (∑ p ∈ bot, g p) + _ = _ at lower
  rw [rev, diag, hd] at lower
  change (∑ p ∈ s, g p) + (∑ p ∈ v, g p) = _ at full
  rw [← lower] at full
  have upper : ∑ p ∈ s, g p = ∑ d ∈ Icc 1 ((Q-1)/r), ((Q-d*r : ℕ) : ℝ) * f (d*r) := by
    let A := (Icc 1 ((Q-1)/r)).sigma fun d => range (Q-d*r)
    have H : ∑ w ∈ A, f (w.1*r) = ∑ p ∈ s, g p := by
      apply sum_bij (fun w _ => (w.2, w.2+w.1*r))
      · rintro ⟨d,i⟩ hw
        obtain ⟨⟨hd, _⟩, hi⟩ : (1 ≤ d ∧ d ≤ (Q-1)/r) ∧ i < Q-d*r := by simpa [A] using hw
        have hdpos : 0 < d*r := by positivity
        simp only [s, C, collisionPairs, mem_filter, mem_product, mem_range]
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [pow_eq_pow_iff_modEq, ← hr]
        exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
      · rintro ⟨d,i⟩ _ ⟨e,j⟩ _ he
        obtain ⟨rfl, he'⟩ := Prod.mk.inj he
        have : d = e := Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel he')
        subst e
        rfl
      · rintro ⟨i,j⟩ hj
        obtain ⟨⟨⟨_, hjQ⟩, he⟩, hij⟩ :
            ((i < Q ∧ j < Q) ∧ a^i = a^j) ∧ i < j := by simpa [s,C,collisionPairs] using hj
        obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hij.le).mp (hr ▸ pow_eq_pow_iff_modEq.mp he)
        have eq : j = i+d*r := by rw [Nat.mul_comm] at hd; omega
        refine ⟨⟨d,i⟩, ?_, by simp [eq]⟩
        simp only [A, mem_sigma, mem_Icc, mem_range]
        exact ⟨⟨by by_contra! h; simp [show d = 0 by omega] at eq; omega,
          (Nat.le_div_iff_mul_le hp).mpr (by omega)⟩, by omega⟩
      · intro w _
        exact (lag _ _).symm
    rw [← H, sum_sigma]
    simp
  rw [← full, upper]
  ring

private theorem real_cos_sum {G : Type*} [Group G] [DecidableEq G] (a : G) {Q : ℕ}
    (hQ : 0 < Q) (y : ℕ) :
    0 ≤ ∑ p ∈ collisionPairs a Q, Real.cos (2*Real.pi*((p.1 : ℝ)-p.2)*y/Q) := by
  have h := ScatteredReadout.shorProb_nonneg a Q y
  unfold ScatteredReadout.shorProb at h
  have hr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hn := (le_div_iff₀ (sq_pos_of_pos hr)).mp h
  rw [zero_mul] at hn
  simp only [Complex.re_sum] at hn
  rw [collisionPairs, sum_filter, sum_product]
  convert hn using 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro z _
  split_ifs
  · rw [Complex.exp_re]
    push_cast
    simp [Complex.div_natCast_re, Complex.div_natCast_im, Complex.mul_re, Complex.mul_im]
    congr 1
    ring
  · rfl

/-- Absolute real path mass is between half and all of the ordered collision mass. -/
theorem shor_real_path_negativity_bounds {G : Type*} [Group G] [DecidableEq G] (a : G)
    {r Q : ℕ} (hr : r = orderOf a) (hp : 0 < r) (hQ : 0 < Q) (y : ℕ) :
    ((collisionPairs a Q).card : ℝ)/2 ≤ realPathAbsSum r Q y ∧
      realPathAbsSum r Q y ≤ (collisionPairs a Q).card := by
  let angle (p : ℕ × ℕ) := 2*Real.pi*((p.1 : ℝ)-p.2)*y/Q
  have H := lag_sum (Q := Q) a hr hp (fun s => |Real.cos (2*Real.pi*(s*y)/Q)|)
    (fun p => |Real.cos (angle p)|) (by
      intro x z
      dsimp [angle]
      rw [← Real.cos_neg (2*Real.pi*((z:ℝ)-x)*y/Q)]
      congr 2
      ring) (by
      intro x s
      dsimp [angle]
      push_cast
      rw [← Real.cos_neg (2*Real.pi*(s*y)/Q)]
      congr 2
      ring)
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, Real.cos_zero, abs_one, mul_one,
    Nat.cast_mul] at H
  unfold realPathAbsSum
  push_cast
  rw [← H]
  have hdouble := real_cos_sum a hQ (2*y)
  have he (p : ℕ × ℕ) : 2*Real.pi*((p.1 : ℝ)-p.2)*((2*y : ℕ) : ℝ)/Q = 2*angle p := by
    dsimp [angle]; push_cast; ring
  simp_rw [he, Real.cos_two_mul] at hdouble
  let C := collisionPairs a Q
  have one : ∑ _p ∈ C, (1 : ℝ) = C.card := by simp
  change 0 ≤ ∑ p ∈ C, (2 * Real.cos (angle p)^2 - 1) at hdouble
  rw [sum_sub_distrib, ← mul_sum, one] at hdouble
  have hab (p) : |Real.cos (angle p)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  constructor
  · have hsq : ∑ p ∈ C, Real.cos (angle p)^2 ≤ ∑ p ∈ C, |Real.cos (angle p)| := by
      apply sum_le_sum
      intro p _
      nlinarith [mul_nonneg (abs_nonneg (Real.cos (angle p))) (sub_nonneg.mpr (hab p)),
        sq_abs (Real.cos (angle p))]
    change (C.card : ℝ)/2 ≤ _
    linarith
  · exact (sum_le_sum fun p _ => hab p).trans_eq one

/-! ## A bounded Fourier test for sign-quenched sampling -/

private theorem tv_test {Q : ℕ} (hQ : 0 < Q) (p W : ℕ → ℝ)
    (mass : ∑ y ∈ range Q, p y = 1) (hW : ∀ y, W y ∈ Set.Icc 0 1) :
    (∑ y ∈ range Q, p y * W y) - (∑ y ∈ range Q, (Q : ℝ)⁻¹ * W y) ≤
      (1/2 : ℝ)*∑ y ∈ range Q, |p y - (Q : ℝ)⁻¹| := by
  have center : ∑ y ∈ range Q, (p y - (Q : ℝ)⁻¹) = 0 := by
    simp [sum_sub_distrib, mass, hQ.ne']
  have pt (y : ℕ) : (p y - (Q : ℝ)⁻¹)*W y ≤
      (|p y - (Q : ℝ)⁻¹| + (p y - (Q : ℝ)⁻¹))/2 := by
    rcases le_total 0 (p y - (Q : ℝ)⁻¹) with h | h
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg h (sub_nonneg.mpr (hW y).2)]
    · rw [abs_of_nonpos h]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h (hW y).1]
  have H := sum_le_sum (s := range Q) (fun y _ => pt y)
  simp only [← sum_div, sum_add_distrib, center, add_zero, sub_mul, sum_sub_distrib] at H
  linarith

private theorem geometric_grid {Q : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ Q)
    {d : ℕ} (hd : d < Q) :
    ∑ y ∈ range Q, ζ^(d*y) = if d = 0 then (Q : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · simp_rw [pow_mul]
    have H := geom_sum_mul (ζ^d) Q
    rw [← pow_mul, mul_comm d Q, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at H
    exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt h hd))

/-- The sign-quenched output is uniform. Testing with the normalized square of
a geometric sum at multiples of the period gives the weak-sampling TV barrier. -/
theorem sign_quenched_tv_lower {G : Type*} [Group G] [DecidableEq G] (a : G)
    {Q r B : ℕ} (hr : r = orderOf a) (hpos : 0 < r) (hQ : 0 < Q) (hB : 2 ≤ B) :
    1 - 1/(2*((B-1 : ℕ) : ℝ)) - ((r*(2*B+1) : ℕ) : ℝ)/Q ≤
      (1/2 : ℝ) * ∑ y ∈ range Q, |ScatteredReadout.shorProb a Q y - (Q : ℝ)⁻¹| := by
  let K := 2*(B-1)
  let Dmax := r*(2*B+1)
  let p := ScatteredReadout.shorProb a Q
  have hqr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hk : 0 < K := by dsimp [K]; omega
  have hkr : 0 < (K : ℝ) := by exact_mod_cast hk
  have target : (K : ℝ) = 2*((B-1 : ℕ) : ℝ) := by simp [K]
  rw [← target]
  change 1 - 1/(K : ℝ) - (Dmax : ℝ)/Q ≤ _
  by_cases hsmall : Q ≤ Dmax
  · have H : 1 ≤ (Dmax : ℝ)/Q := (one_le_div hqr).mpr (by exact_mod_cast hsmall)
    have hn : 1 - 1/(K : ℝ) - (Dmax : ℝ)/Q ≤ 0 := by linarith [one_div_pos.mpr hkr]
    exact hn.trans (by positivity)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / Q)
  have root : IsPrimitiveRoot ζ Q := Complex.isPrimitiveRoot_exp _ hQ.ne'
  let z (i y : ℕ) := ζ^(i*r*y)
  let c (i j y : ℕ) := (z i y * star (z j y)).re
  have zn (i y : ℕ) : ‖z i y‖ = 1 := by simp [z, root.norm'_eq_one hQ.ne']
  have cancel (i y : ℕ) : z i y * star (z i y) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, zn]; norm_num
  have ordered {i j : ℕ} (hij : j ≤ i) (y : ℕ) : c i j y = (ζ^((i-j)*r*y)).re := by
    have hsplit : z i y = ζ^((i-j)*r*y) * z j y := by
      dsimp only [z]
      rw [← pow_add, ← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hij]
    simp only [c, hsplit, mul_assoc, cancel, mul_one]
  have sym (i j y : ℕ) : c i j y = c j i y := by
    dsimp only [c]
    simp [Complex.mul_re]
    ring
  have grid (d y : ℕ) : ζ^(d*y) =
      Complex.exp (2*Real.pi*Complex.I*((d*y : ℕ) : ℂ)/Q) := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have spectrum {d : ℕ} (hd : d < Q) (hd' : r ∣ d) :
      1 - (d : ℝ)/Q ≤ ∑ y ∈ range Q, p y * (ζ^(d*y)).re := by
    have H := congrArg Complex.re (ScatteredReadout.shor_char_func_eq a hQ hd.le)
    have hd1 : a^d = 1 := orderOf_dvd_iff_pow_eq_one.mp (hr ▸ hd')
    simp only [ScatteredReadout.shorCharFunc, Complex.re_sum, Complex.re_ofReal_mul, ← grid,
      hd1, ite_true, mul_one, Complex.div_natCast_re, Complex.add_re, Complex.natCast_re] at H
    change (∑ y ∈ range Q, p y * (ζ^(d*y)).re) = _ at H
    rw [H, Nat.cast_sub hd.le]
    split_ifs <;> simp <;> field_simp <;> linarith
  have both (i j : ℕ) (hi : i < K) (hj : j < K) :
      (1 - (Dmax : ℝ)/Q ≤ ∑ y ∈ range Q, p y * c i j y) ∧
      (∑ y ∈ range Q, (Q : ℝ)⁻¹ * c i j y) = if i=j then 1 else 0 := by
    wlog hji : j ≤ i generalizing i j
    · simpa only [sym j i, @eq_comm _ j i] using this j i hj hi (by omega)
    let d := (i-j)*r
    have hd : d ≤ Dmax := by
      dsimp [d, Dmax]
      rw [mul_comm r]
      exact Nat.mul_le_mul_right r (by dsimp [K] at hi; omega)
    have hdQ : d < Q := by omega
    simp_rw [ordered hji]
    refine ⟨le_trans (by gcongr) (spectrum hdQ (dvd_mul_left r _)), ?_⟩
    rw [← mul_sum, ← Complex.re_sum, geometric_grid root hdQ]
    by_cases eq : i = j
    · simp [d, eq, hQ.ne']
    · have hn : (i-j)*r ≠ 0 := Nat.mul_ne_zero (by omega) hpos.ne'
      simp [d, eq, hn]
  let W (y : ℕ) := (∑ i ∈ range K, ∑ j ∈ range K, c i j y)/(K : ℝ)^2
  have hW (y : ℕ) : W y ∈ Set.Icc 0 1 := by
    have eq : ∑ i ∈ range K, ∑ j ∈ range K, c i j y = ‖∑ i ∈ range K, z i y‖^2 := by
      rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
      simp [c, mul_sum, Complex.re_sum, mul_comm]
    have hn := norm_sum_le (range K) (fun i => z i y)
    simp [zn] at hn
    dsimp only [W]
    rw [eq]
    exact ⟨by positivity, (div_le_one (sq_pos_of_pos hkr)).mpr (pow_le_pow_left₀ (norm_nonneg _) hn 2)⟩
  have avg (f : ℕ → ℝ) : ∑ y ∈ range Q, f y * W y =
      (∑ i ∈ range K, ∑ j ∈ range K, ∑ y ∈ range Q, f y * c i j y)/(K : ℝ)^2 := by
    simp only [W, ← mul_div_assoc, mul_sum, ← sum_div]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have ideal : 1 - (Dmax : ℝ)/Q ≤ ∑ y ∈ range Q, p y * W y := by
    rw [avg, le_div_iff₀ (sq_pos_of_pos hkr)]
    have H := sum_le_sum (s := range K) (fun i hi => sum_le_sum (s := range K)
      (fun j hj => (both i j (mem_range.mp hi) (mem_range.mp hj)).1))
    simp only [sum_const, card_range, nsmul_eq_mul] at H
    exact le_trans (le_of_eq (by ring)) H
  have uniform : (∑ y ∈ range Q, (Q : ℝ)⁻¹ * W y) = 1/(K : ℝ) := by
    rw [avg (fun _ => (Q : ℝ)⁻¹)]
    have row (i : ℕ) (hi : i ∈ range K) :
        ∑ j ∈ range K, ∑ y ∈ range Q, (Q : ℝ)⁻¹ * c i j y = 1 := by
      rw [sum_congr rfl (fun j hj => (both i j (mem_range.mp hi) (mem_range.mp hj)).2)]
      simp [hi]
    rw [sum_congr rfl row]
    simp
    field_simp
  have H := tv_test hQ p W (ScatteredReadout.shorProb_sum_eq_one a hQ) hW
  rw [uniform] at H
  linarith

/-! ## Product-basis changes of the four-point Fourier transform -/

open scoped Kronecker

/-- Row and column labels in ordinary binary order. -/
def packBits : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- The two-qubit Fourier matrix, in ordinary numerical order. -/
noncomputable def QFT4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun x y => Complex.I ^ (x.val*y.val) / 2

/-- Operator realignment after reversing the output wires. A row combines the
high bit of the first index with the low bit of the second index. -/
def realign {R : Type*} (U : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    U (packBits ((packBits.symm i).1, (packBits.symm j).1))
      (packBits ((packBits.symm j).2, (packBits.symm i).2))

/-- Fourth moment of the singular values of the realigned operator. -/
noncomputable def realignFourthMoment (U : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  let R := realign U
  (R * Rᴴ * R * Rᴴ).trace

/-- Single-qubit tensor product in numerical binary order. -/
def localTensor (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (A ⊗ₖ B).submatrix packBits.symm packBits.symm

private theorem realign_transport (A B C E : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Matrix (Fin 4) (Fin 4) ℂ) :
    realign (localTensor A B * U * localTensor C E) =
      localTensor A Eᵀ * realign U * localTensor Bᵀ C := by
  ext i j
  simp only [realign, localTensor, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Equiv.symm_apply_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  simp only [show packBits.symm 0 = (0,0) from rfl,
    show packBits.symm 1 = (0,1) from rfl,
    show packBits.symm 2 = (1,0) from rfl,
    show packBits.symm 3 = (1,1) from rfl,
    show packBits (0,0) = 0 from rfl,
    show packBits (0,1) = 1 from rfl,
    show packBits (1,0) = 2 from rfl,
    show packBits (1,1) = 3 from rfl]
  ring

private theorem localTensor_unitary {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (ha : A ∈ Matrix.unitaryGroup _ _) (hb : B ∈ Matrix.unitaryGroup _ _) :
    localTensor A B ∈ Matrix.unitaryGroup _ _ := by
  have hA : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp ha
  have hB : B * Bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hb
  apply Matrix.mem_unitaryGroup_iff.mpr
  change _ * (localTensor A B)ᴴ = _
  simp [localTensor, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hA, hB]

/-- The realignment fourth moment is invariant under independent one-qubit
unitaries on all four input/output legs. -/
theorem realign_fourth_moment_local (A B C E : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (ha : A ∈ Matrix.unitaryGroup _ _)
    (hb : B ∈ Matrix.unitaryGroup _ _) (hc : C ∈ Matrix.unitaryGroup _ _)
    (he : E ∈ Matrix.unitaryGroup _ _) :
    realignFourthMoment (localTensor A B * U * localTensor C E) = realignFourthMoment U := by
  let L := localTensor A Eᵀ
  let R := localTensor Bᵀ C
  have hL : Lᴴ * L = 1 := Matrix.mem_unitaryGroup_iff'.mp
    (localTensor_unitary ha (Matrix.transpose_mem_unitaryGroup_iff.mpr he))
  have hR : R * Rᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp
    (localTensor_unitary (Matrix.transpose_mem_unitaryGroup_iff.mpr hb) hc)
  unfold realignFourthMoment
  rw [realign_transport]
  let X := realign U
  change ((L*X*R) * (L*X*R)ᴴ * (L*X*R) * (L*X*R)ᴴ).trace = _
  have cancelR (M : Matrix (Fin 4) (Fin 4) ℂ) : R * (Rᴴ*M) = M := by rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
  have cancelL (M : Matrix (Fin 4) (Fin 4) ℂ) : Lᴴ * (L*M) = M := by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, cancelR, cancelL]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hL, Matrix.mul_one]
  rfl

/-- The output-reversed cut of the four-point Fourier matrix has fourth moment twelve. -/
theorem qft4_realign_fourth_moment : realignFourthMoment QFT4 = 12 := by
  let R := realign QFT4
  let s : ℂ := (1 + Complex.I)/2
  let t : ℂ := (1 - Complex.I)/2
  have gram : R * Rᴴ = !![1, t, 1, -t; s, 1, s, -1; 1, t, 1, -t; -s, -1, -s, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R, realign, QFT4, packBits, finProdFinEquiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_four, Complex.I_sq, Complex.ext_iff,
        Complex.mul_re, Complex.mul_im, s, t, pow_succ]
  change (R*Rᴴ*R*Rᴴ).trace = _
  rw [Matrix.mul_assoc (R*Rᴴ), gram]
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, s, t, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

/-- The permutation matrix with a one in column `σ i` of row `i`. -/
def permMatrix (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

/-- Integer arithmetic suffices for the operator-Schmidt invariant of a permutation. -/
private def permCost (f : Fin 4 → Fin 4) : ℕ :=
  let R := realign (Matrix.of fun i j => if f i = j then (1 : ℕ) else 0)
  let G := R * Rᵀ
  (G*G).trace

private theorem permCost_values : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      permCost ![a,b,c,d] ∈ ({4,8,16} : Finset ℕ) := by
  decide

/-- Exhausting the twenty-four permutations gives fourth moments four, eight, or sixteen. -/
theorem permMatrix_realign_fourth_moment (σ : Equiv.Perm (Fin 4)) :
    realignFourthMoment (permMatrix σ) ∈ ({4,8,16} : Finset ℂ) := by
  classical
  have ne {i j : Fin 4} (h : i ≠ j) : σ i ≠ σ j := fun eq => h (σ.injective eq)
  have H := permCost_values (σ 0) (σ 1) (σ 2) (σ 3) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
  have he : ![σ 0, σ 1, σ 2, σ 3] = (σ : Fin 4 → Fin 4) := by funext i; fin_cases i <;> rfl
  rw [he] at H
  have cast : realignFourthMoment (permMatrix σ) = ↑(permCost σ) := by
    simp only [realignFourthMoment, permCost, Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      realign, permMatrix, apply_ite, Nat.cast_sum]
  rw [cast]
  simp only [mem_insert, mem_singleton] at H ⊢
  exact_mod_cast H

/-- Independent one-qubit input and output unitaries cannot make QFT₄ a permutation. -/
theorem qft4_not_locally_nonnegative :
    ¬ ∃ (A B C E : Matrix.unitaryGroup (Fin 2) ℂ) (σ : Equiv.Perm (Fin 4)),
      localTensor A B * QFT4 * localTensor C E = permMatrix σ := by
  rintro ⟨A,B,C,E,σ,eq⟩
  have H := permMatrix_realign_fourth_moment σ
  rw [← eq, realign_fourth_moment_local _ _ _ _ _ A.property B.property C.property E.property,
    qft4_realign_fourth_moment] at H
  norm_num at H

/-- An entrywise nonnegative unitary has a single unit entry in each row.
Row orthogonality makes the positive supports disjoint, and finiteness exhausts the columns. -/
theorem nonnegative_unitary_eq_permMatrix (U : Matrix (Fin 4) (Fin 4) ℂ)
    (unit : U ∈ Matrix.unitaryGroup _ _)
    (hn : ∀ i j, ∃ t : ℝ, 0 ≤ t ∧ U i j = t) : ∃ σ, U = permMatrix σ := by
  classical
  choose f pos entry using hn
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp unit
  have gram (i j : Fin 4) : ∑ k, f i k * f j k = if i=j then 1 else 0 := by
    have H := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => (M i j).re) hu
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, entry,
      Complex.re_sum, apply_ite Complex.re] using H
  have disj {i j k : Fin 4} (h₁ : f i k ≠ 0) (h₂ : f j k ≠ 0) : i=j := by
    by_contra ne
    have H := gram i j
    rw [ite_eq_right ne] at H
    have eq := (sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (pos i k) (pos j k))).mp H
    exact mul_ne_zero h₁ h₂ (eq k (mem_univ k))
  have exists_col (i : Fin 4) : ∃ k, f i k ≠ 0 := by
    by_contra! H
    have h := gram i i
    simp [H] at h
  choose g hg using exists_col
  have inj : Function.Injective g := by
    intro i j eq
    exact disj (hg i) (eq ▸ hg j)
  let σ := Equiv.ofBijective g ⟨inj, Finite.surjective_of_injective inj⟩
  have off (i k : Fin 4) (h : σ i ≠ k) : f i k = 0 := by
    obtain ⟨j, rfl⟩ := σ.surjective k
    by_contra H
    exact h (congrArg σ (disj H (hg j)))
  have on (i : Fin 4) : f i (σ i) = 1 := by
    have h := gram i i
    rw [sum_eq_single (σ i)] at h
    · simp only [ite_true] at h
      nlinarith [pos i (σ i)]
    · intro j _ he
      simp [off i j he.symm]
    · simp
  refine ⟨σ, ?_⟩
  ext i j
  by_cases h : σ i = j
  · simpa [entry, permMatrix, h] using congrArg Complex.ofReal (h ▸ on i)
  · simp [permMatrix, entry, h, off i j h]

private theorem qft4_unitary : QFT4 ∈ Matrix.unitaryGroup _ _ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change QFT4 * QFT4ᴴ = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [QFT4, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_four, Complex.ext_iff, Complex.mul_re, Complex.mul_im, pow_succ]

/-- In any local input and output basis, at least one Fourier-matrix entry fails
to be a nonnegative real number. -/
theorem qft4_no_entrywise_nonnegative_basis (A B C E : Matrix.unitaryGroup (Fin 2) ℂ) :
    ¬ ∀ i j, ∃ t : ℝ, 0 ≤ t ∧ (localTensor A B * QFT4 * localTensor C E) i j = t := by
  intro H
  have unit := (Matrix.unitaryGroup (Fin 4) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin 4) ℂ).mul_mem (localTensor_unitary A.property B.property) qft4_unitary)
    (localTensor_unitary C.property E.property)
  obtain ⟨σ,eq⟩ := nonnegative_unitary_eq_permMatrix _ unit H
  exact qft4_not_locally_nonnegative ⟨A,B,C,E,σ,eq⟩

/-! ## Binary-clock neighborhoods -/

/-- Majority selector on the high bits of the binary clock. -/
def isFakeHigh (k : ℕ) (u : Fin (4*k+1) → Bool) : Bool :=
  decide (2*k < (univ.filter fun i => u i = true).card)

/-- Every high string is separated by at least `2k+1` bits from the opposite active block. -/
theorem binaryClock_hamming_separation (k : ℕ) (u : Fin (4*k+1) → Bool) :
    (isFakeHigh k u = true → 2*k+1 ≤ hammingDist (fun _ => false) u) ∧
    (isFakeHigh k u = false → 2*k+1 ≤ hammingDist (fun _ => true) u) := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => u i = true)
  simp only [card_univ, Fintype.card_fin] at h
  constructor
  · have eq (i) : (false ≠ u i) ↔ u i = true := by cases u i <;> decide
    simp only [isFakeHigh, decide_eq_true_eq, hammingDist, eq]
    exact id
  · have eq (i) : (true ≠ u i) ↔ ¬ u i = true := ne_comm
    simp only [isFakeHigh, decide_eq_false_iff_not, hammingDist, eq]
    omega

private theorem hamming_diameter {b k : ℕ} {w u v : Fin b → Bool}
    (hu : hammingDist w u ≤ k) (hv : hammingDist w v ≤ k) : hammingDist u v ≤ 2*k := by
  apply le_trans (card_le_card (show univ.filter (fun i => u i ≠ v i) ⊆
    (univ.filter fun i => w i ≠ u i) ∪ (univ.filter fun i => w i ≠ v i) from by
      intro i hi; simp_all; grind))
  exact (card_union_le ..).trans (by change hammingDist w u + hammingDist w v ≤ _; omega)

/-- Sources of opposite selector values reaching a common clock string both lie on the
idle plateau. Projecting onto high bits suffices, so low bits are unrestricted. -/
theorem binaryClock_mixed_sources {k : ℕ} {w u v : Fin (4*k+1) → Bool}
    (hu : hammingDist w u ≤ k) (hv : hammingDist w v ≤ k) (hm : isFakeHigh k u ≠ isFakeHigh k v) :
    (u ≠ fun _ => false) ∧ (u ≠ fun _ => true) ∧ (v ≠ fun _ => false) ∧ (v ≠ fun _ => true) := by
  have oneSide (x y : Fin (4*k+1) → Bool) (hd : hammingDist x y ≤ 2*k)
      (hh : isFakeHigh k x ≠ isFakeHigh k y) :
      (x ≠ fun _ => false) ∧ (x ≠ fun _ => true) := by
    constructor
    · rintro rfl
      have hy : isFakeHigh k y = true := by simpa [isFakeHigh] using hh
      have := (binaryClock_hamming_separation k y).1 hy
      omega
    · rintro rfl
      have hy : isFakeHigh k y = false := by simpa [isFakeHigh, show 2*k < 4*k+1 by omega] using hh
      have := (binaryClock_hamming_separation k y).2 hy
      omega
  exact ⟨(oneSide u v (hamming_diameter hu hv) hm).1,
    (oneSide u v (hamming_diameter hu hv) hm).2, oneSide v u (hamming_diameter hv hu) hm.symm⟩

/-! ## The binary-clock splice -/

private theorem block_mul {τ σ ν D : Type*} [Fintype σ] [Fintype D]
    (A : Matrix (τ × D) (σ × D) ℂ) (B : Matrix (σ × D) (ν × D) ℂ) (t : τ) (v : ν) :
    clockBlock (A * B) t v = ∑ u, clockBlock A t u * clockBlock B u v := by
  ext i j
  change (∑ p, A (t, i) p * B p (v, j)) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.mul_apply, clockBlock, Matrix.submatrix_apply]

private theorem block_star {τ σ D : Type*} (A : Matrix (τ × D) (σ × D) ℂ) (t : τ) (u : σ) :
    clockBlock Aᴴ u t = (clockBlock A t u)ᴴ := rfl

private theorem block_trace {τ D : Type*} [Fintype τ] [Fintype D]
    (A : Matrix (τ × D) (τ × D) ℂ) : A.trace = ∑ t, (clockBlock A t t).trace :=
  Fintype.sum_prod_type _

private theorem trace_observable {τ D : Type*} [Fintype τ] [Fintype D] [DecidableEq τ]
    (A : Matrix (τ × D) (τ × D) ℂ) (t u : τ) (O : Matrix D D ℂ) :
    (A * clockObservable t u O).trace = (clockBlock A u t * O).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    clockObservable, Matrix.of_apply, mul_ite, mul_zero, clockBlock, Matrix.submatrix_apply]
  simp [ite_and]

private theorem block_swap {T : ℕ} {D : Type*}
    {R : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ} (h : R.IsHermitian)
    (t u : Fin (T + 1)) : (clockBlock R t u)ᴴ = clockBlock R u t := by
  rw [← block_star, h.eq]

private theorem plateau_block {T stop : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    {U : Fin T → Matrix D D ℂ} {R : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ}
    (c : Fin (T + 1)) (hR : R.IsHermitian) (hprop : PropagatingHistory U R)
    (idle : ∀ i : Fin T, c.val ≤ i.val → i.val < stop → U i = 1)
    (t u : Fin (T + 1)) (ht : c ≤ t) (htu : t.val ≤ stop)
    (hu : c ≤ u) (huu : u.val ≤ stop) : clockBlock R t u = clockBlock R c c := by
  have row (v a : Fin (T + 1)) : c ≤ v → v.val ≤ stop →
      clockBlock R v a = clockBlock R c a := by
    induction v using Fin.induction with
    | zero =>
      intro h _
      rw [show c = 0 from le_antisymm h (Fin.zero_le _)]
    | succ i ih =>
      intro h hi
      by_cases he : c = i.succ
      · rw [he]
      · have hc : c.val ≤ i.val := by
          have hl : c.val ≤ i.val + 1 := h
          have hn : c.val ≠ i.val + 1 := fun hh => he (Fin.ext hh)
          omega
        change i.val + 1 ≤ _ at hi
        rw [hprop, idle i hc (by omega), Matrix.one_mul, ih hc (by change i.val ≤ _; omega)]
  rw [row t u ht htu, ← block_swap hR u c, row u c hu huu, block_swap hR]

private theorem tensor_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    qubitTensor A * qubitTensor B = qubitTensor (fun i => A i * B i) := by
  ext x y
  simp only [qubitTensor, Matrix.mul_apply, Matrix.of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun i b => A i (x i) b * B i b (y i)).symm

private theorem tensor_star {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (qubitTensor A)ᴴ = qubitTensor (fun i => (A i)ᴴ) := by
  ext x y
  simp [qubitTensor, Matrix.conjTranspose_apply, star_prod]

/-- A binary string clock with legal time columns indexed by the circuit steps. -/
noncomputable def binaryLocalWordSum {b T n k : ℕ} {L : Type*} [Fintype L]
    (clock : Fin (T+1) → Fin b → Bool) (a : L → ℂ) (W : L → LocalTensorWord b n k) :
    Matrix ((Fin b → Bool) × (Fin n → Bool)) (Fin (T+1) × (Fin n → Bool)) ℂ :=
  Matrix.of fun p q => ∑ l, (a l * qubitTensor (W l).clock p.1 (clock q.1)) *
    qubitTensor (W l).data p.2 q.2

private theorem word_block {T b n k : ℕ} {L : Type*} [Fintype L]
    (clock : Fin (T+1) → Fin b → Bool) (a : L → ℂ) (W : L → LocalTensorWord b n k) (w : Fin b → Bool) (t : Fin (T + 1)) :
    clockBlock (binaryLocalWordSum clock a W) w t =
      ∑ l, (a l * qubitTensor (W l).clock w (clock t)) • qubitTensor (W l).data := by
  ext x y
  simp [clockBlock, binaryLocalWordSum, Matrix.sum_apply]

private theorem word_reach {T n k : ℕ} (W : LocalTensorWord T n k)
    (w v : Fin T → Bool) (h : qubitTensor W.clock w v ≠ 0) : hammingDist w v ≤ k := by
  have hs : univ.filter (fun i => w i ≠ v i) ⊆ W.clockSites := by
    intro i hi
    by_contra hn
    apply h
    apply prod_eq_zero (mem_univ i)
    rw [W.clock_off i hn, Matrix.one_apply_ne (mem_filter.mp hi).2]
  exact (card_le_card hs).trans (by have := W.weight; omega)

private theorem word_block_zero {T b n k : ℕ} {L : Type*} [Fintype L]
    (clock : Fin (T+1) → Fin b → Bool) (a : L → ℂ) (W : L → LocalTensorWord b n k) (w : Fin b → Bool) (t : Fin (T + 1))
    (h : ¬hammingDist w (clock t) ≤ k) : clockBlock (binaryLocalWordSum clock a W) w t = 0 := by
  rw [word_block]
  apply sum_eq_zero
  intro l _
  have hz : qubitTensor (W l).clock w (clock t) = 0 :=
    by_contradiction fun hn => h (word_reach _ _ _ hn)
  simp [hz]

private theorem marginal_pair {T n k : ℕ} (V W : LocalTensorWord T n k)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (h : EqualLocalMarginals (2 * k) A B) :
    (qubitTensor V.data * A * (qubitTensor W.data)ᴴ).trace =
      (qubitTensor V.data * B * (qubitTensor W.data)ᴴ).trace := by
  have hprod (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
      (qubitTensor V.data * C * (qubitTensor W.data)ᴴ).trace =
      (C * qubitTensor (fun i => (W.data i)ᴴ * V.data i)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, tensor_star, tensor_mul]
  rw [hprod, hprod]
  apply h (W.dataSites ∪ V.dataSites)
  · exact (card_union_le ..).trans (by have := W.weight; have := V.weight; omega)
  · intro i hi
    simp only [mem_union, not_or] at hi
    simp [W.data_off i hi.1, V.data_off i hi.2]

private theorem marginal_sum {T b n k : ℕ} {L : Type*} [Fintype L]
    (clock : Fin (T+1) → Fin b → Bool) (a : L → ℂ) (W : L → LocalTensorWord b n k) (w : Fin b → Bool) (t u : Fin (T + 1))
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (h : EqualLocalMarginals (2 * k) A B) :
    let F := binaryLocalWordSum clock a W
    (clockBlock F w t * A * (clockBlock F w u)ᴴ).trace =
      (clockBlock F w t * B * (clockBlock F w u)ᴴ).trace := by
  dsimp only
  simp only [word_block, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
  simp_rw [marginal_pair _ _ h]

private theorem reached_trace {τ σ D : Type*} [Fintype τ] [Fintype D]
    (F : Matrix (σ × D) (τ × D) ℂ) (A : Matrix (τ × D) (τ × D) ℂ) (w : σ) :
    (clockBlock (F * A * Fᴴ) w w).trace = ∑ u, ∑ t,
      (clockBlock F w t * clockBlock A t u * (clockBlock F w u)ᴴ).trace := by
  simp only [block_mul, block_star, Matrix.sum_mul, Matrix.trace_sum]

/-- Restriction to the high bits can only decrease Hamming distance. -/
private theorem high_dist_le {b ℓ : ℕ} (u v : Fin (b+ℓ) → Bool) :
    hammingDist (u ∘ Fin.castAdd ℓ) (v ∘ Fin.castAdd ℓ) ≤ hammingDist u v := by
  apply card_le_card_of_injOn (Fin.castAdd ℓ)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · exact (Fin.castAdd_injective b ℓ).injOn

/-- Blockwise form of the two-sided compression for an arbitrary clock selector. -/
noncomputable def binaryClockSplice {τ D' : Type*} (sel : τ → Bool)
    (P M : Matrix (τ × D') (τ × D') ℂ) : Matrix (τ × D') (τ × D') ℂ :=
  Matrix.of fun p q => if sel p.1 && sel q.1 then M p q else P p q

private theorem binary_block {τ D' : Type*} (sel : τ → Bool)
    (P M : Matrix (τ × D') (τ × D') ℂ) (t u : τ) :
    clockBlock (binaryClockSplice sel P M) t u =
      if sel t && sel u then clockBlock M t u else clockBlock P t u := by
  cases ht : sel t <;> cases hu : sel u <;> ext i j <;> simp [clockBlock, binaryClockSplice, ht, hu]

/-- The selector replaces exactly the fake/fake blocks by two-sided projection. -/
theorem binaryClockSplice_eq_projected_difference {τ D' : Type*} [Fintype τ] [Fintype D']
    (sel : τ → Bool) (P M : Matrix (τ × D') (τ × D') ℂ) :
    open scoped Classical in
    let proj := Matrix.diagonal (fun p : τ × D' => if sel p.1 then (1 : ℂ) else 0)
    binaryClockSplice sel P M = P + proj * (M-P) * proj := by
  classical
  ext a b
  cases ha : sel a.1 <;> cases hb : sel b.1 <;>
    simp [binaryClockSplice, Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb]

open scoped ComplexOrder in
/-- Local-square positivity for binary clocks. Every time outside the two active
high blocks belongs to the common idle interval. Its initial marginal suffices. -/
private theorem binary_local_square {T ℓ n k : ℕ} {L : Type*} [Fintype L]
    (clock : Fin (T+1) → Fin (4*k+1+ℓ) → Bool) (c : Fin (T+1)) (stop : ℕ)
    (U : Fin T → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (P M : Matrix (Fin (T+1) × (Fin n → Bool)) (Fin (T+1) × (Fin n→Bool)) ℂ)
    (hP : P.PosSemidef) (hM : M.PosSemidef) (pP : PropagatingHistory U P)
    (pM : PropagatingHistory U M) (idle : ∀ i : Fin T, c.val ≤ i.val → i.val < stop → U i = 1)
    (plateau : ∀ t, (clock t ∘ Fin.castAdd ℓ ≠ fun _ => false) →
      (clock t ∘ Fin.castAdd ℓ ≠ fun _ => true) → c ≤ t ∧ t.val ≤ stop)
    (hmarg : EqualLocalMarginals (2*k) (clockBlock M c c) (clockBlock P c c))
    (a : L → ℂ) (W : L → LocalTensorWord (4*k+1+ℓ) n k) :
    let sel := fun t => isFakeHigh k (clock t ∘ Fin.castAdd ℓ)
    let F := binaryLocalWordSum clock a W
    0 ≤ ((binaryClockSplice sel P M * Fᴴ * F).trace).re := by
  let sel := fun t => isFakeHigh k (clock t ∘ Fin.castAdd ℓ)
  let F := binaryLocalWordSum clock a W
  let B := binaryClockSplice sel P M
  change 0 ≤ (B * Fᴴ * F).trace.re
  rw [Matrix.trace_mul_cycle, block_trace, Complex.re_sum]
  apply sum_nonneg
  intro w _
  let near (t : Fin (T + 1)) := hammingDist w (clock t) ≤ k
  have pos (R : Matrix (Fin (T + 1) × (Fin n → Bool)) (Fin (T + 1) × (Fin n → Bool)) ℂ)
      (hp : R.PosSemidef) : 0 ≤ (clockBlock (F * R * Fᴴ) w w).trace.re := by
    apply (Complex.nonneg_iff.mp _).1
    exact ((hp.mul_mul_conjTranspose_same F).submatrix (Prod.mk w)).trace_nonneg
  have compare (R : Matrix (Fin (T + 1) × (Fin n → Bool)) (Fin (T + 1) × (Fin n → Bool)) ℂ)
      (hp : R.PosSemidef)
      (he : ∀ t u, near t → near u →
        (clockBlock F w t * clockBlock B t u * (clockBlock F w u)ᴴ).trace =
        (clockBlock F w t * clockBlock R t u * (clockBlock F w u)ᴴ).trace) :
      0 ≤ (clockBlock (F * B * Fᴴ) w w).trace.re := by
    have eq : (clockBlock (F * B * Fᴴ) w w).trace = (clockBlock (F * R * Fᴴ) w w).trace := by
      rw [reached_trace, reached_trace]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro t _
      by_cases ht : near t
      · by_cases hu : near u
        · exact he t u ht hu
        · simp only [show clockBlock F w u = 0 from word_block_zero clock a W w u hu,
            Matrix.conjTranspose_zero, Matrix.mul_zero]
      · simp only [show clockBlock F w t = 0 from word_block_zero clock a W w t ht, Matrix.zero_mul]
    rw [eq]
    exact pos R hp
  by_cases late : ∀ t, near t → sel t = true
  · apply compare M hM
    intro t u ht hu
    simp [B, binary_block, late t ht, late u hu]
  · push Not at late
    obtain ⟨v, hv, hearly⟩ := late
    apply compare P hP
    intro t u ht hu
    rw [show clockBlock B t u = _ from binary_block sel P M t u]
    split_ifs with h
    · obtain ⟨hst, hsu⟩ := Bool.and_eq_true_iff.mp h
      have bound (z : Fin (T+1)) (hz : near z) (hsz : sel z = true) : c ≤ z ∧ z.val ≤ stop := by
        have mixed := binaryClock_mixed_sources ((high_dist_le w (clock z)).trans hz)
          ((high_dist_le w (clock v)).trans hv) (show sel z ≠ sel v by simp [hsz, hearly])
        exact plateau z mixed.1 mixed.2.1
      obtain ⟨ht₁,ht₂⟩ := bound t ht hst
      obtain ⟨hu₁,hu₂⟩ := bound u hu hsu
      rw [plateau_block c hM.isHermitian pM idle t u ht₁ ht₂ hu₁ hu₂,
        plateau_block c hP.isHermitian pP idle t u ht₁ ht₂ hu₁ hu₂]
      exact marginal_sum clock a W w t u hmarg
    · rfl

private theorem prop_column {T : ℕ} {D : Type*} [Fintype D] {U : Fin T → Matrix D D ℂ}
    {R : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ} (h : R.IsHermitian)
    (p : PropagatingHistory U R) (i : Fin T) (t : Fin (T + 1)) :
    clockBlock R t i.succ = clockBlock R t i.castSucc * (U i)ᴴ := by
  rw [← block_swap h i.succ t, p, Matrix.conjTranspose_mul, block_swap h]

private theorem clockMass {T : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    {U : Fin T → Matrix D D ℂ} (unit : ∀ i, (U i)ᴴ * U i = 1)
    {R : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ} (h : R.IsHermitian)
    (p : PropagatingHistory U R) (t : Fin (T + 1)) :
    (clockBlock R t t).trace = (clockBlock R 0 0).trace := by
  induction t using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [prop_column h p, p, Matrix.trace_mul_cycle, unit, Matrix.one_mul, ih]

private theorem equal_clockMass {T : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    {U : Fin T → Matrix D D ℂ} (unit : ∀ i, (U i)ᴴ * U i = 1)
    {P M : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ}
    (hP : P.IsHermitian) (hM : M.IsHermitian) (pP : PropagatingHistory U P)
    (pM : PropagatingHistory U M) (hn : M.trace = P.trace) (t : Fin (T + 1)) :
    (clockBlock M t t).trace = (clockBlock P t t).trace := by
  rw [clockMass unit hP pP t, clockMass unit hM pM t]
  rw [block_trace M, block_trace P] at hn
  have hT : (T : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero T
  simpa [clockMass unit hM pM, clockMass unit hP pP, nsmul_eq_mul, hT] using hn

private theorem edge_moments {T : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    {U : Fin T → Matrix D D ℂ} (unit : ∀ i, (U i)ᴴ * U i = 1)
    {R : Matrix (Fin (T + 1) × D) (Fin (T + 1) × D) ℂ} (h : R.IsHermitian)
    (p : PropagatingHistory U R) (i : Fin T) :
    (clockBlock R i.castSucc i.succ * U i).trace = (clockBlock R i.castSucc i.castSucc).trace ∧
    (clockBlock R i.succ i.castSucc * (U i)ᴴ).trace = (clockBlock R i.succ i.succ).trace := by
  constructor
  · rw [prop_column h p, Matrix.mul_assoc, unit, Matrix.mul_one]
  · rw [prop_column h p i i.succ]

/-- A selector splice of two normalized propagating histories has trace one, zero
input and propagation energy, and the fake data block at every selected time.
This applies also to carry edges crossing in either direction. -/
theorem binaryClock_splice_energy_and_output {T : ℕ} {D' : Type*} [Fintype D'] [DecidableEq D']
    (sel : Fin (T+1) → Bool) (start : sel 0 = false)
    (U : Fin T → Matrix D' D' ℂ) (unit : ∀ i, (U i)ᴴ * U i = 1)
    (P M : Matrix (Fin (T+1) × D') (Fin (T+1) × D') ℂ)
    (hP : P.IsHermitian) (hM : M.IsHermitian) (pP : PropagatingHistory U P)
    (pM : PropagatingHistory U M) (nP : P.trace = 1) (nM : M.trace = 1)
    (input : Matrix D' D' ℂ) (init : (clockBlock P 0 0 * input).trace = 0) :
    let B := binaryClockSplice sel P M
    B.trace = 1 ∧ (B * clockObservable 0 0 input).trace = 0 ∧
      (B * propagationHamiltonian U).trace = 0 ∧ ∀ t u, sel t = true → sel u = true →
      clockBlock B t u = clockBlock M t u := by
  dsimp only
  have mass := equal_clockMass unit hP hM pP pM (nM.trans nP.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← nP, block_trace, block_trace P]
    apply sum_congr rfl
    intro t _
    rw [binary_block]
    cases sel t <;> simp [mass]
  · simpa [trace_observable, binary_block, start] using init
  · rw [propagationHamiltonian, Matrix.mul_sum, Matrix.trace_sum]
    apply sum_eq_zero
    intro i _
    obtain ⟨hp, hp'⟩ := edge_moments unit hP pP i
    obtain ⟨hm, hm'⟩ := edge_moments unit hM pM i
    simp only [propagationEdge, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, trace_observable,
      Matrix.mul_one, binary_block, smul_eq_mul]
    cases sel i.castSucc <;> cases sel i.succ <;> simp [hm, hm', hp, hp', mass]
  · intro t u ht hu
    simp [binary_block, ht, hu]

open scoped ComplexOrder in
/-- The majority-selector splice is normalized, has zero input and propagation energy,
agrees with the fake history throughout the final block, and is positive on every
weight-bounded local square. -/
theorem binaryClock_splice_positive_on_localSquares {T ℓ n k : ℕ} {L : Type*} [Fintype L]
    (clock : Fin (T+1) → Fin (4*k+1+ℓ) → Bool) (c : Fin (T+1)) (stop : ℕ)
    (initial : clock 0 ∘ Fin.castAdd ℓ = fun _ => false)
    (U : Fin T → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (P M : Matrix (Fin (T+1) × (Fin n → Bool)) (Fin (T+1) × (Fin n→Bool)) ℂ)
    (hP : P.PosSemidef) (hM : M.PosSemidef) (pP : PropagatingHistory U P)
    (pM : PropagatingHistory U M) (idle : ∀ i : Fin T, c.val ≤ i.val → i.val < stop → U i = 1)
    (plateau : ∀ t, (clock t ∘ Fin.castAdd ℓ ≠ fun _ => false) →
      (clock t ∘ Fin.castAdd ℓ ≠ fun _ => true) → c ≤ t ∧ t.val ≤ stop)
    (hmarg : EqualLocalMarginals (2*k) (clockBlock M c c) (clockBlock P c c))
    (unit : ∀ i, (U i)ᴴ * U i = 1) (nP : P.trace = 1) (nM : M.trace = 1)
    (input : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (init : (clockBlock P 0 0 * input).trace = 0)
    (a : L → ℂ) (W : L → LocalTensorWord (4*k+1+ℓ) n k) :
    let sel := fun t => isFakeHigh k (clock t ∘ Fin.castAdd ℓ)
    let B := binaryClockSplice sel P M
    let F := binaryLocalWordSum clock a W
    B.trace = 1 ∧ (B * clockObservable 0 0 input).trace = 0 ∧
      (B * propagationHamiltonian U).trace = 0 ∧
      (∀ t u, (clock t ∘ Fin.castAdd ℓ = fun _ => true) → (clock u ∘ Fin.castAdd ℓ = fun _ => true) →
        clockBlock B t u = clockBlock M t u) ∧ 0 ≤ (B * Fᴴ * F).trace.re := by
  let sel := fun t => isFakeHigh k (clock t ∘ Fin.castAdd ℓ)
  have start : sel 0 = false := by
    change isFakeHigh k (clock 0 ∘ Fin.castAdd ℓ) = false
    rw [initial]
    simp [isFakeHigh]
  obtain ⟨tr, inp, prop, out⟩ := binaryClock_splice_energy_and_output sel start U unit P M
    hP.isHermitian hM.isHermitian pP pM nP nM input init
  refine ⟨tr, inp, prop, ?_, binary_local_square clock c stop U P M hP hM pP pM idle plateau hmarg a W⟩
  intro t u ht hu
  have final (j : Fin (T+1)) (hj : clock j ∘ Fin.castAdd ℓ = fun _ => true) : sel j = true := by
    change isFakeHigh k (clock j ∘ Fin.castAdd ℓ) = true
    rw [hj]
    simp [isFakeHigh]
    omega
  exact out t u (final t ht) (final u hu)

/-! ## Transport along a moment-matrix path -/

/-- A positive sesquilinear moment form transports the square root of an endpoint
mass with loss at most the square root of path length times total edge energy.
Only subtraction in each argument, Hermitian symmetry and Cauchy–Schwarz are needed. -/
theorem gateProduct_sdp_transport_ineq {E : Type*} [AddGroup E] (L : E → E → ℂ)
    (subL : ∀ x y z, L (x - y) z = L x z - L y z)
    (herm : ∀ x y, L y x = star (L x y)) (pos : ∀ x, 0 ≤ (L x x).re)
    (cs : ∀ x y, ‖L x y‖ ^ 2 ≤ (L x x).re * (L y y).re)
    {T : ℕ} (r : Fin (T + 1) → E) {ε : ℝ}
    (energy : ∑ i : Fin T, (L (r i.succ - r i.castSucc) (r i.succ - r i.castSucc)).re ≤ 2 * ε) :
    |Real.sqrt (L (r (Fin.last T)) (r (Fin.last T))).re - Real.sqrt (L (r 0) (r 0)).re| ≤
      Real.sqrt (2 * (T : ℝ) * ε) := by
  let q (x : E) := Real.sqrt (L x x).re
  have step (x y : E) : |q x - q y| ≤ q (x-y) := by
    have subR (a b c : E) : L a (b - c) = L a b - L a c := by
      rw [herm (b-c), subL, star_sub, ← herm b a, ← herm c a]
    have hcross := (Complex.re_le_norm (L x y)).trans (Real.le_sqrt_of_sq_le (cs x y))
    rw [Real.sqrt_mul (pos x)] at hcross
    have he : (L (x-y) (x-y)).re = (L x x).re - (L x y).re - ((L x y).re - (L y y).re) := by
      rw [subL, subR, subR, herm x y]
      simp
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, he]
    dsimp [q]
    nlinarith [Real.sq_sqrt (pos x), Real.sq_sqrt (pos y)]
  let δ (i : Fin T) := q (r i.succ - r i.castSucc)
  have tel : ∑ i : Fin T, (q (r i.succ) - q (r i.castSucc)) = q (r (Fin.last T)) - q (r 0) := by
    rw [sum_sub_distrib]
    have ht := (Fin.sum_univ_succ (fun i => q (r i))).symm.trans
      (Fin.sum_univ_castSucc (fun i => q (r i)))
    linarith
  have h1 : |q (r (Fin.last T)) - q (r 0)| ≤ ∑ i, δ i := by
    rw [← tel]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => step _ _)
  apply h1.trans (Real.le_sqrt_of_sq_le ?_)
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin T => (1 : ℝ)) δ
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  have hδ (i : Fin T) : δ i ^ 2 = (L (r i.succ - r i.castSucc) (r i.succ - r i.castSucc)).re :=
    Real.sq_sqrt (pos _)
  simp_rw [hδ] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left energy (Nat.cast_nonneg T)).trans_eq (by ring))

/-! ## Dedekind differences -/

/-- The residue of the integral Dedekind sum `12 N s(w,N)`. -/
def D {N : ℕ} (w : (ZMod N)ˣ) : ZMod N := ↑w + ↑w⁻¹

private theorem dedekind_factor {N : ℕ} (u v : (ZMod N)ˣ) :
    ((u*v : (ZMod N)ˣ) : ZMod N) * (D u - D v) =
      ((u : ZMod N) - v) * ((u : ZMod N) * v - 1) := by
  simp only [Units.val_mul, D]
  have hu : (u : ZMod N) * ↑u⁻¹ = 1 := by simp
  have hv : (v : ZMod N) * ↑v⁻¹ = 1 := by simp
  linear_combination (v : ZMod N) * hu - (u : ZMod N) * hv

/-- Multiplication by the unit `uv` preserves the gcd and factors the difference. -/
theorem dedekind_diff_gcd_eq {N : ℕ} (u v : (ZMod N)ˣ) :
    (D u - D v).val.gcd N = (((u : ZMod N) - v) * ((u : ZMod N) * v - 1)).val.gcd N := by
  rw [← dedekind_factor, ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm N,
    (ZMod.val_coe_unit_coprime (u*v)).gcd_mul_left_cancel]

/-- Each prime divisor of a power difference of Dedekind residues witnesses a local
order dividing the difference or the sum of the exponents. -/
theorem dedekind_pow_diff_prime_dvd {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hpN : p ∣ N)
    (a : (ZMod N)ˣ) {x y : ℕ} (hxy : y ≤ x) (hd : p ∣ (D (a^x) - D (a^y)).val) :
    let b := Units.map (ZMod.castHom hpN (ZMod p)).toMonoidHom a
    orderOf b ∣ x - y ∨ orderOf b ∣ x + y := by
  let : NeZero N := ⟨hN.ne'⟩
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom hpN (ZMod p)
  let b := Units.map f.toMonoidHom a
  change orderOf b ∣ x - y ∨ orderOf b ∣ x + y
  have zero : f (D (a^x) - D (a^y)) = 0 := by
    rw [← ZMod.natCast_zmod_val (D (a^x) - D (a^y)), map_natCast]
    exact (ZMod.natCast_eq_zero_iff ..).mpr hd
  have he := congrArg f (dedekind_factor (a^x) (a^y))
  rw [map_mul, zero, mul_zero, map_mul, map_sub, map_sub, map_mul, map_one] at he
  simp only [Units.val_pow_eq_pow_val, map_pow] at he
  rcases mul_eq_zero.mp he.symm with h | h
  · left
    apply orderOf_dvd_iff_pow_eq_one.mpr
    have hh : b ^ x = b ^ y := Units.ext (sub_eq_zero.mp h)
    apply mul_right_cancel (b := b^y)
    simpa [← pow_add, Nat.sub_add_cancel hxy] using hh
  · right
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply Units.ext
    simpa [b, pow_add] using sub_eq_zero.mp h

/-- Two distinct exponents in a window cannot reveal a prime whose local order
exceeds twice the window length. -/
theorem dedekind_short_window {N p W x y : ℕ} (hN : 0 < N) (hp : p.Prime) (hpN : p ∣ N)
    (a : (ZMod N)ˣ) (hy : y < x) (hx : x ≤ W)
    (hlong : 2*W < orderOf (Units.map (ZMod.castHom hpN (ZMod p)).toMonoidHom a)) :
    ¬ p ∣ (D (a^x) - D (a^y)).val := by
  intro hd
  rcases dedekind_pow_diff_prime_dvd hN hp hpN a hy.le hd with h | h
  · have := Nat.le_of_dvd (show 0 < x-y by omega) h
    omega
  · have := Nat.le_of_dvd (show 0 < x+y by omega) h
    omega

#print axioms binarySidon_flat_card_sq_le
#print axioms binarySidon_stabilizer_overlap_le
#print axioms extent_lower_bound_of_fidelity
#print axioms gn_binarySidon_fidelity_exact_attained
#print axioms planeState_modulus
#print axioms binarySidon_extent_lower
#print axioms gn_binarySidon_extent_upper
#print axioms lineState_normalized
#print axioms binarySidon_pauli_fourth_moment
#print axioms shor_collision_pair_count
#print axioms shor_complex_path_abs_mass
#print axioms shor_complex_path_sign_cost
#print axioms shor_real_path_negativity_bounds
#print axioms sign_quenched_tv_lower
#print axioms realign_fourth_moment_local
#print axioms qft4_realign_fourth_moment
#print axioms permMatrix_realign_fourth_moment
#print axioms qft4_not_locally_nonnegative
#print axioms nonnegative_unitary_eq_permMatrix
#print axioms qft4_no_entrywise_nonnegative_basis
#print axioms binaryClock_hamming_separation
#print axioms binaryClock_mixed_sources
#print axioms binaryClockSplice_eq_projected_difference
#print axioms binaryClock_splice_energy_and_output
#print axioms binaryClock_splice_positive_on_localSquares
#print axioms gateProduct_sdp_transport_ineq
#print axioms dedekind_diff_gcd_eq
#print axioms dedekind_pow_diff_prime_dvd
#print axioms dedekind_short_window

end ShorResearch.ApproximateDequantBarriers
