import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Cast

/-!
# Dyadic factoring networks and energy barriers for factoring

The dyadic slice bounds control the operand widths and the folded wire count.
The separated-equality checks and cut bounds account for internal wires.
For the squared product residual, signed bit steps give explicit energy increments.
The final estimates bound stationary hitting and the success of swap-symmetric sampling.
-/

namespace ShorResearch

/-! ## Dyadic slices and the folded wire schedule -/

theorem dyadic_factor_cofactor_bounds {a b n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (alo : 2 ^ (k - 1) ≤ a) (ahi : a < 2 ^ k)
    (lo : 2 ^ (n - 1) ≤ a * b) (hi : a * b < 2 ^ n) :
    2 ^ (n - 1) < 2 ^ k * b ∧ b < 2 ^ (n - k + 1) ∧ a * b < 2 ^ (n + 1) := by
  have hb : 0 < b := by
    by_contra! h
    have : b = 0 := by omega
    simp [this] at lo
  refine ⟨lo.trans_lt (Nat.mul_lt_mul_of_pos_right ahi hb), ?_, ?_⟩
  · by_contra! h
    have bound := Nat.mul_le_mul alo h
    rw [← pow_add, show k - 1 + (n - k + 1) = n by omega] at bound
    omega
  · exact hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem dyadic_cofactor_strict_lower {a b n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (alo : 2 ^ (k - 1) ≤ a) (ahi : a < 2 ^ k)
    (lo : 2 ^ (n - 1) ≤ a * b) (hi : a * b < 2 ^ n) : 2 ^ (n - k - 1) < b := by
  have strict := (dyadic_factor_cofactor_bounds hk hkn.le alo ahi lo hi).1
  by_contra! h
  have bound := Nat.mul_le_mul_left (2 ^ k) h
  rw [← pow_add, show k + (n - k - 1) = n - 1 by omega] at bound
  omega

theorem dyadic_slice_product_cap {a b n k : ℕ} (hk : k ≤ n)
    (ha : a < 2 ^ k) (hb : b < 2 ^ (n - k + 1)) : a * b < 2 ^ (n + 1) := by
  have bound := Nat.mul_lt_mul_of_lt_of_lt ha hb
  rwa [← pow_add, show k + (n - k + 1) = n + 1 by omega] at bound

theorem dyadic_interface_port_count {n k : ℕ} (hk : 1 ≤ k) (hle : k ≤ n) :
    (k - 1) + (n - k + 1) = n := by omega

theorem dyadic_factoring_sub_three_n {n u p : ℕ} (hu : 2 ≤ u) (hp : u = 2 ^ p)
    (hs : 32 * u ^ 5 ≤ n) :
    n + 2 * u * (u - 1) * ((n + u ^ 2) / u ^ 2 + 2 + u * (p + 1)) < 3 * n := by
  let F := (n + u ^ 2) / u ^ 2 + 2 + u * (p + 1)
  have hpos : 0 < u ^ 2 := by positivity
  have hp' : p + 1 ≤ u := by rw [hp]; exact Nat.lt_two_pow_self
  have upper : u ^ 2 * F ≤ n + 3 * u ^ 2 + u ^ 4 := by
    have hdiv := Nat.div_mul_le_self (n + u ^ 2) (u ^ 2)
    have hbits := Nat.mul_le_mul_left (u ^ 2 * u) hp'
    dsimp [F]
    nlinarith only [hdiv, hbits]
  have lower : n ≤ u ^ 2 * F := by
    have hmod := Nat.mod_lt (n + u ^ 2) hpos
    have hdiv := Nat.mod_add_div (n + u ^ 2) (u ^ 2)
    dsimp [F]
    nlinarith only [hmod, hdiv, Nat.zero_le (u ^ 2 * (u * (p + 1)))]
  have saving : 32 * u ^ 4 ≤ u * F := by
    have bound : u * (32 * u ^ 4) ≤ u * (u * F) := by nlinarith only [hs, lower]
    exact Nat.le_of_mul_le_mul_left bound (by omega)
  have powers : u ^ 2 ≤ u ^ 4 := by
    have h : 1 ≤ u ^ 2 := hpos
    nlinarith only [Nat.mul_le_mul_left (u ^ 2) h]
  have pred : u - 1 + 1 = u := by omega
  have split := congrArg (fun z : ℕ => u * z * F) pred
  change n + 2 * u * (u - 1) * F < 3 * n
  nlinarith only [upper, saving, powers, split, hpos]

/-! ## Nonlinear equality checks and cut capacity -/

/-- The first witness selects one data bit using the selector bit. -/
def switchDataBit (a b t : Bool) : Bool := if t then b else a

/-- The second witness selects the other data bit and complements it when the selector is set. -/
def switchCheckBit (a b t : Bool) : Bool := xor (if t then a else b) t

theorem nonlinear_three_pair_two_bit_switch : ∀ a b t A B T i j : Bool,
    (i = switchDataBit a b t ∧ i = switchDataBit A B T ∧
      j = switchCheckBit a b T ∧ j = switchCheckBit A B t) ↔
    (a = A ∧ b = B ∧ t = T ∧ i = switchDataBit a b t ∧ j = switchCheckBit a b t) := by
  decide

theorem four_vertex_dot_product_equality (d : ℕ) (x y X Y : Fin d → ℤ)
    (hs : ∀ i, x i + y i = X i + Y i)
    (hd : (∑ i, x i * y i) + (∑ i, X i * Y i) - (∑ i, x i * Y i) - (∑ i, X i * y i) = 0) :
    x = X ∧ y = Y := by
  have term (i : Fin d) :
      x i * y i + X i * Y i - x i * Y i - X i * y i = -((x i - X i) ^ 2) := by
    rw [show Y i = x i + y i - X i by linarith [hs i]]
    ring
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at hd
  simp_rw [term] at hd
  rw [Finset.sum_neg_distrib, neg_eq_zero] at hd
  have hx : x = X := by
    funext i
    exact sub_eq_zero.mp ((Finset.sum_sq_eq_zero_iff _ _).mp hd i (Finset.mem_univ i))
  exact ⟨hx, funext fun i => by simpa only [hx, add_right_inj] using hs i⟩

theorem complete_graph_cut_capacity_obstruction (m a : ℕ) (hm : 2 ≤ m) (ha : a ≤ 2 * m) :
    ((a : ℤ) - 1) * ((2 * m : ℤ) - a - 1) ≤ ((m : ℤ) - 1) ^ 2 ∧
    4 * Nat.choose a 2 * Nat.choose (2 * m - a) 2 ≤ a * (2 * m - a) * (m - 1) ^ 2 := by
  have balanced : ((a : ℤ) - 1) * ((2 * m : ℤ) - a - 1) ≤ ((m : ℤ) - 1) ^ 2 := by
    nlinarith only [sq_nonneg ((a : ℤ) - m)]
  refine ⟨balanced, ?_⟩
  -- Cast before expanding the binomial coefficients, so empty sides use the same identity.
  have side : ((2 * m - a : ℕ) : ℚ) = 2 * m - a := by
    rw [Nat.cast_sub ha, Nat.cast_mul, Nat.cast_ofNat]
  have pred : ((m - 1 : ℕ) : ℚ) = m - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have bound : ((a : ℚ) - 1) * ((2 * m : ℚ) - a - 1) ≤ ((m : ℚ) - 1) ^ 2 := by
    exact_mod_cast balanced
  suffices h : 4 * (a.choose 2 : ℚ) * ((2 * m - a).choose 2 : ℚ) ≤
      (a : ℚ) * ((2 * m - a : ℕ) : ℚ) * ((m - 1 : ℕ) : ℚ) ^ 2 by exact_mod_cast h
  rw [Nat.cast_choose_two, Nat.cast_choose_two, side, pred]
  have sides : 0 ≤ (a : ℚ) * (2 * m - a) := by rw [← side]; positivity
  nlinarith only [mul_le_mul_of_nonneg_left bound sides]

theorem balanced_cut_finite_slack {I g : ℕ} (hi : 2 ≤ I)
    (h : (2 * I - 2) * g ≤ 4 * (2 * I - 3) * I) : g + 3 ≤ 4 * I := by
  by_contra! hh
  have h₁ : 2 * I - 2 + 2 = 2 * I := by omega
  have h₂ : 2 * I - 3 + 3 = 2 * I := by omega
  have p : 4 * I ≤ g + 2 := by omega
  have bound := Nat.mul_le_mul_left (2 * I - 2) p
  have left := congrArg (fun v : ℕ => v * I) h₁
  have right := congrArg (fun v : ℕ => v * I) h₂
  nlinarith only [h, h₁, h₂, bound, left, right]

theorem unrestricted_mult_cut_plus_four {m W I D g : ℕ} (hw : W = 4 * m + I)
    (hs : m < g + D) (hc : g + 3 ≤ 4 * I) : 17 * m + 4 ≤ 4 * W + D := by omega

theorem local_target_factoring_cut_plus_four {n s D : ℕ}
    (h : 17 * n + 4 ≤ 4 * (s + 2 * n) + D) : 9 * n + 4 ≤ 4 * s + D := by omega

/-! ## Squared-residual energy under signed bit steps -/

/-- The signed change in an integer operand when one binary digit flips. -/
def SignedBitStep (d : ℤ) : Prop :=
  ∃ (j : ℕ) (s : ℤ), (s = 1 ∨ s = -1) ∧ d = s * 2 ^ j

private theorem bit_step_abs_ge_one {d : ℤ} (hd : SignedBitStep d) : 1 ≤ |d| := by
  obtain ⟨j, s, hs, rfl⟩ := hd
  have hpow : (0 : ℤ) < 2 ^ j := by positivity
  rcases hs with rfl | rfl <;> simp [abs_of_pos hpow] <;> omega

private theorem residual_energy_change (r d : ℤ) :
    |d| * (|d| - 2 * |r|) ≤ (r + d) ^ 2 - r ^ 2 := by
  have h := neg_abs_le (r * d)
  rw [abs_mul] at h
  nlinarith [sq_abs d]

private theorem bit_step_product_jump {a d : ℤ} (ha : 0 ≤ a) (hd : SignedBitStep d) :
    a ≤ |a * d| := by
  rw [abs_mul, abs_of_nonneg ha]
  simpa using mul_le_mul_of_nonneg_left (bit_step_abs_ge_one hd) ha

theorem qubo_strict_one_bit_local_min (N x y : ℕ) (hx : 0 < x) (hxy : x ≤ y)
    (hr : 2 * |(x : ℤ) * y - N| < (x : ℤ)) {d : ℤ} (hd : SignedBitStep d) :
    ((x : ℤ) * ((y : ℤ) + d) - N) ^ 2 > ((x : ℤ) * y - N) ^ 2 ∧
    (((x : ℤ) + d) * y - N) ^ 2 > ((x : ℤ) * y - N) ^ 2 := by
  have hh : (x : ℤ) ≤ y := by exact_mod_cast hxy
  have aux (a : ℤ) (ha : (x : ℤ) ≤ a) :
      0 < ((x : ℤ) * y - N + a * d) ^ 2 - ((x : ℤ) * y - N) ^ 2 := by
    have hj := bit_step_product_jump (by omega : 0 ≤ a) hd
    have h := residual_energy_change ((x : ℤ) * y - N) (a * d)
    have hp : 0 < |a * d| := (Int.natCast_pos.mpr hx).trans_le (ha.trans hj)
    have hq : 0 < |a * d| - 2 * |(x : ℤ) * y - N| := by omega
    linarith [mul_pos hp hq]
  constructor
  · nlinarith only [aux x (le_refl _)]
  · nlinarith only [aux y hh]

theorem qubo_true_factor_boundary_energy {p q d : ℤ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hd : SignedBitStep d) :
    p ^ 2 ≤ (p * (q + d) - p * q) ^ 2 ∧ p ^ 2 ≤ ((p + d) * q - p * q) ^ 2 := by
  have aux (a : ℤ) (h : p ≤ a) : p ^ 2 ≤ (a * d) ^ 2 := by
    rw [← sq_abs (a * d)]
    exact pow_le_pow_left₀ hp (h.trans (bit_step_product_jump (hp.trans h) hd)) 2
  constructor
  · nlinarith only [aux p (le_refl _)]
  · nlinarith only [aux q hpq]

theorem qubo_rounded_hyperbola_energy_lt_half {p q x r : ℤ} (hp : 0 < p) (hq : q < 2 * p)
    (hx : x ^ 2 < p * q) (hr : 2 * |r| ≤ x) : 2 * r ^ 2 < p ^ 2 := by
  have habs := abs_nonneg r
  nlinarith [sq_abs r, mul_nonneg (sub_nonneg.mpr hr) (by omega : 0 ≤ x + 2 * |r|),
    mul_pos hp (sub_pos.mpr hq)]

theorem qubo_deep_fake_escape_jump {p q x y d : ℤ} (hp : 0 < p) (hq : p < q)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y < 2 * x) (hr : 4 * |x * y - p * q| ≤ p)
    (hd : SignedBitStep d) :
    5 * p ^ 2 ≤ 64 * ((x * (y + d) - p * q) ^ 2 - (x * y - p * q) ^ 2) ∧
    5 * p ^ 2 ≤ 64 * (((x + d) * y - p * q) ^ 2 - (x * y - p * q) ^ 2) := by
  let r := x * y - p * q
  have hb : 4 * |r| ≤ p := hr
  have ht : p ^ 2 ≤ x * y := by
    have h := neg_abs_le r
    dsimp [r] at h hb
    nlinarith [mul_nonneg hp.le (by omega : 0 ≤ q - p - 1)]
  have hs : 5 * p ≤ 8 * x := by
    by_contra! h
    nlinarith [mul_pos (by omega : 0 < 5 * p - 8 * x) (by omega : 0 < 5 * p + 8 * x),
      mul_pos hx (sub_pos.mpr hy)]
  have aux (a : ℤ) (ha : x ≤ a) : 5 * p ^ 2 ≤ 64 * ((r + a * d) ^ 2 - r ^ 2) := by
    have hj := bit_step_product_jump (hx.le.trans ha) hd
    have h := residual_energy_change r (a * d)
    have u : 0 ≤ 8 * |a * d| - 5 * p := by omega
    have v : 0 ≤ 8 * (|a * d| - 2 * |r|) - p := by omega
    nlinarith [mul_nonneg u v, mul_nonneg hp.le u, mul_nonneg hp.le v]
  dsimp [r] at aux
  constructor
  · nlinarith only [aux x (le_refl _)]
  · nlinarith only [aux y hxy]

/-! ## Gibbs bounds, monotone landscapes, and swap symmetry -/

theorem qubo_all_temp_gibbs_mixing_balance {K A D b m F C : ℝ} (hK : 0 < K) (hA : 0 ≤ A)
    (hD : 0 < D) (hC : 2 ≤ C) (hm : K / 2 * Real.exp (-b * A) ≤ m)
    (hf : Real.exp (b * D) / C ≤ F) :
    Real.exp (Real.log K * D / (A + D)) / C ≤ max m F := by
  let t := Real.log K / (A + D)
  have h : 0 < A + D := by linarith
  have he : Real.log K - t * A = t * D := by dsimp [t]; field_simp; ring
  have ht : Real.log K * D / (A + D) = t * D := by dsimp [t]; ring
  rw [ht]
  by_cases hb : b ≤ t
  · apply le_trans _ (le_max_left _ _)
    apply le_trans _ hm
    rw [← he, Real.exp_sub, Real.exp_log hK, neg_mul, Real.exp_neg, div_div]
    have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hA)
    calc
      _ ≤ K / (Real.exp (b * A) * 2) := div_le_div_of_nonneg_left hK.le
        (by positivity) (mul_le_mul hx hC (by norm_num) (Real.exp_pos _).le)
      _ = _ := by ring
  · apply le_trans _ (le_max_right _ _)
    apply le_trans _ hf
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_not_ge hb) hD.le)) (by linarith)

theorem qubo_stationary_hitting_all_temp (K D f b A β : ℝ) (hK : 0 < K) (hD : 0 < D)
    (hβ : 0 ≤ β) (hA : 0 ≤ A) (hb : 2 * A ≤ b) (hf : K * Real.exp (-β * A) ≤ f) :
    min (K / (8 * D)) (K ^ 2 / (16 * D)) ≤ f ^ 2 * Real.exp (β * b) / (4 * D * (2 + f)) := by
  have hfpos := (mul_pos hK (Real.exp_pos _)).trans_le hf
  have mass : K ≤ f * Real.exp (β * A) := calc
    K = K * Real.exp (-β * A) * Real.exp (β * A) := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
  by_cases small : f ≤ 2
  · apply (min_le_right _ _).trans
    apply (le_div_iff₀ (by positivity)).mpr
    have weight : Real.exp (β * A) ^ 2 ≤ Real.exp (β * b) := by
      rw [sq, ← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hb hβ]
    calc
      _ = K ^ 2 * (2 + f) / 4 := by field_simp; ring
      _ ≤ K ^ 2 := by nlinarith only [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr small)]
      _ ≤ (f * Real.exp (β * A)) ^ 2 := pow_le_pow_left₀ hK.le mass 2
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left weight (sq_nonneg f)
  · apply (min_le_left _ _).trans
    apply (le_div_iff₀ (by positivity)).mpr
    have weight : Real.exp (β * A) ≤ Real.exp (β * b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hβ)
    calc
      _ = K * (2 + f) / 2 := by field_simp; ring
      _ ≤ f * K := by nlinarith only [mul_nonneg hK.le (by linarith : 0 ≤ f - 2)]
      _ ≤ f * (f * Real.exp (β * A)) := mul_le_mul_of_nonneg_left mass hfpos.le
      _ = f ^ 2 * Real.exp (β * A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left weight (sq_nonneg f)

theorem monotone_landscape_local_min_iff {α : Type*} (adj : α → α → Prop) (E : α → ℝ)
    (f : ℝ → ℝ) (hf : StrictMono f) (z : α) :
    (∀ w, adj z w → f (E z) < f (E w)) ↔ (∀ w, adj z w → E z < E w) :=
  ⟨fun h w hw => hf.lt_iff_lt.mp (h w hw), fun h w hw => hf (h w hw)⟩

theorem swap_symmetric_qaoa_success_cap (m : ℕ) (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    2 * min (∏ i, a i) (∏ i, (1 - a i)) ≤ 2 * (1 / 2 : ℝ) ^ m := by
  let p := ∏ i, a i
  let q := ∏ i, (1 - a i)
  have hp : 0 ≤ p := Finset.prod_nonneg fun i _ => (ha i).1
  have hq : 0 ≤ q := Finset.prod_nonneg fun i _ => sub_nonneg.mpr (ha i).2
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    min p q ^ 2 ≤ p * q := by
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hp hq) hp
    _ = ∏ i, (a i * (1 - a i)) := (Finset.prod_mul_distrib ..).symm
    _ ≤ ∏ _ : Fin m, (1 / 2 : ℝ) ^ 2 := by
      apply Finset.prod_le_prod₀ (fun i _ => mul_nonneg (ha i).1 (sub_nonneg.mpr (ha i).2))
      intro i _
      nlinarith only [sq_nonneg (a i - 1 / 2)]
    _ = ((1 / 2 : ℝ) ^ m) ^ 2 := by simp [← pow_mul, Nat.mul_comm]

end ShorResearch
