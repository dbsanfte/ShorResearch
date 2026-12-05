import ShorResearch.SignedShellOperator
import ShorResearch.SimultaneousAndSharpCeiling
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Run autocorrelation and Dirichlet shell estimates

Circular distances use the canonical natural representative. Frequencies in
Dirichlet sums are measured in cycles per sample.
-/

namespace ShorResearch.RunAutocorrelationAndDirichletShell

open Finset ScatteredReadout ReadoutPhaseTransition SingleWalshReadout SignedShellOperator

/-- Distance from an integer to the nearest multiple of the modulus. -/
def circDist (M t : ℕ) : ℕ := min (t % M) (M - t % M)

private theorem complement_floor {b r : ℕ} (hb : 2 ≤ b) (hr : r * (b+1) = b^3+1)
    {j : ℕ} (hj : 0 < j) (hjr : j < r) :
    b^4*j/r/b^3 + b^4*j/r%b = b-1 := by
  have hpos : 0 < r := by omega
  let t := b*j/r
  let u := b*j%r
  have hu : u < r := Nat.mod_lt _ hpos
  have hdecomp : u + r*t = b*j := Nat.mod_add_div ..
  have hcop : r.Coprime b := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_one_of_dvd_one
    have h₁ : r.gcd b ∣ r*(b+1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    have h₂ : r.gcd b ∣ b^3 := dvd_pow (Nat.gcd_dvd_right ..) (by decide : 3 ≠ 0)
    rw [hr] at h₁
    exact (Nat.dvd_add_right h₂).mp h₁
  have hup : 0 < u := by
    by_contra! h
    have hd : r ∣ b*j := Nat.dvd_of_mod_eq_zero (by change u = 0; omega)
    exact (Nat.not_dvd_of_pos_of_lt hj hjr) ((hcop.dvd_mul_left).mp hd)
  have ht : t < b := (Nat.div_lt_iff_lt_mul hpos).mpr
    (Nat.mul_lt_mul_of_pos_left hjr (by omega))
  have htop : b^4*j/r/b^3 = t := by
    rw [Nat.div_div_eq_div_mul, mul_comm r, ← Nat.div_div_eq_div_mul,
      show b^4*j = (b*j)*b^3 by ring, Nat.mul_div_cancel _ (by positivity : 0 < b^3)]
  let q := b*((b+1)*j-1)+(b-1-t)
  have hprod : 0 < (b+1)*j := Nat.mul_pos (by omega) hj
  have eqn : b^4*j = q*r+(r-u) := by
    have h₁ := Nat.sub_add_cancel (by omega : 1 ≤ (b+1)*j)
    have h₂ := Nat.sub_add_cancel (by omega : t ≤ b-1)
    have h₃ := Nat.sub_add_cancel (by omega : 1 ≤ b)
    have h₄ := Nat.sub_add_cancel hu.le
    dsimp only [q]
    zify at hr hdecomp h₁ h₂ h₃ h₄ ⊢
    linear_combination -(b:ℤ)*j*hr - (b:ℤ)*r*h₁ - (r:ℤ)*h₂ - (r:ℤ)*h₃ - h₄ + hdecomp
  rw [htop, eqn, mul_comm q r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : r-u < r),
    Nat.add_zero]
  simp only [q, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ((Nat.sub_le (b-1) t).trans_lt (Nat.sub_lt (by omega) (by decide)))]
  omega

/-- The antiperiod family attains separation `b - 1` and complementary
outer base-`b` digits at every nonzero peak. -/
theorem antiperiod_floor_blocks_complement {w : ℕ} (hw : 2 ≤ w) :
    let b := 2^w
    let r := b^2-b+1
    r ∈ oddOrders (2*w) ∧ r*(b+1) = b^3+1 ∧
      (∀ a, 1 ≤ a → a < b-1 → b-1 ≤ circDist (b^2) (a*r)) ∧
      ∀ j, 0 < j → j < r → b^4*j/r/b^3 + b^4*j/r%b = b-1 := by
  intro b r
  have hb : 4 ≤ b := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
  have hsq : b ≤ b^2 := by nlinarith
  have he : r+b = b^2+1 := by dsimp only [r]; omega
  have half : 2^(2*w-1)*2 = b^2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*w), mul_comm 2 w, pow_mul]
  have hrb : r*(b+1) = b^3+1 := by
    zify at he ⊢
    linear_combination (b+1 : ℤ)*he
  refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, hrb, ?_, fun _ => complement_floor (by omega) hrb⟩
  · nlinarith
  · nlinarith
  · have hb₂ : 2 ∣ b := dvd_pow_self 2 (by omega : w ≠ 0)
    have hs₂ : 2 ∣ b^2 := dvd_pow hb₂ (by decide : 2 ≠ 0)
    rw [Nat.odd_iff]
    omega
  · intro a ha hlt
    let t := a*(b-1)
    have ht : b-1 ≤ t := Nat.le_mul_of_pos_left _ ha
    have ht' : t ≤ (b-1)*(b-1) := Nat.mul_le_mul_right _ hlt.le
    have hbm := Nat.sub_add_cancel (by omega : 1 ≤ b)
    have hm : t+(b-1) ≤ b^2 := by nlinarith
    have heq : a*r = (a-1)*b^2+(b^2-t) := by
      have haa := Nat.sub_add_cancel ha
      have htt := Nat.sub_add_cancel (by omega : t ≤ b^2)
      dsimp only [t] at htt
      zify at he haa htt hbm ⊢
      linear_combination (a:ℤ)*he - (b:ℤ)^2*haa - htt + (a:ℤ)*hbm
    rw [circDist, heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : b^2-t < b^2)]
    omega

private theorem short_fiber {M a B : ℕ} (hM : 0 < M) :
    ((range M).filter (fun t => a*t%M ∈ Icc 1 B)).card ≤ B := by
  let g := M.gcd a
  let q := M/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hM
  have hq : q*g = M := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  let y (t : ℕ) := a*t%M
  have hqp : 0 < q := Nat.pos_of_mul_pos_right (hq.trans_gt hM)
  have hd (t : ℕ) : g ∣ y t := (Nat.dvd_mod_iff (Nat.gcd_dvd_left ..)).mpr
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)
  have h := card_le_card_of_injOn (s := (range M).filter (fun t => y t ∈ Icc 1 B))
    (t := (range g) ×ˢ Icc 1 (B/g)) (fun t => (t/q, y t/g)) (by
      intro t ht
      obtain ⟨ht, hy⟩ := mem_filter.mp ht
      obtain ⟨hl,hu⟩ := mem_Icc.mp hy
      refine mem_product.mpr ⟨mem_range.mpr ?_, mem_Icc.mpr ⟨?_,Nat.div_le_div_right hu⟩⟩
      · exact (Nat.div_lt_iff_lt_mul hqp).mpr
          (by rw [mul_comm g, hq]; exact mem_range.mp ht)
      · apply (Nat.le_div_iff_mul_le hg).mpr
        simpa using Nat.le_of_dvd hl (hd t)) (by
      intro t _ t' _ he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change t/q = t'/q at h₁
      change y t/g = y t'/g at h₂
      have hy : y t = y t' := by
        rw [← Nat.div_mul_cancel (hd t), h₂, Nat.div_mul_cancel (hd t')]
      have hz := Nat.ModEq.cancel_left_div_gcd hM (show a*t ≡ a*t' [MOD M] from hy)
      change t%q = t'%q at hz
      calc
        t = t%q + q*(t/q) := (Nat.mod_add_div ..).symm
        _ = t'%q + q*(t'/q) := by rw [hz,h₁]
        _ = t' := Nat.mod_add_div ..)
  refine h.trans ?_
  simp only [card_product, card_range, Nat.card_Icc]
  simpa [mul_comm] using Nat.div_mul_le_self B g

private theorem short_one {n a B : ℕ} (ha : 0 < a) (ham : a < 2^(n-1)) :
    ((oddOrders n).filter (fun r => circDist (2^n) (a*r) ≤ B)).card ≤ B := by
  let M := 2^n
  have hM : 0 < M := Nat.two_pow_pos _
  have half : 2*2^(n-1) = M := by
    change _ = 2^n
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by by_contra! h; simp_all)]
  let f (r : ℕ) := if a*r%M ≤ B then r else M-r
  have bounds {r : ℕ} (hr : r ∈ oddOrders n) : 2^(n-1) < r ∧ r < M := by
    obtain ⟨hi,ho⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    rw [Nat.odd_iff] at ho
    omega
  apply (card_le_card_of_injOn (t := (range M).filter (fun t => a*t%M ∈ Icc 1 B)) f ?_ ?_).trans
    (short_fiber hM)
  · intro r hr
    obtain ⟨hr,hb⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := bounds hr
    have hc := (Nat.coprime_two_left.mpr (mem_filter.mp hr).2).pow_left n
    have hn : a*r%M ≠ 0 := fun h => (Nat.not_dvd_of_pos_of_lt ha (by omega : a < M))
      (hc.dvd_mul_right.mp (Nat.dvd_of_mod_eq_zero h))
    have hz : a*r%M < M := Nat.mod_lt _ hM
    change min (a*r%M) (M-a*r%M) ≤ B at hb
    dsimp only [f]
    split_ifs with h
    · exact mem_filter.mpr ⟨mem_range.mpr hu, mem_Icc.mpr ⟨by omega,h⟩⟩
    · have : NeZero M := ⟨hM.ne'⟩
      have : NeZero ((a*r:ℕ) : ZMod M) := ⟨fun he => hn (by
        simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val he)⟩
      have he : ((a*(M-r):ℕ) : ZMod M) = -((a*r:ℕ) : ZMod M) := by
        simp [Nat.cast_sub hu.le]
      have hy := congrArg ZMod.val he
      rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast, ZMod.val_natCast] at hy
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), mem_Icc.mpr ⟨by omega,by omega⟩⟩
  · intro x hx y hy he
    obtain ⟨_,_⟩ := bounds (mem_filter.mp hx).1
    obtain ⟨_,_⟩ := bounds (mem_filter.mp hy).1
    dsimp only [f] at he
    split_ifs at he <;> omega

open Classical in
/-- At most `A * B` odd window orders have a short multiple at circular
distance at most `B` from zero. -/
theorem oddWindow_shortRelation_card_le {n A B : ℕ} (hA : A < 2^(n-1)) :
    ((oddOrders n).filter (fun r => ∃ a ∈ Icc 1 A, circDist (2^n) (a*r) ≤ B)).card ≤ A*B := by
  classical
  let bad (a : ℕ) := (oddOrders n).filter (fun r => circDist (2^n) (a*r) ≤ B)
  refine (card_le_card (t := (Icc 1 A).biUnion bad) ?_).trans (card_biUnion_le.trans ?_)
  · intro r hr
    simp only [mem_filter] at hr
    obtain ⟨hr,a,ha,h⟩ := hr
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hr,h⟩⟩
  · simpa using sum_le_sum (s := Icc 1 A) (fun a ha =>
      short_one (B := B) (mem_Icc.mp ha).1 ((mem_Icc.mp ha).2.trans_lt hA))

private noncomputable def tone (z : ℝ) : ℂ := Complex.exp ((2*Real.pi*z : ℝ) * Complex.I)

private theorem dirichlet_geom (L : ℕ) (z : ℝ) :
    dirichletSum L z = ∑ i ∈ range L, tone z ^ i := by
  apply sum_congr rfl
  intro i _
  rw [tone, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private noncomputable def moment (p L : ℕ) (z : ℝ) : ℝ :=
  (L : ℝ)^p + 2 * ∑ i ∈ range L, ((L : ℝ)-i-1)^p * ((tone z)^(i+1)).re

/-- The squared triangular difference multiplicities of a free run, normalized
by the fourth power of its radix. Positive and negative offsets are paired. -/
noncomputable def runWeight (L : ℕ) (z : ℝ) : ℝ := moment 2 L z / (L : ℝ)^4

private theorem dirichlet_increment (L : ℕ) (z : ℝ) :
    ‖dirichletSum (L+1) z‖^2 = ‖dirichletSum L z‖^2 + 1 +
      2*∑ i ∈ range L, ((tone z)^(i+1)).re := by
  let w := tone z
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h₁ : dirichletSum (L+1) z = w * dirichletSum L z + 1 := by
    simp only [dirichlet_geom, sum_range_succ', mul_sum, w, ← pow_succ', pow_zero]
  rw [h₁, Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, norm_mul, hw, one_mul,
    map_one (starRingEnd ℂ), mul_one, Complex.normSq_one, dirichlet_geom, mul_sum, Complex.re_sum]
  simp only [w, ← pow_succ']

private theorem moment_one (L : ℕ) (z : ℝ) : moment 1 L z = ‖dirichletSum L z‖^2 := by
  induction L with
  | zero => simp [moment, dirichletSum]
  | succ L ih =>
    rw [dirichlet_increment, ← ih]
    simp only [moment, pow_one, sum_range_succ, Nat.cast_succ]
    have h := sum_congr (s₁ := range L) (s₂ := range L) rfl (fun i _ =>
      show ((L:ℝ)+1-i-1)*((tone z)^(i+1)).re =
        ((L:ℝ)-i-1)*((tone z)^(i+1)).re + ((tone z)^(i+1)).re by ring)
    rw [h, sum_add_distrib]
    ring

private theorem moment_two (L : ℕ) (z : ℝ) :
    moment 2 L z = 2 * ∑ j ∈ range L, ‖dirichletSum j z‖^2 + ‖dirichletSum L z‖^2 := by
  induction L with
  | zero => simp [moment, dirichletSum]
  | succ L ih =>
    rw [sum_range_succ]
    have h : moment 2 (L+1) z = moment 2 L z + moment 1 L z + moment 1 (L+1) z := by
      simp only [moment, pow_one, sum_range_succ, Nat.cast_succ]
      have he := sum_congr (s₁ := range L) (s₂ := range L) rfl (fun i _ =>
        show ((L:ℝ)+1-i-1)^2*((tone z)^(i+1)).re =
          ((L:ℝ)-i-1)^2*((tone z)^(i+1)).re + ((L:ℝ)-i-1)*((tone z)^(i+1)).re +
            ((L:ℝ)+1-i-1)*((tone z)^(i+1)).re by ring)
      rw [he, sum_add_distrib, sum_add_distrib]
      ring
    rw [h, ih, moment_one, moment_one]
    ring

/-- Positive Dirichlet-square expansion of the autocorrelation of one free run. -/
theorem runWeight_eq_dirichlet_sq (L : ℕ) (z : ℝ) :
    runWeight L z =
      (2 * ∑ j ∈ range L, ‖dirichletSum j z‖^2 + ‖dirichletSum L z‖^2) / (L:ℝ)^4 := by
  rw [runWeight, moment_two]

/-- The free-run autocorrelation is nonnegative at every real shift. -/
theorem runWeight_nonneg (L : ℕ) (z : ℝ) : 0 ≤ runWeight L z := by
  rw [runWeight_eq_dirichlet_sq]
  positivity

open private signed_sum lifts tent window square_grid from ShorResearch.SignedShellOperator

/-- Folded Dirichlet symbol of the signed triangular lifts on the valuation shell. -/
noncomputable def dirichletSymbol (n v r : ℕ) (g : ZMod (2^n) → ℂ)
    (χ : DirichletCharacter ℂ (2^(n-v))) : ℂ :=
  ∑ k ∈ (Ico 1 (2 * 2^(n-v))).filter (fun k => r*(2^v*k) < 2^(2*n)),
    let d := r*(2^v*k)
    let z := (d : ℝ)/(2 : ℝ)^(2*n)
    ((1-z : ℝ) : ℂ) * χ (k : ZMod (2^(n-v))) *
      (lowBeta n g z +
       χ (-1) * lowBeta n g (((2^(2*n)-d : ℕ) : ℝ)/(2 : ℝ)^(2*n)))

private noncomputable def shellTest (n v : ℕ) (χ : DirichletCharacter ℂ (2^(n-v))) (d : ℕ) : ℂ :=
  if (d : ZMod (2^n)) ∈ shellIndices n v then χ ((d : ZMod (2^n)).val / 2^v : ℕ) else 0

private theorem shellTest_multiple {n v : ℕ} (hv : v < n)
    (χ : DirichletCharacter ℂ (2^(n-v))) (k : ℕ) :
    shellTest n v χ (2^v*k) = χ (k : ZMod (2^(n-v))) := by
  let s := 2^v
  let q := 2^(n-v)
  have hs : 0 < s := Nat.two_pow_pos _
  have hM : 2^n = s*q := by dsimp [s,q]; rw [← pow_add, Nat.add_sub_of_le hv.le]
  have hd : 2^(v+1) ∣ 2^n := pow_dvd_pow _ hv
  have he : ((s*k:ℕ) : ZMod (2^n)) ∈ shellIndices n v ↔ k%2 = 1 := by
    simp only [shellIndices, mem_filter, mem_univ, true_and, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ hd]
    rw [pow_succ]
    change s*k%(s*2) = s ↔ _
    rw [Nat.mul_mod_mul_left]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hs (h.trans (Nat.mul_one s).symm),
      fun h => by rw [h,Nat.mul_one]⟩
  change (if ((s*k : ℕ) : ZMod (2^n)) ∈ shellIndices n v then _ else _) = _
  rw [if_congr he rfl rfl]
  split_ifs with hk
  · congr 1
    rw [ZMod.val_natCast, hM, Nat.mod_mul_right_div_self, Nat.mul_div_cancel_left k hs,
      ZMod.natCast_mod]
  · symm
    apply χ.map_nonunit
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
      (Nat.dvd_of_mod_eq_zero (by omega)) (dvd_pow_self _ (by omega))

private theorem shellTest_off {n v : ℕ} (hv : v < n)
    (χ : DirichletCharacter ℂ (2^(n-v))) {d : ℕ} (h : ¬ 2^v ∣ d) :
    shellTest n v χ d = 0 := by
  unfold shellTest
  apply ite_eq_right
  intro hd
  have he := (mem_filter.mp hd).2
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hv)] at he
  apply h
  exact (Nat.dvd_mod_iff (pow_dvd_pow 2 (by omega : v ≤ v+1))).mp (he ▸ dvd_refl _)

private theorem shell_lift_sum {n r v : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (g : ZMod (2^n) → ℂ) (χ : DirichletCharacter ℂ (2^(n-v))) :
    let F (d : ℕ) := lowBeta n g (d/(2:ℝ)^(2*n)) * shellTest n v χ d
    ∑ u ∈ shellIndices n v, shellEntry n g r u * χ (u.val / 2^v : ℕ) =
      ∑ h ∈ lifts n r, (tent n r h : ℂ) * (F (r*h) + F (2^(2*n)-r*h)) := by
  intro F
  refine Eq.trans ?_ (signed_sum hn hr F)
  simp only [shellEntry, sum_filter, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp only [ite_mul, zero_mul, shellTest, F]
  split_ifs <;> simp_all [Algebra.smul_def, mul_assoc]

/-- Multiplicative character evaluation of a shell row. The reflected lift
has parity factor `χ (-1)` and the same triangular weight as the positive lift. -/
theorem shell_dirichlet_diagonalization {n v r : ℕ} (hn : 2 ≤ n) (hv : v < n)
    (hr : r ∈ oddOrders n) (g : ZMod (2^n) → ℂ) (χ : DirichletCharacter ℂ (2^(n-v))) :
    ∑ u ∈ shellIndices n v, shellEntry n g r u * χ (u.val / 2^v : ℕ) =
      χ (r : ZMod (2^(n-v))) * dirichletSymbol n v r g χ := by
  let s := 2^v
  let q := 2^(n-v)
  let M := 2^n
  let Q := 2^(2*n)
  have hs : 0 < s := Nat.two_pow_pos _
  have hM : s*q = M := by dsimp [s,q,M]; rw [← pow_add, Nat.add_sub_of_le hv.le]
  have hQ : s*(q*M) = Q := by rw [← mul_assoc,hM]; exact (square_grid n).symm
  have hc : s.Coprime r := (Nat.coprime_two_left.mpr (mem_filter.mp hr).2).pow_left _
  let F (d : ℕ) := lowBeta n g (d/(2:ℝ)^(2*n)) * shellTest n v χ d
  let T (h : ℕ) := (tent n r h : ℂ) * (F (r*h)+F (Q-r*h))
  rw [shell_lift_sum hn hr, dirichletSymbol, mul_sum]
  change (∑ h ∈ lifts n r, T h) = _
  rw [← sum_subset (filter_subset (fun h => s ∣ h) (lifts n r)) (by
    intro h hh he
    have hd : ¬ s ∣ r*h := fun hd => he (mem_filter.mpr ⟨hh,hc.dvd_mul_left.mp hd⟩)
    have hd' : ¬ s ∣ Q-r*h := fun hd' => hd ((Nat.dvd_sub_iff_right
      (mem_filter.mp hh).2.le ⟨q*M,hQ.symm⟩).mp hd')
    simp [T,F,shellTest_off hv χ hd,shellTest_off hv χ hd'] : ∀ h ∈ lifts n r,
      h ∉ (lifts n r).filter (fun h => s ∣ h) → T h = 0)]
  apply sum_nbij' (· / s) (s * ·)
  · intro h hh
    obtain ⟨hh,hd⟩ := mem_filter.mp hh
    obtain ⟨hi,hlt⟩ := mem_filter.mp hh
    change h/s ∈ (Ico 1 (2*q)).filter (fun k => r*(s*k) < Q)
    apply mem_filter.mpr
    rw [Nat.mul_div_cancel' hd]
    refine ⟨mem_Ico.mpr ⟨?_, (Nat.div_lt_iff_lt_mul hs).mpr ?_⟩,hlt⟩
    · exact (Nat.le_div_iff_mul_le hs).mpr (by simpa using Nat.le_of_dvd (mem_Ico.mp hi).1 hd)
    · rw [mul_assoc,mul_comm q s,hM]
      exact (mem_Ico.mp hi).2
  · intro k hk
    obtain ⟨hi,hlt⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hs (mem_Ico.mp hi).1,?_⟩,hlt⟩,
      dvd_mul_right ..⟩
    calc
      s*k < s*(2*q) := Nat.mul_lt_mul_of_pos_left (mem_Ico.mp hi).2 hs
      _ = 2*M := by rw [mul_left_comm,hM]
  · intro h hh
    exact Nat.mul_div_cancel' (mem_filter.mp hh).2
  · intro k _
    exact Nat.mul_div_cancel_left k hs
  · intro h hh
    obtain ⟨hi,k,rfl⟩ := mem_filter.mp hh
    have hp : r*(s*k) < Q := (mem_filter.mp hi).2
    have hsk : r*(s*k) = s*(r*k) := by ring
    have hk : r*k ≤ q*M := by rw [hsk, ← hQ] at hp; exact (Nat.lt_of_mul_lt_mul_left hp).le
    have href : Q-r*(s*k) = s*(q*M-r*k) := by rw [← hQ,hsk,Nat.mul_sub]
    have hcq : ((q*M-r*k : ℕ) : ZMod q) = (-1)*(r*k) := by
      simp [Nat.cast_sub hk]
    dsimp only [T,F]
    rw [Nat.mul_div_cancel_left k hs]
    rw [show shellTest n v χ (r*(s*k)) = χ ((r*k:ℕ) : ZMod q) by rw [hsk,shellTest_multiple hv]]
    rw [show shellTest n v χ (Q-r*(s*k)) = χ ((q*M-r*k : ℕ) : ZMod q) by rw [href,shellTest_multiple hv]]
    rw [hcq]
    simp only [Nat.cast_mul, map_mul]
    simp only [tent, Nat.cast_mul, s,Q]
    push_cast
    ring

private theorem separating_hom {G : Type} [CommGroup G] [Finite G] {u : G} (hu : u ≠ 1) :
    ∃ f : G →* ℂ, f u ≠ 1 := by
  classical
  let := Fintype.ofFinite G
  let A := MonoidAlgebra ℂ G
  let e := MonoidAlgebra.of ℂ G
  let N := Fintype.card G
  have hN : N ≠ 0 := Fintype.card_ne_zero
  have : NeZero N := ⟨hN⟩
  have he : e u ≠ 1 := fun h => hu (MonoidAlgebra.of_injective (h.trans (map_one e).symm))
  let S : A := ∑ i ∈ range N, (e u)^i
  have hS : ¬IsUnit S := by
    intro h
    apply he
    apply sub_eq_zero.mp
    apply h.mul_right_eq_zero.mp
    rw [geom_sum_mul, ← map_pow, pow_card_eq_one, map_one, sub_self]
  obtain ⟨I,hI,hi⟩ := exists_max_ideal_of_mem_nonunits hS
  let K := A ⧸ I
  let : Field K := Ideal.Quotient.field I
  let P := Ideal.Quotient.mk I
  let j := algebraMap ℂ K
  have : CharZero K := charZero_of_injective_ringHom j.injective
  let f := P.toMonoidHom.comp e
  have hfu : f u ≠ 1 := by
    intro h
    have hzero := (Ideal.Quotient.eq_zero_iff_mem).mpr hi
    change P (∑ i ∈ range N, e u ^ i) = 0 at hzero
    simp only [map_sum,map_pow,show P (e u) = 1 from h, one_pow,sum_const,card_range,
      nsmul_eq_mul,mul_one] at hzero
    exact hN (Nat.cast_eq_zero.mp hzero)
  let ζ := Complex.exp (2*Real.pi*Complex.I/N)
  have hz : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp _ hN
  have hz' := hz.map_of_injective j.injective
  have pre (x : G) : ∃ t, j t = f x := by
    obtain ⟨i,_,hi⟩ := hz'.eq_pow_of_pow_eq_one
      (show f x ^ N = 1 by rw [← map_pow, pow_card_eq_one, map_one])
    exact ⟨ζ^i,(map_pow ..).trans hi⟩
  choose p hp using pre
  let ψ : G →* ℂ := {
    toFun := p
    map_one' := j.injective (by rw [hp,map_one,map_one])
    map_mul' := fun x y => j.injective (by rw [hp,map_mul,map_mul,hp,hp]) }
  exact ⟨ψ,fun h => hfu ((hp u).symm.trans ((congrArg j h).trans (map_one j)))⟩

private noncomputable abbrev characterEnumeration (M : ℕ) : Fintype (DirichletCharacter ℂ M) := by
  have : Finite ((ZMod M)ˣ →* ℂ) := (linearIndependent_monoidHom (ZMod M)ˣ ℂ).finite
  let := Fintype.ofFinite ((ZMod M)ˣ →* ℂ)
  exact Fintype.ofInjective (fun χ : DirichletCharacter ℂ M =>
    (Units.coeHom ℂ).comp χ.toUnitHom) (by
      intro χ ψ h
      apply MulChar.equivToUnitHom.injective
      ext u
      exact DFunLike.congr_fun h u)

private theorem char_sum_zero {M : ℕ} {x : (ZMod M)ˣ} (hx : x ≠ 1) :
    letI := characterEnumeration M
    ∑ ψ : DirichletCharacter ℂ M, ψ x = 0 := by
  let := characterEnumeration M
  obtain ⟨f,hf⟩ := separating_hom hx
  let ξ := MulChar.ofUnitHom f.toHomUnits
  have hξ : ξ x ≠ 1 := by simpa only [ξ,MulChar.ofUnitHom_coe,MonoidHom.coe_toHomUnits] using hf
  apply eq_zero_of_mul_eq_self_left hξ
  simp only [mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective ξ) _ _ fun _ => rfl

/-- The complete finite set of complex Dirichlet characters at modulus `M`. -/
noncomputable def shellCharacters (M : ℕ) : Finset (DirichletCharacter ℂ M) :=
  @univ _ (characterEnumeration M)

private theorem window_separated {n r t : ℕ} (hn : 3 ≤ n)
    (hr : r ∈ oddOrders n) (ht : t ∈ oddOrders n) :
    (1 + (2^(n-1) : ℕ) : ZMod (2^n)) * r ≠ t := by
  let H := 2^(n-1)
  have hM : H*2 = 2^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  obtain ⟨k,hk⟩ := (mem_filter.mp hr).2
  have h₁ := mem_Ioc.mp (mem_filter.mp hr).1
  have h₂ := mem_Ioc.mp (mem_filter.mp ht).1
  change H < r ∧ r ≤ 2*H at h₁
  change H < t ∧ t ≤ 2*H at h₂
  have hod := Nat.odd_iff.mp (mem_filter.mp ht).2
  have he : (1+H)*r = (r-H)+(H*2)*(1+k) := by
    have hsub := Nat.sub_add_cancel h₁.1.le
    zify at hsub hk ⊢
    linear_combination -hsub + (H:ℤ)*hk
  intro h
  have hcast : (((1+H)*r : ℕ) : ZMod (2^n)) = t := by simpa only [Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,H] using h
  rw [he,hM,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] at hcast
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega : r-H < 2^n), ZMod.val_natCast_of_lt (by omega : t < 2^n)] at hval
  omega

private noncomputable def windowTransform (n : ℕ) (Y : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ (2^n)) : ℂ :=
  ∑ r ∈ oddOrders n, starRingEnd ℂ (ψ r) * Y r

private theorem signed_transform_energy {n : ℕ} (hn : 3 ≤ n) (Y : ℕ → ℂ) :
    let τ : ZMod (2^n) := 1 + (2^(n-1) : ℕ)
    ∑ ψ ∈ shellCharacters (2^n), ψ τ * (‖windowTransform n Y ψ‖^2 : ℝ) = 0 := by
  intro τ
  let M := 2^n
  let H := 2^(n-1)
  have hτ : IsUnit τ := by
    change IsUnit (1+(H:ZMod M))
    rw [← Nat.cast_one (R := ZMod M), ← Nat.cast_add,ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    apply Nat.coprime_two_right.mpr
    have hd : 2 ∣ H := dvd_pow_self 2 (by omega : n-1 ≠ 0)
    exact Nat.odd_iff.mpr (by omega)
  have ur {r : ℕ} (hr : r ∈ oddOrders n) : IsUnit (r:ZMod M) :=
    (ZMod.isUnit_iff_coprime ..).mpr ((Nat.coprime_two_right.mpr (mem_filter.mp hr).2).pow_right n)
  have zero {r t : ℕ} (hr : r ∈ oddOrders n) (ht : t ∈ oddOrders n) :
      ∑ ψ ∈ shellCharacters M, ψ τ * starRingEnd ℂ (ψ r) * ψ t = 0 := by
    let u := (ur hr).unit
    let w := (ur ht).unit
    let h := hτ.unit
    have hx : h*u⁻¹*w ≠ 1 := by
      intro he
      apply window_separated hn ht hr
      have hh : h*w = u := by
        calc
          h*w = h*u⁻¹*w*u := by simp [mul_comm,mul_left_comm]
          _ = u := by rw [he,one_mul]
      exact congrArg Units.val hh
    refine Eq.trans (sum_congr rfl (fun ψ _ => ?_)) (char_sum_zero hx)
    have hconj : starRingEnd ℂ (ψ r) = ψ (↑(u⁻¹) : ZMod M) := by
      have he := map_inv ψ.toUnitHom u
      rw [← (ur hr).unit_spec, ← Complex.inv_eq_conj (ψ.unit_norm_eq_one u)]
      simpa only [Units.val_inv_eq_inv_val,MulChar.coe_toUnitHom] using (congrArg Units.val he).symm
    rw [hconj]
    simp only [Units.val_mul, map_mul, u, w, h, IsUnit.unit_spec]
  simp only [Complex.sq_norm, ← Complex.mul_conj, windowTransform,
    map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  rw [sum_comm]
  apply sum_eq_zero
  intro t ht
  calc
    _ = (Y t * starRingEnd ℂ (Y r)) *
        ∑ ψ ∈ shellCharacters M, ψ τ * starRingEnd ℂ (ψ t) * ψ r := by
      rw [mul_sum]
      apply sum_congr rfl
      intro ψ _
      ring
    _ = 0 := by rw [zero ht hr,mul_zero]

/-- Unitary multiplicative Fourier coefficient of an odd-shell character column.
Both character transforms contribute the inverse square root of the unit-group size. -/
noncomputable def oddShellColumn (n : ℕ) (g : ZMod (2^n) → ℂ)
    (ψ χ : DirichletCharacter ℂ (2^n)) : ℂ :=
  windowTransform n (fun r =>
    χ r * dirichletSymbol n 0 r g χ / (2^n).totient) ψ

open Classical in
/-- Exactly half of a column's squared norm lies on primitive relative characters,
detected by the last dyadic involution. -/
theorem oddShell_conductor_split_half {n : ℕ} (hn : 3 ≤ n) (g : ZMod (2^n) → ℂ)
    (χ : DirichletCharacter ℂ (2^n)) :
    let τ : ZMod (2^n) := 1+(2^(n-1) : ℕ)
    let C := shellCharacters (2^n)
    ∑ ψ ∈ C.filter (fun ψ => (ψ * χ⁻¹) τ = -1), ‖oddShellColumn n g ψ χ‖^2 =
      (∑ ψ ∈ C, ‖oddShellColumn n g ψ χ‖^2)/2 := by
  intro τ C
  let E (ψ : DirichletCharacter ℂ (2^n)) := ‖oddShellColumn n g ψ χ‖^2
  have ht : τ^2 = 1 := by
    let H := 2^(n-1)
    have hM : H*2 = 2^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    obtain ⟨k,hk⟩ : 2 ∣ H := dvd_pow_self 2 (by omega : n-1 ≠ 0)
    have hh : (1+H)^2 = 1+(H*2)*(1+k) := by rw [hk]; ring
    change (1+(H : ZMod (2^n)))^2 = 1
    exact_mod_cast (show (((1+H)^2 : ℕ) : ZMod (2^n)) = 1 by
      rw [hh,hM,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self]; simp)
  have sign (ψ : DirichletCharacter ℂ (2^n)) : ψ τ = 1 ∨ ψ τ = -1 :=
    sq_eq_one_iff.mp (by rw [← map_pow,ht,map_one])
  have signed := signed_transform_energy hn (fun r =>
    χ r * dirichletSymbol n 0 r g χ / (2^n).totient)
  change ∑ ψ ∈ C, ψ τ * (E ψ : ℂ) = 0 at signed
  have h (ψ : DirichletCharacter ℂ (2^n)) :
      2*(if (ψ * χ⁻¹) τ = -1 then (E ψ : ℂ) else 0) = E ψ - χ τ*(ψ τ * E ψ) := by
    rw [MulChar.mul_apply,MulChar.inv_apply_eq_inv']
    rcases sign χ with hc | hc <;> rcases sign ψ with hp | hp <;> norm_num [hc,hp] <;> ring
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  apply Complex.ofReal_injective
  simp only [sum_filter, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat,
    apply_ite Complex.ofReal, Complex.ofReal_zero]
  change (∑ ψ ∈ C, if (ψ * χ⁻¹) τ = -1 then (E ψ : ℂ) else 0)*2 = ∑ ψ ∈ C, (E ψ : ℂ)
  rw [mul_comm, mul_sum, sum_congr rfl (fun ψ _ => h ψ), sum_sub_distrib, ← mul_sum,signed]
  ring

open private generator generator_order grid_sum phase phase_nat phase_neg_nat phase_sum char_sum coeff
  inversion weighted_sq from ShorResearch.SingleWalshReadout
open private sampling_half rowTone shell_synthesis projected orders_card from
  ShorResearch.SignedShellOperator

private theorem grid_character_norm {Q : ℕ} [NeZero Q] (x : ZMod Q) : ‖phase Q x‖ = 1 := by
  rw [← ZMod.natCast_zmod_val x,phase_nat]
  generalize x.val = t
  simp [Complex.norm_exp]

private theorem grid_tone {n : ℕ} (l d : ℕ) :
    phase (2^(2*n)) (-((l*d:ℕ) : ZMod (2^(2*n)))) = rowTone n l d := by
  rw [phase_neg_nat]
  unfold rowTone ReadoutLowerBounds.phase
  congr 1
  push_cast
  ring

private theorem fiber_sampling {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (a : ℕ) (c : ZMod (2^(2*n))) (S : Finset ℕ) (hS : S ⊆ range (2^(2*n)))
    (ha : ∀ x ∈ S, x%r = a) :
    ∑ l ∈ range (2^n), ‖∑ x ∈ S, phase (2^(2*n)) ((c-l)*x)‖^2 ≤
      (Real.pi^2*(2^(2*n):ℕ)/(4*r)) * S.card := by
  let M := 2^n
  let Q := 2^(2*n)
  obtain ⟨hp,_,hu,_⟩ := window hn hr
  let H := S.image (· / r)
  have inj : Set.InjOn (· / r) (S : Set ℕ) := by
    intro x hx y hy he
    change x/r = y/r at he
    calc
      x = x%r + r*(x/r) := (Nat.mod_add_div ..).symm
      _ = y%r + r*(y/r) := by rw [ha x hx, ha y hy,he]
      _ = y := Nat.mod_add_div ..
  have hret (h : ℕ) (hh : h ∈ H) : r*h < Q := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact (Nat.mul_div_le x r).trans_lt (mem_range.mp (hS hx))
  let w (h : ℕ) := phase Q (c * (r*h:ℕ))
  have sample := sampling_half (M := M) hp (Nat.two_pow_pos (2*n))
    ((Nat.mul_le_mul_left M hu).trans_eq (square_grid n).symm) H hret w
  have amp (l : ℕ) : (∑ x ∈ S, phase Q ((c-l)*x)) =
      phase Q ((c-l)*a) * ∑ h ∈ H, w h * ReadoutLowerBounds.phase (-(l:ℝ)*(r*h)/Q) := by
    rw [mul_sum, sum_image inj]
    apply sum_congr rfl
    intro x hx
    have hx' : a+r*(x/r) = x := by rw [← ha x hx,Nat.mod_add_div]
    have t := grid_tone (n := n) l (r*(x/r))
    change phase Q (-((l*(r*(x/r)):ℕ) : ZMod Q)) =
      ReadoutLowerBounds.phase (-(l:ℝ)*(r*(x/r):ℕ)/Q) at t
    push_cast at t
    rw [← t]
    dsimp only [w]
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    have eqx := congrArg (Nat.cast (R := ZMod Q)) hx'
    push_cast at eqx
    linear_combination (c-l)*eqx.symm
  change (∑ l ∈ range M, ‖∑ x ∈ S, phase Q ((c-l)*x)‖^2) ≤ _
  simp_rw [amp, norm_mul, grid_character_norm, one_mul]
  simpa only [w,grid_character_norm,one_pow,sum_const, nsmul_eq_mul,mul_one,
    card_image_of_injOn inj,H] using sample

private theorem window_interval_mass {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (c : ZMod (2^(2*n))) :
    ∑ l ∈ range (2^n), shorOrderLaw (2*n) r (c-l).val ≤ Real.pi^2/(4*r) := by
  let Q := 2^(2*n)
  let M := 2^n
  let labels := (range Q).image (fun x => generator r ^ x)
  let S (g : Multiplicative (ZMod r)) := (range Q).filter fun x => generator r ^ x = g
  have hp := (window hn hr).1
  have : NeZero r := ⟨hp.ne'⟩
  have form (l : ℕ) : shorOrderLaw (2*n) r (c-l).val =
      (∑ g ∈ labels, ‖∑ x ∈ S g, phase Q ((c-l)*x)‖^2) / (Q:ℝ)^2 := by
    rw [shorOrderLaw, shorProb_eq_sum_fiber_normSq]
    congr 1
    apply sum_congr rfl
    intro g _
    congr 2
    apply sum_congr rfl
    intro x _
    conv_rhs => rw [← ZMod.natCast_zmod_val (c-(l:ZMod Q)), ← Nat.cast_mul,phase_nat]
  have mass (g : Multiplicative (ZMod r)) : ∀ x ∈ S g, x%r = g.toAdd.val := by
    intro x hx
    have he := congrArg Multiplicative.toAdd (mem_filter.mp hx).2
    simpa [generator, ZMod.val_natCast] using congrArg ZMod.val he
  have size : ∑ g ∈ labels, (S g).card = Q := by
    simpa only [S,labels, card_range] using card_eq_sum_card_image
      (f := fun x => generator r ^ x) (s := range Q) |>.symm
  simp_rw [form]
  rw [← sum_div, sum_comm, div_le_iff₀ (by dsimp [Q]; positivity)]
  have hh := sum_le_sum (s := labels) (fun g _ =>
    fiber_sampling hn hr g.toAdd.val c (S g) (filter_subset ..) (mass g))
  rw [← mul_sum, ← Nat.cast_sum,size] at hh
  exact hh.trans_eq (by dsimp [Q]; push_cast; ring)

private theorem grid_character_conj {Q : ℕ} [NeZero Q] (x : ZMod Q) :
    starRingEnd ℂ (phase Q x) = phase Q (-x) := by
  rw [AddChar.map_neg_eq_inv,Complex.inv_eq_conj (grid_character_norm x)]

private theorem law_inversion (m r : ℕ) (c : ZMod (2^m)) :
    ∑ d : ZMod (2^m), (shorFourierCoeff m r d : ℂ)*phase (2^m) (d*c) =
      (2^m:ℕ)*(shorOrderLaw m r c.val : ℂ) := by
  let Q := 2^m
  let p (y : ZMod Q) : ℂ := shorOrderLaw m r y.val
  have hc (d : ZMod Q) : coeff p d = (shorFourierCoeff m r d : ℂ)/Q := by
    have h := congrArg (starRingEnd ℂ) (char_sum m r d)
    simp only [map_sum,map_mul,Complex.conj_ofReal,grid_character_conj] at h
    rw [coeff,h]
  have h := inversion p c
  simp_rw [hc,div_mul_eq_mul_div] at h
  rw [← sum_div,div_eq_iff (Nat.cast_ne_zero.mpr (Nat.two_pow_pos m).ne')] at h
  exact h.trans (mul_comm ..)

open private kernel kernel_scale transform sum_blocks law_nonneg from ShorResearch.SingleWalshReadout

private theorem coeff_energy {P : ℕ} [NeZero P] (X : ZMod P → ℂ) :
    (∑ t, ‖coeff X t‖^2) * P = ∑ y, ‖X y‖^2 := by
  let z := Complex.exp (2*Real.pi*Complex.I/P)
  have hs (a : ℕ) : coeff X (a:ℕ) =
      (∑ y ∈ range P, X y * (z⁻¹^a)^y)/(P:ℂ) := by
    rw [coeff,grid_sum]
    congr 1
    apply sum_congr rfl
    intro y _
    rw [AddChar.map_neg_eq_inv,← Nat.cast_mul,phase,AddChar.zmodChar_apply']
    simp [z,pow_mul]
  rw [grid_sum, grid_sum (fun y => ‖X y‖^2)]
  simp_rw [hs,norm_div,Complex.norm_natCast,div_pow]
  rw [← sum_div, ← OddCycle.discrete_parseval (Complex.isPrimitiveRoot_exp P (NeZero.ne P)).inv
    (NeZero.pos P) (fun y => X y)]
  field_simp
  rfl

/-- A shell input descends to residues modulo `2^a` after its common power
of two has been divided out. -/
def shellPeriodic (n v a : ℕ) (x : ZMod (2^n) → ℂ) : Prop :=
  ∃ f : ZMod (2^a) → ℂ, ∀ u ∈ shellIndices n v, x u = f ((u.val / 2^v : ℕ) : ZMod (2^a))

private theorem periodic_extension {n v a : ℕ} (ha : 1 ≤ a) (hav : v+a ≤ n)
    {x : ZMod (2^n) → ℂ} (hx : shellPeriodic n v a x) :
    ∃ X : ZMod (2^(v+a)) → ℂ, (∀ d : ℕ, projected n v x d = X d) ∧
      (∑ u ∈ shellIndices n v, ‖x u‖^2) =
        (2^(n-(v+a)):ℕ) * ∑ u, ‖X u‖^2 := by
  obtain ⟨f,hf⟩ := hx
  let P := 2^(v+a)
  let S := 2^v
  let M := 2^n
  let X (y : ZMod P) := if y.val % 2^(v+1) = S then f (y.val/S : ℕ) else 0
  have hd : P ∣ M := pow_dvd_pow _ hav
  have hs : 2^(v+1) ∣ P := pow_dvd_pow _ (by omega)
  have lift (d : ℕ) : projected n v x d = X d := by
    have ht : (d : ZMod M) ∈ shellIndices n v ↔ d % 2^(v+1) = S := by
      simp [shellIndices, Nat.mod_mod_of_dvd _ (hs.trans hd),S,M]
    have hxp : X d = if d%2^(v+1) = S then f ((d%P/S:ℕ) : ZMod (2^a)) else 0 := by
      simp only [X,ZMod.val_natCast,Nat.mod_mod_of_dvd _ hs]
    rw [projected,hxp]
    by_cases h : d%2^(v+1) = S
    · rw [ite_eq_left (ht.mpr h),ite_eq_left h,hf _ (ht.mpr h)]
      congr 1
      rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
      change d%M/S%(2^a) = d%P/S%(2^a)
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
        show S*2^a = P by exact (pow_add ..).symm,Nat.mod_mod_of_dvd _ hd,Nat.mod_mod]
    · rw [ite_eq_right (mt ht.mp h),ite_eq_right h]
  refine ⟨X,lift,?_⟩
  have hsize : 2^(n-(v+a))*P = M := by rw [mul_comm, ← pow_add, Nat.add_sub_of_le hav]
  have hterm (y : ZMod M) :
      (if y ∈ shellIndices n v then ‖x y‖^2 else 0) = ‖X y.val‖^2 := by
    rw [← lift,projected,ZMod.natCast_zmod_val]
    split_ifs <;> simp
  rw [← inter_univ (shellIndices n v), inter_comm, ← filter_mem_eq_inter, sum_filter]
  simp_rw [hterm]
  rw [grid_sum,grid_sum (fun y => ‖X y‖^2)]
  simp only [ZMod.val_natCast]
  have rem (d : ℕ) : ((d%M:ℕ):ZMod P) = d :=
    (ZMod.natCast_eq_natCast_iff' ..).mpr (Nat.mod_mod_of_dvd _ hd)
  simp_rw [rem]
  conv_lhs => arg 1; change range M; rw [← hsize]
  rw [sum_blocks]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
    mul_zero,add_zero,sum_const,card_range,nsmul_eq_mul, mul_sum]

private theorem periodic_row {n v r P D : ℕ} [NeZero P] (hQ : D*P = 2^(2*n))
    (g x : ZMod (2^n) → ℂ) (X : ZMod P → ℂ) (hX : ∀ d : ℕ, projected n v x d = X d) :
    let Q := 2^(2*n)
    let M := 2^n
    ∑ u ∈ shellIndices n v, shellEntry n g r u * x u =
      (∑ t : ZMod P, coeff X t *
        ∑ l ∈ range M, g l * (Q * (shorOrderLaw (2*n) r
          ((((D*t.val:ℕ):ZMod Q) - l)).val : ℂ))) / M := by
  intro Q M
  have hzero : X 0 = 0 := by
    have h := hX 0
    simpa [projected,shellIndices,(show (0:ℕ) ≠ 2^v from (Nat.two_pow_pos v).ne)] using h.symm
  have atom (t : ZMod P) (l d : ℕ) :
      phase P (t*d) * rowTone n l d =
        phase Q ((d:ZMod Q)*((D*t.val:ℕ)-l)) := by
    have hscale := congrArg (starRingEnd ℂ) (kernel_scale hQ t.val d)
    simp only [kernel,grid_character_conj,neg_neg,Nat.cast_mul,ZMod.natCast_zmod_val] at hscale
    rw [← grid_tone, ← hscale, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  have applySum (l : ℕ) :
      ∑ d ∈ Ico (1:ℕ) Q, (shorFourierCoeff (2*n) r d:ℂ)*projected n v x d*rowTone n l d =
        ∑ t : ZMod P, coeff X t * (Q*(shorOrderLaw (2*n) r
          (((D*t.val:ℕ):ZMod Q)-l).val : ℂ)) := by
    simp_rw [hX]
    rw [← zero_add (∑ d ∈ Ico (1:ℕ) Q, _)]
    conv_lhs => arg 1; rw [← show (∑ d ∈ range 1, (shorFourierCoeff (2*n) r d : ℂ)*X d*rowTone n l d) = 0 by simp [hzero]]
    rw [sum_range_add_sum_Ico _ (Nat.one_le_two_pow (n := 2*n))]
    conv_lhs => arg 2; ext d; rw [← inversion X (d:ℕ)]
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [← law_inversion,grid_sum]
    simp only [mul_sum]
    apply sum_congr rfl
    intro d _
    linear_combination (shorFourierCoeff (2*n) r d : ℂ)*coeff X t* atom t l d
  rw [shell_synthesis]
  change (∑ l ∈ range M, g l * ∑ d ∈ Ico 1 Q,
    (shorFourierCoeff (2*n) r d : ℂ)*projected n v x d * rowTone n l d)/M = _
  simp only [applySum,mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro l _
  ring

open private pi_square_lt_ten from ShorResearch.UniformWalshAndHybridBasis

/-- Uniform low-conductor bound for every bounded low word and every shell
vector that descends modulo `2^a`. -/
theorem shellEnergy_periodic_le {n v a : ℕ} (hn : 2 ≤ n) (_hv : v < n) (ha : 1 ≤ a)
    (hav : a ≤ n-v) (g x : ZMod (2^n) → ℂ) (hg : ∀ l, ‖g l‖ ≤ 1)
    (hx : shellPeriodic n v a x) :
    shellEnergy n v g x ≤ 100*(2:ℝ)^(v+a)*∑ u ∈ shellIndices n v, ‖x u‖^2 := by
  let P := 2^(v+a)
  let M := 2^n
  let Q := 2^(2*n)
  let D := 2^(2*n-(v+a))
  let K := 2^(n-(v+a))
  have hav' : v+a ≤ n := by omega
  have hd : D*P = Q := by dsimp [D,P,Q]; rw [mul_comm, ← pow_add,Nat.add_sub_of_le (by omega)]
  have hk : K*P = M := by dsimp [K,P,M]; rw [mul_comm, ← pow_add,Nat.add_sub_of_le hav']
  have hq : (Q:ℝ) = (M:ℝ)*M := by exact_mod_cast square_grid n
  have hm : (0:ℝ) < M := by dsimp [M]; positivity
  obtain ⟨X,lift,energy⟩ := periodic_extension ha hav' hx
  let B := ∑ t : ZMod P, ‖coeff X t‖
  let E := ∑ t : ZMod P, ‖X t‖^2
  have cs : B^2 ≤ E := by
    have h := weighted_sq univ (fun _ : ZMod P => 1) (fun t => ‖coeff X t‖) (fun _ _ => zero_le_one)
    simpa only [one_mul,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
      mul_comm (P:ℝ),coeff_energy] using h
  have row (r : ℕ) (hr : r ∈ oddOrders n) :
      ‖∑ u ∈ shellIndices n v, shellEntry n g r u * x u‖ ≤ 5*B := by
    obtain ⟨rp,lb,_,_⟩ := window hn hr
    have rp' : (0:ℝ) < r := by exact_mod_cast rp
    have bound (t : ZMod P) :
        ‖∑ l ∈ range M, g l * (Q * (shorOrderLaw (2*n) r
          ((((D*t.val:ℕ):ZMod Q)-l)).val : ℂ))‖ ≤ 5*M := by
      let c : ZMod Q := (D*t.val:ℕ)
      let p (l : ℕ) := shorOrderLaw (2*n) r (c-l).val
      have pos (l : ℕ) : 0 ≤ p l := law_nonneg ..
      calc
        _ ≤ ∑ l ∈ range M, ‖g l‖ * ((Q:ℝ)*p l) := by
          apply (norm_sum_le ..).trans_eq
          simp only [norm_mul,Complex.norm_natCast, Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonneg (pos _),p,c]
        _ ≤ ∑ l ∈ range M, 1*((Q:ℝ)*p l) := sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_right (hg _) (mul_nonneg (Nat.cast_nonneg _) (pos l))
        _ ≤ Q*(Real.pi^2/(4*r)) := by
          simp only [one_mul,← mul_sum]
          exact mul_le_mul_of_nonneg_left (window_interval_mass hn hr c) (Nat.cast_nonneg _)
        _ ≤ 5*M := by
          rw [mul_div_assoc',div_le_iff₀ (by positivity),hq]
          have hr' : (M:ℝ) ≤ 2*r := by exact_mod_cast lb
          nlinarith only [mul_le_mul_of_nonneg_left pi_square_lt_ten.le (mul_nonneg hm.le hm.le),
            mul_le_mul_of_nonneg_left hr' hm.le]
    rw [periodic_row hd g x X lift,norm_div,Complex.norm_natCast,div_le_iff₀ hm]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ t : ZMod P, ‖coeff X t‖*(5*M) := sum_le_sum (fun t _ =>
        (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (bound t) (norm_nonneg _)))
      _ = 5*B*M := by rw [← sum_mul]; dsimp only [B]; ring
  have count : ((oddOrders n).card:ℝ)*4 = M := by exact_mod_cast orders_card hn
  have hrow := sum_le_sum (s := oddOrders n) (fun r hr =>
    (pow_le_pow_left₀ (norm_nonneg _) (row r hr) 2).trans
      (show (5*B)^2 ≤ 25*E by nlinarith only [cs]))
  simp only [sum_const,nsmul_eq_mul] at hrow
  refine hrow.trans ?_
  rw [energy]
  change _ ≤ 100*(2:ℝ)^(v+a)*((K:ℝ)*E)
  have scale : (P:ℝ)*K = M := by exact_mod_cast (mul_comm P K).trans hk
  have cP : (2:ℝ)^(v+a) = P := by simp [P]
  rw [cP]
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ((oddOrders n).card:ℝ)*25*E := by ring
    _ ≤ (100*((P:ℝ)*K))*E := mul_le_mul_of_nonneg_right (by rw [scale]; linarith) hE
    _ = _ := by ring

private def offsets (L : ℕ) := Icc (-(L:ℤ)) (L:ℤ)

private noncomputable def triangle (L : ℕ) (k : ℤ) : ℝ := L - |(k:ℝ)|

private theorem sum_symmetric {A : Type*} [AddCommMonoid A] (L : ℕ) (f : ℤ → A) :
    ∑ k ∈ offsets L, f k = f 0 + ∑ i ∈ range L, (f (i.succ : ℤ) + f (-(i.succ : ℤ))) := by
  induction L with
  | zero => simp [offsets]
  | succ L ih =>
    have he : offsets (L+1) = insert (-(L.succ : ℤ)) (insert (L.succ : ℤ) (offsets L)) := by
      ext i
      simp only [offsets,mem_insert,mem_Icc,Nat.cast_succ]
      omega
    have h₁ : (L.succ : ℤ) ∉ offsets L := by simp [offsets]
    have h₂ : (-(L.succ : ℤ)) ∉ insert (L.succ : ℤ) (offsets L) := by simp [offsets]; omega
    rw [he,sum_insert h₂,sum_insert h₁,ih,sum_range_succ]
    ac_rfl

private theorem tone_norm (z : ℝ) : ‖tone z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem moment_fourier (p L : ℕ) (z : ℝ) :
    (moment p L z : ℂ) = ∑ k ∈ offsets L, (triangle L k : ℂ)^p * tone z ^ k := by
  rw [sum_symmetric]
  simp only [moment,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_ofNat,triangle,Int.cast_zero,abs_zero,sub_zero,zpow_zero,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  have hz : ((tone z)^(i+1))⁻¹ = starRingEnd ℂ ((tone z)^(i+1)) :=
    Complex.inv_eq_conj (by rw [norm_pow,tone_norm,one_pow])
  simp only [Int.cast_neg,abs_neg,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    zpow_neg,zpow_natCast]
  rw [hz,← mul_add,Complex.add_conj]
  push_cast
  ring

/-- Fourier expansion over all signed differences of a pair of run digits.
The two boundary frequencies have coefficient zero. -/
theorem runWeight_fourier (L : ℕ) (z : ℝ) :
    (runWeight L z : ℂ) = (∑ k ∈ Icc (-(L:ℤ)) (L:ℤ),
      ((L:ℂ) - (|(k:ℝ)|:ℝ))^2 * (Complex.exp ((2*Real.pi*z : ℝ)*Complex.I))^k)/(L:ℂ)^4 := by
  simp only [runWeight,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,moment_fourier,
    offsets,triangle,Complex.ofReal_sub,tone]

private theorem tone_grid {Q : ℕ} [NeZero Q] (B : ℕ) (x : ZMod Q) :
    tone ((B:ℝ)*x.val/Q) = phase Q ((B:ZMod Q)*x) := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul,phase_nat]
  unfold tone
  congr 1
  push_cast
  ring

private noncomputable def runSymbol {Q : ℕ} (B L : ℕ) (x : ZMod Q) : ℝ :=
  ‖dirichletSum L (B*x.val/(Q:ℝ))‖^2 / (L:ℝ)^2

private theorem symbol_fourier {Q : ℕ} [NeZero Q] (B L : ℕ) (x : ZMod Q) :
    (runSymbol B L x : ℂ) = ∑ k ∈ offsets L,
      ((triangle L k : ℂ)/(L:ℂ)^2) * phase Q ((k:ZMod Q)*B*x) := by
  simp only [runSymbol, ← moment_one,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    moment_fourier,pow_one,tone_grid, ← AddChar.map_zsmul_eq_zpow,zsmul_eq_mul, sum_div]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc (k:ZMod Q)]
  ring

private theorem weight_grid {Q : ℕ} [NeZero Q] (B L : ℕ) (z : ZMod Q) :
    (runWeight L (B*z.val/(Q:ℝ)) : ℂ) = ∑ k ∈ offsets L,
      ((triangle L k : ℂ)/(L:ℂ)^2)^2 * phase Q ((k:ZMod Q)*B*z) := by
  simp only [runWeight,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    moment_fourier,tone_grid, ← AddChar.map_zsmul_eq_zpow,zsmul_eq_mul,sum_div]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc (k:ZMod Q)]
  ring

private theorem cancel_shift {Q : ℕ} [NeZero Q] {k h : ZMod Q} (T : ZMod Q → ℂ)
    (period : ∀ x, T (x+h) = T x) (hne : phase Q (k*h) ≠ 1) :
    ∑ x, phase Q (k*x)*T x = 0 := by
  apply eq_zero_of_mul_eq_self_left hne
  have he := Equiv.sum_comp (Equiv.addRight h) (fun x : ZMod Q => phase Q (k*x)*T x)
  change (∑ x, phase Q (k*(x+h))*T (x+h)) = _ at he
  simpa only [period,mul_add,AddChar.map_add_eq_mul,mul_sum,
    mul_left_comm,mul_comm,mul_assoc] using he

private theorem run_decouple {Q B L J : ℕ} [NeZero Q] (hp : J*(B*(2*L)) = Q)
    (z : ZMod Q) (T : ZMod Q → ℂ) (per : ∀ x, T (x+J) = T x) :
    ∑ x, (runSymbol B L x : ℂ) * (runSymbol B L (x-z) : ℂ) * T x =
      (runWeight L (B*z.val/(Q:ℝ)) : ℂ) * ∑ x, T x := by
  let C (k : ℤ) := (triangle L k : ℂ)/(L:ℂ)^2
  let a (k : ℤ) : ZMod Q := k*B
  have pair (i j : ℤ) (x : ZMod Q) :
      C i * phase Q (a i*x) * (starRingEnd ℂ (C j * phase Q (a j*(x-z)))) * T x =
        (C i*C j*phase Q (a j*z)) * (phase Q ((a i-a j)*x) * T x) := by
    have hc : starRingEnd ℂ (C j) = C j := by simp [C]
    rw [map_mul (starRingEnd ℂ),hc,grid_character_conj]
    have h : phase Q (a i*x) * phase Q (-(a j*(x-z))) =
        phase Q (a j*z) * phase Q ((a i-a j)*x) := by
      rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (C i*C j*T x)*h
  have diag (i j : ℤ) (hi : i ∈ offsets L) (hj : j ∈ offsets L) (hne : j ≠ i) :
      C i*C j*phase Q (a j*z) * ∑ x, phase Q ((a i-a j)*x)*T x = 0 := by
    by_cases h₁ : |i| = L
    · have h : |(i:ℝ)| = L := by exact_mod_cast h₁
      simp [C,triangle,h]
    by_cases h₂ : |j| = L
    · have h : |(j:ℝ)| = L := by exact_mod_cast h₂
      simp [C,triangle,h]
    rw [cancel_shift T per,mul_zero]
    intro eqn
    have hprim := AddChar.zmodChar_primitive_of_primitive_root Q
      (Complex.isPrimitiveRoot_exp Q (NeZero.ne Q))
    have hh := (hprim.zmod_char_eq_one_iff Q _).mp eqn
    have hd : (Q:ℤ) ∣ ((J:ℤ)*B)*(i-j) := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
      push_cast
      change ((i:ZMod Q)*B-j*B)*J = 0 at hh
      linear_combination hh)
    have hs : (Q:ℤ) = ((J:ℤ)*B)*(2*L) := by exact_mod_cast (by nlinarith only [hp] : Q = J*B*(2*L))
    rw [hs] at hd
    have hjb : 0 < J*B := Nat.pos_of_mul_pos_right (by
      rw [Nat.mul_assoc,hp]; exact NeZero.pos Q : 0 < J*B*(2*L))
    have hd' := (Int.mul_dvd_mul_iff_left (by exact_mod_cast hjb.ne' : (J:ℤ)*B ≠ 0)).mp hd
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    change -(L:ℤ) ≤ i ∧ i ≤ L at hi'
    change -(L:ℤ) ≤ j ∧ j ≤ L at hj'
    have hlt : |i-j| < 2*(L:ℤ) := by
      rw [abs_lt]
      rcases le_total i 0 with h | h <;> rcases le_total j 0 with h' | h' <;>
        simp_all only [abs_of_nonpos,abs_of_nonneg] <;> omega
    exact hne ((sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd' hlt)).symm)
  have expr (x : ZMod Q) :
      (runSymbol B L x : ℂ) * (runSymbol B L (x-z) : ℂ) * T x =
      ∑ i ∈ offsets L, ∑ j ∈ offsets L, C i*C j*phase Q (a j*z) *
        (phase Q ((a i-a j)*x)*T x) := by
    conv_lhs => rw [← Complex.conj_ofReal (runSymbol B L (x-z))]
    simp only [symbol_fourier,map_sum,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact pair i j x
  simp_rw [expr]
  rw [sum_comm, weight_grid,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem i hi (fun j hj hne => diag i j hi hj hne)]
  simp only [sub_self,zero_mul,AddChar.map_zero_eq_one,one_mul,C,a,sq]

open private norm_kernel_double from ShorResearch.ReadoutPhaseTransition
open private gapsFrom_runsFinset gapsFrom_valid mem_runsFinset_ge from ShorResearch.ScatteredReadout

private def separated (lo n : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (b,t) :: R => lo ≤ b ∧ b+t ≤ n ∧ separated (b+t+1) n R

private theorem separated_gaps (bs : List ℕ) (lo n : ℕ) (hl : lo ≤ n)
    (hp : bs.Pairwise (· < ·)) (hb : ∀ b ∈ bs, lo ≤ b ∧ b < n) :
    separated lo n (gapsFrom lo n bs) := by
  induction bs generalizing lo with
  | nil => simp [gapsFrom,separated, Nat.add_sub_of_le hl]
  | cons b bs ih =>
    have hh := hb b (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hp
    refine ⟨le_rfl,by omega,?_⟩
    rw [Nat.add_sub_of_le hh.1]
    exact ih _ (by omega) hp.2 (fun c hc =>
      ⟨hp.1 c hc,(hb c (List.mem_cons_of_mem b hc)).2⟩)

private noncomputable def runProduct {Q : ℕ} (R : List (ℕ × ℕ)) (x : ZMod Q) : ℝ :=
  (R.map (fun (b,t) => runSymbol (2^b) (2^t) x)).prod

private theorem product_period {Q : ℕ} [NeZero Q] {J lo n : ℕ} {R : List (ℕ × ℕ)}
    (hv : separated lo n R) (hd : Q ∣ 2^lo*J) (x : ZMod Q) :
    runProduct R (x+(J:ZMod Q)) = runProduct R x := by
  induction R generalizing lo with
  | nil => rfl
  | cons p R ih =>
    obtain ⟨b,t⟩ := p
    obtain ⟨hb,_,hR⟩ := hv
    have lift (c : ℕ) (hc : lo ≤ c) : Q ∣ 2^c*J :=
      hd.trans (mul_dvd_mul_right (pow_dvd_pow _ hc) J)
    have hz : ((2^b:ℕ):ZMod Q)*J = 0 := by
      rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
      exact lift b hb
    change runSymbol _ _ _ * runProduct R _ = runSymbol _ _ _ * runProduct R _
    rw [ih hR (lift _ (by omega))]
    congr 1
    apply Complex.ofReal_injective
    rw [symbol_fourier,symbol_fourier]
    apply sum_congr rfl
    intro k _
    rw [mul_add,mul_assoc (k:ZMod Q) _ (J:ZMod Q),hz,mul_zero,add_zero]

private theorem product_average {Q n lo : ℕ} [NeZero Q] {R : List (ℕ × ℕ)}
    (hv : separated lo n R) (wide : 2^(n+1) ∣ Q) (z : ZMod Q) :
    (∑ x, runProduct R x * runProduct R (x-z)) =
      ((R.map (fun (b,t) => runWeight (2^t) ((2:ℝ)^b*z.val/Q))).prod) * Q := by
  induction R generalizing lo with
  | nil => simp [runProduct,ZMod.card]
  | cons p R ih =>
    obtain ⟨b,t⟩ := p
    obtain ⟨_,hb,hR⟩ := hv
    obtain ⟨J,hJ⟩ := (pow_dvd_pow 2 (by omega : b+t+1 ≤ n+1)).trans wide
    have hQ : J*((2^b)*(2*2^t)) = Q := by
      rw [show 2^b*(2*2^t) = 2^(b+t+1) by rw [pow_succ,pow_add]; ring]
      exact (mul_comm ..).trans hJ.symm
    have hd : Q ∣ 2^(b+t+1)*J := by
      apply dvd_of_eq
      rw [mul_comm,← hQ,pow_succ,pow_add]
      ring
    let T (x : ZMod Q) : ℂ := (runProduct R x : ℂ) * runProduct R (x-z)
    have per (x : ZMod Q) : T (x+J) = T x := by
      simp only [T,add_sub_right_comm x (J:ZMod Q),product_period hR hd]
    have H := run_decouple hQ z T per
    have H' := congrArg Complex.re H
    simp only [T, ← Complex.ofReal_mul, ← Complex.ofReal_sum,Complex.ofReal_re] at H'
    simp only [List.map_cons,List.prod_cons]
    rw [mul_assoc, ← ih hR]
    convert H' using 1
    · apply sum_congr rfl
      intro x _
      change (_ * runProduct R x) * (_ * runProduct R (x-z)) = _
      ring
    · simp only [Nat.cast_pow,Nat.cast_ofNat]

private theorem symbol_bits {Q : ℕ} [NeZero Q] (b t : ℕ) (x : ZMod Q) :
    runSymbol (2^b) (2^t) x =
      ∏ j ∈ Ico b (b+t), |Real.cos (Real.pi*(2:ℝ)^j*x.val/Q)|^2 := by
  induction t with
  | zero => simp [runSymbol,dirichletSum]
  | succ t ih =>
    rw [show b+(t+1) = (b+t)+1 by omega,prod_Ico_succ_top (by omega : b ≤ b+t), ← ih]
    simp only [runSymbol,pow_succ' (2:ℕ) t,norm_kernel_double,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_pow,pow_add]
    have he : Real.pi*2^t*(2^b*x.val/(Q:ℝ)) = Real.pi*(2^b*2^t)*x.val/Q := by ring
    rw [he]
    ring

private theorem product_bits {Q : ℕ} [NeZero Q] {n lo : ℕ} {R : List (ℕ × ℕ)}
    (hv : ValidRunsFrom lo n R) (x : ZMod Q) :
    runProduct R x = ∏ j ∈ runsFinset R, |Real.cos (Real.pi*(2:ℝ)^j*x.val/Q)|^2 := by
  induction R generalizing lo with
  | nil => simp [runsFinset,runProduct]
  | cons p R ih =>
    obtain ⟨b,t⟩ := p
    obtain ⟨_,_,hR⟩ := hv
    have dis : Disjoint (Ico b (b+t)) (runsFinset R) := disjoint_left.mpr (by
      intro j hj h
      exact (mem_Ico.mp hj).2.not_ge (mem_runsFinset_ge hR j h))
    rw [runsFinset,prod_union dis,← symbol_bits,← ih hR]
    rfl

/-- The ordered, nonempty maximal free runs in an `n`-bit register. -/
def maximalFreeRuns (n : ℕ) (E : Finset ℕ) : List (ℕ × ℕ) :=
  (gapsFrom 0 n (E ∩ range n).sort).filter (fun p => p.2 ≠ 0)

/-- The free-bit cosine product on the fourfold grid. The upper two positions
are queried to keep the original mask's free frequencies. -/
noncomputable def oversampledCosProd (n : ℕ) (E : Finset ℕ) (x : ZMod (4*2^n)) : ℝ :=
  freqCosProd (n+2) (E ∪ Ico n (n+2)) x.val

/-- Exact fourfold-grid shifted autocorrelation as a product over maximal free runs. -/
theorem freeRun_shifted_autocorrelation (n : ℕ) (E : Finset ℕ) (z : ZMod (4*2^n)) :
    (4*(2:ℝ)^n)⁻¹ * ∑ x, (oversampledCosProd n E x)^2 * (oversampledCosProd n E (x-z))^2 =
      ((maximalFreeRuns n E).map (fun (b,t) =>
        runWeight (2^t) ((2:ℝ)^b*z.val/(4*2^n)))).prod := by
  let bs := (E ∩ range n).sort
  let R := gapsFrom 0 n bs
  have hp : bs.Pairwise (· < ·) := ((E ∩ range n).sortedLT_sort).pairwise
  have hm : ∀ b ∈ bs, 0 ≤ b ∧ b < n := fun b hb =>
    ⟨Nat.zero_le _,mem_range.mp (mem_inter.mp ((mem_sort (· ≤ ·)).mp hb)).2⟩
  have valid := gapsFrom_valid bs 0 n (Nat.zero_le _) hp hm
  have cover := gapsFrom_runsFinset bs 0 n (Nat.zero_le _) hp hm
  have hs : range (n+2) \ (E ∪ Ico n (n+2)) = runsFinset R := by
    rw [show runsFinset R = range n \ (E ∩ range n) by simpa only [bs,Nat.Ico_zero_eq_range, sort_toFinset] using cover]
    ext i
    simp only [mem_sdiff,mem_range,mem_union,mem_Ico,mem_inter]
    by_cases he : i ∈ E <;> simp [he]
    omega
  have val (x : ZMod (4*2^n)) : (oversampledCosProd n E x)^2 = runProduct R x := by
    rw [oversampledCosProd,freqCosProd, ← prod_pow, hs, product_bits valid]
    apply prod_congr rfl
    intro j hj
    have hj' : j ≤ n+2 := (mem_range.mp (mem_sdiff.mp (hs.symm ▸ hj)).1).le
    have he := pow_sub_mul_pow (2:ℝ) hj'
    apply congrArg (fun y : ℝ => |Real.cos y|^2)
    rw [show ((4*2^n:ℕ):ℝ) = (2:ℝ)^(n+2) by push_cast; ring]
    rw [← he]
    field_simp
  have remove (R' : List (ℕ × ℕ)) :
      ((R'.filter (fun p => p.2 ≠ 0)).map (fun (b,t) =>
        runWeight (2^t) ((2:ℝ)^b*z.val/(4*2^n)))).prod =
      (R'.map (fun (b,t) => runWeight (2^t) ((2:ℝ)^b*z.val/(4*2^n)))).prod := by
    induction R' with
    | nil => rfl
    | cons p R' ih =>
      obtain ⟨b,t⟩ := p
      by_cases ht : t = 0
      · subst t
        have one (w : ℝ) : runWeight 1 w = 1 := by simp [runWeight_eq_dirichlet_sq,dirichletSum]
        simpa only [List.filter_cons, ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,
          ite_false,List.map_cons,List.prod_cons,pow_zero,one,one_mul] using ih
      · rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using ht)]
        simp only [List.map_cons,List.prod_cons,ih]
  simp_rw [val]
  have wide : 2^(n+1) ∣ 4*2^n := ⟨2, by ring⟩
  rw [product_average (separated_gaps bs 0 n (Nat.zero_le _) hp hm) wide]
  push_cast
  rw [maximalFreeRuns,remove]
  rw [mul_comm _ (4*2^n), ← mul_assoc, inv_mul_cancel₀ (by positivity),one_mul]

/-- Odd orders for which at least one nonzero frequency in a prescribed set
hits either triangular lift of the physical Fourier coefficient. -/
noncomputable def excisedFrequencies (n : ℕ) (D : Finset (ZMod (2^(2*n)))) : Finset ℕ :=
  (D.erase 0).biUnion (fun d => (oddOrders n).filter
    (fun r => r ∣ d.val ∨ r ∣ 2^(2*n)-d.val))

/-- A simultaneous frequency excision costs at most two divisor columns per
nonzero residue, including the reflected column. -/
theorem excisedFrequencies_card_le (n : ℕ) (D : Finset (ZMod (2^(2*n)))) :
    excisedFrequencies n D ⊆ oddOrders n ∧
    (excisedFrequencies n D).card ≤ (D.erase 0).card * (2*maxDivisorCount (2^(2*n))) := by
  constructor
  · intro r hr
    obtain ⟨_,_,ht⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp ht).1
  apply card_biUnion_le.trans
  rw [← sum_const_nat (s := D.erase 0) (m := 2*maxDivisorCount (2^(2*n)))
    (f := fun _ => 2*maxDivisorCount (2^(2*n))) (fun _ _ => rfl)]
  apply sum_le_sum
  intro d hd
  have hp := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero d).mp (mem_erase.mp hd).1)
  have hl := ZMod.val_lt d
  have col {b : ℕ} (h : b ∈ Ico 1 (2^(2*n))) :
      ((oddOrders n).filter (fun r => r ∣ b)).card ≤ maxDivisorCount (2^(2*n)) := by
    refine (card_le_card (t := b.divisors) ?_).trans (le_sup (f := fun b : ℕ => b.divisors.card) h)
    intro r hr
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2,(by have := (mem_Ico.mp h).1; omega)⟩
  rw [filter_or,two_mul (maxDivisorCount _)]
  exact (card_union_le ..).trans (add_le_add (col (mem_Ico.mpr ⟨hp,hl⟩))
    (col (mem_Ico.mpr ⟨by omega,by omega⟩)))

/-- After excising a frequency set, the physical and uniform measures agree
on every trigonometric polynomial supported on that set. -/
theorem goodOrder_band_expectation {n r : ℕ} (D : Finset (ZMod (2^(2*n))))
    (hr : r ∈ oddOrders n \ excisedFrequencies n D) (c : ZMod (2^(2*n)) → ℂ) :
    let Q := 2^(2*n)
    let f (y : ZMod Q) := ∑ d ∈ D, c d*phase Q (d*y)
    ∑ y : ZMod Q, (shorOrderLaw (2*n) r y.val : ℂ)*f y = (∑ y, f y)/(Q:ℂ) := by
  intro Q f
  have h (d : ZMod Q) (hd : d ∈ D) :
      shorFourierCoeff (2*n) r d = if d = 0 then 1 else 0 := by
    by_cases hz : d = 0
    · simp [hz,shorFourierCoeff]
    have hh : ¬ (r ∣ d.val ∨ r ∣ Q-d.val) := fun h => (mem_sdiff.mp hr).2
      (mem_biUnion.mpr ⟨d,mem_erase.mpr ⟨hz,hd⟩,mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h⟩⟩)
    change ¬ (r ∣ d.val ∨ r ∣ 2^(2*n)-d.val) at hh
    simp [shorFourierCoeff,hz,(not_or.mp hh).1,(not_or.mp hh).2]
  dsimp only [f]
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := D),sum_div]
  apply sum_congr rfl
  intro d hd
  simp_rw [mul_left_comm (shorOrderLaw (2*n) r _:ℂ), ← mul_sum]
  rw [char_sum,h d hd]
  conv_rhs => arg 1; arg 2; arg 2; ext y; rw [mul_comm d y]
  rw [phase_sum]
  split_ifs <;> simp [Q]

/-- Queried bits in `k` consecutive copies of the block with five free bits
followed by five queried bits, in least-significant-bit-first order. -/
def balancedFiveMask (k : ℕ) : Finset ℕ :=
  ((range k) ×ˢ (Ico 5 10)).image (fun p => 10*p.1+p.2)

/-- Repetition of the balanced five-bit pair is an endpoint obstruction within
the four-block alphabet. Its physical mean chi-square stays above `5/216`. -/
theorem balancedFive_mean_chiSq_lower {k : ℕ} (hk : 0 < k) :
    (5/216 : ℝ) ≤ (1 / ((oddOrders (5*k)).card : ℝ)) *
      ∑ r ∈ oddOrders (5*k), marginalChiSq (2*(5*k)) (shorOrderLaw (2*(5*k)) r)
        (balancedFiveMask k) := by
  apply oddWindow_halfDensity_chiSq_ge_five_over_216 (by omega)
  rw [balancedFiveMask,card_image_of_injOn,card_product,card_range,Nat.card_Ico]
  · omega
  · intro p hp q hq h
    have hp' := mem_Ico.mp (mem_product.mp hp).2
    have hq' := mem_Ico.mp (mem_product.mp hq).2
    change 10*p.1+p.2 = 10*q.1+q.2 at h
    exact Prod.ext (by omega) (by omega)

/-- Frequency box projected to the readout grid for a list of queried blocks.
A block is specified by its least significant bit and its width. -/
def runFrequencyBox {s : ℕ} (m t : ℕ) (R : Fin s → Fin (m+1) × Fin (m+1)) :
    Finset (ZMod (2^m)) :=
  (Fintype.piFinset (fun i =>
    let H : ℤ := 2^((R i).2.val+t)
    Ico (-H) H)).image (fun h => ∑ i, (h i : ZMod (2^m))*2^(m-((R i).1.val+(R i).2.val)))

private theorem box_card {s : ℕ} (m t : ℕ) (R : Fin s → Fin (m+1) × Fin (m+1)) :
    (runFrequencyBox m t R).card ≤ 2^((∑ i, (R i).2.val)+(t+1)*s) := by
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  have size (i : Fin s) : (Ico (-(2:ℤ)^((R i).2.val+t)) (2^((R i).2.val+t))).card =
      2^((R i).2.val+(t+1)) := by
    rw [Int.card_Ico,sub_neg_eq_add, ← two_mul, ← pow_succ']
    exact_mod_cast (show (2:ℕ)^((R i).2.val+t+1) = 2^((R i).2.val+(t+1)) from rfl)
  simp_rw [size,prod_pow_eq_pow_sum,sum_add_distrib]
  simp [Nat.mul_add,mul_comm]

/-- Common excision set for every list of `s` blocks with total width at most
`k`. Zero-width blocks can pad a shorter list. -/
noncomputable def fewRunExcision (n s k t : ℕ) : Finset ℕ :=
  let lists := univ.filter (fun R : Fin s → Fin (2*n+1) × Fin (2*n+1) =>
    (∑ i, (R i).2.val) ≤ k)
  excisedFrequencies n (lists.biUnion (runFrequencyBox (2*n) t))

/-- Finite exceptional-set estimate, with all run-list and divisor factors
explicit. The frequency bandwidth in each block is its radix times `2^t`. -/
theorem fewRunExcision_card_le (n s k t : ℕ) :
    fewRunExcision n s k t ⊆ oddOrders n ∧
      (fewRunExcision n s k t).card ≤
        ((2*n+1)^2)^s * 2^(k+(t+1)*s) * (2 * maxDivisorCount (2^(2*n))) := by
  let L := univ.filter (fun R : Fin s → Fin (2*n+1) × Fin (2*n+1) => (∑ i, (R i).2.val) ≤ k)
  let D := L.biUnion (runFrequencyBox (2*n) t)
  obtain ⟨hsub,hcard⟩ := excisedFrequencies_card_le n D
  refine ⟨hsub,hcard.trans (Nat.mul_le_mul_right _ ?_)⟩
  apply (card_le_card (erase_subset 0 D)).trans
  apply card_biUnion_le.trans
  have bound := sum_le_sum (s := L) (fun R hR => (box_card (2*n) t R).trans
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.add_le_add_right (mem_filter.mp hR).2 _)))
  simp only [sum_const,nsmul_eq_mul] at bound
  apply bound.trans (Nat.mul_le_mul_right _ ?_)
  have h := card_le_univ L
  simpa only [Nat.cast_id,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,sq] using h

private def intervalMasks (m : ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => {∅}
  | s+1 => (((range (m+1) ×ˢ range (m+1)) ×ˢ intervalMasks m s)).image
      (fun p => Ico p.1.1 p.1.2 ∪ p.2)

private theorem interval_count (m s : ℕ) : (intervalMasks m s).card ≤ ((m+1)^2)^s := by
  induction s with
  | zero => simp [intervalMasks]
  | succ s ih =>
    apply card_image_le.trans
    rw [card_product,card_product,card_range,pow_succ',sq]
    exact Nat.mul_le_mul_left _ (by simpa only [sq] using ih)

private theorem interval_repr (m s : ℕ) (F : Finset ℕ) :
    F ∈ intervalMasks m s ↔ ∃ R : List (ℕ × ℕ), R.length ≤ s ∧ F = runsFinset R ∩ range m := by
  induction s generalizing F with
  | zero =>
    constructor
    · intro h
      exact ⟨[],by simp,by simpa [intervalMasks,runsFinset] using h⟩
    · rintro ⟨R,h,rfl⟩
      simp only [Nat.le_zero,List.length_eq_zero_iff] at h
      simp [h,runsFinset,intervalMasks]
  | succ s ih =>
    have cut (a b : ℕ) : Ico a (a+b) ∩ range m = Ico (min a m) (min (a+b) m) := by
      ext i
      simp only [mem_inter,mem_Ico,mem_range]
      omega
    constructor
    · intro h
      obtain ⟨⟨⟨a,b⟩,T⟩,hh,rfl⟩ := mem_image.mp h
      obtain ⟨R,hlen,rfl⟩ := (ih T).mp (mem_product.mp hh).2
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hh).1
      simp only [mem_range] at ha hb
      refine ⟨(a,b-a)::R,by simp; omega,?_⟩
      simp only [runsFinset,union_inter_distrib_right,cut]
      congr 1
      ext i
      simp only [mem_Ico]
      omega
    · rintro ⟨R,hlen,rfl⟩
      cases R with
      | nil =>
        exact mem_image.mpr ⟨((0,0),∅),mem_product.mpr ⟨mem_product.mpr ⟨by simp,by simp⟩,
          (ih ∅).mpr ⟨[],by simp,by simp [runsFinset]⟩⟩,by simp [runsFinset]⟩
      | cons p R =>
        obtain ⟨a,b⟩ := p
        exact mem_image.mpr ⟨((min a m,min (a+b) m),runsFinset R ∩ range m),
          mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (min_le_right ..)),
            mem_range.mpr (Nat.lt_succ_of_le (min_le_right ..))⟩,
          (ih _).mpr ⟨R,by simpa using hlen,rfl⟩⟩,by simp only [runsFinset,union_inter_distrib_right,cut]⟩

private noncomputable def eligibleMasks (n s : ℕ) (gap : ℝ) :=
  (intervalMasks (2*n) s).filter (fun F => (F.card:ℝ) ≤ n-gap)

private noncomputable def intervalEnergy (n s r : ℕ) (gap : ℝ) : ℝ :=
  ∑ F ∈ eligibleMasks n s gap, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F

/-- Odd window orders whose aggregate chi-square over the eligible interval
masks exceeds the square of the TV cutoff, in relative-bias normalization. -/
noncomputable def fewRunBadOrders (n s : ℕ) (gap : ℝ) : Finset ℕ :=
  (oddOrders n).filter (fun r => (2:ℝ)^(-gap/2) < intervalEnergy n s r gap)

/-- One explicit exceptional set works for every union of at most `s` queried
intervals. With `gap = ε * (2*n)` its relative size is at most
`2^(-gap/2)` times the displayed divisor and polynomial factors. Every
surviving order has TV at most `2^(-gap/4)/2` simultaneously. -/
theorem fewRun_goodOrders_simultaneous_tv (n s : ℕ) (gap : ℝ) :
    let E := fewRunBadOrders n s gap
    E ⊆ oddOrders n ∧
      (E.card:ℝ) / (oddOrders n).card ≤
        ((2*n+1:ℕ):ℝ)^(2*s) * (400*((2*n:ℕ)+2:ℝ)^(4*s+4) *
          maxDivisorCount (2^(2*n))) * (2:ℝ)^(-gap/2) ∧
      ∀ r ∈ oddOrders n \ E, ∀ R : List (ℕ × ℕ), R.length ≤ s →
        let F := runsFinset R ∩ range (2*n)
        (F.card:ℝ) ≤ n-gap →
          marginalTV (2*n) (shorOrderLaw (2*n) r) F ≤ (1/2)*(2:ℝ)^(-gap/4) := by
  intro E
  let A := eligibleMasks n s gap
  let W := oddOrders n
  let P : ℝ := 400*((2*n:ℕ)+2:ℝ)^(4*s+4)*maxDivisorCount (2^(2*n))
  let T : ℝ := (2:ℝ)^(-gap/2)
  let X (r : ℕ) (F : Finset ℕ) := marginalChiSq (2*n) (shorOrderLaw (2*n) r) F
  have pos (r F) : 0 ≤ X r F := by unfold X marginalChiSq; positivity
  have tp : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
  have powT : T*T = (2:ℝ)^(-gap) := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; ring_nf
  have hsub : E ⊆ W := filter_subset ..
  refine ⟨hsub,?_,?_⟩
  · have per (F : Finset ℕ) (hF : F ∈ A) :
        (1/(W.card:ℝ)) * ∑ r ∈ W, X r F ≤ P*(T*T) := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hF
      obtain ⟨R,hlen,hR⟩ := (interval_repr _ _ _).mp h1
      have hh := UniformWalshAndHybridBasis.fixedMask_exterior_intervals_mean_chiSq
        (b := 0) (l := 0) (Nat.zero_le n) (hR ▸ inter_subset_right) R (by simpa using hR)
      refine hh.trans ?_
      rw [powT]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (2*n)] : (1:ℝ) ≤ (2*n:ℕ)+2) (by omega)) (by norm_num))
        (Nat.cast_nonneg _)) (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (by positivity) (by dsimp [P]; positivity)
    have hb := sum_le_sum per
    simp only [← mul_sum,sum_const,nsmul_eq_mul] at hb
    rw [sum_comm (s := A) (t := W)] at hb
    have hmark : (E.card:ℝ)*T ≤ ∑ r ∈ W, intervalEnergy n s r gap := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum fun r hr => (mem_filter.mp hr).2.le).trans
        (sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => sum_nonneg (fun F _ => pos r F)))
    have hscale := (mul_le_mul_of_nonneg_left hmark (by positivity : 0 ≤ 1/(W.card:ℝ))).trans hb
    have hc : (A.card:ℝ) ≤ ((2*n+1:ℕ):ℝ)^(2*s) := by
      exact_mod_cast ((card_le_card (filter_subset ..)).trans (interval_count (2*n) s)).trans_eq
        (pow_mul (2*n+1) 2 s).symm
    apply le_of_mul_le_mul_right (a := T) _ tp
    calc
      _ = (1/(W.card:ℝ)) * ((E.card:ℝ)*T) := by dsimp only [W]; ring
      _ ≤ (A.card:ℝ)*(P*(T*T)) := hscale.trans_eq (by ring)
      _ ≤ ((2*n+1:ℕ):ℝ)^(2*s)*(P*(T*T)) := mul_le_mul_of_nonneg_right hc (by dsimp [P]; positivity)
      _ = _ := by dsimp only [P,T]; ring
  · intro r hr R hlen F hF
    have hm : F ∈ A := mem_filter.mpr ⟨(interval_repr _ _ F).mpr ⟨R,hlen,rfl⟩,hF⟩
    have hx : X r F ≤ intervalEnergy n s r gap := single_le_sum (fun G _ => pos r G) hm
    have cut : intervalEnergy n s r gap ≤ T := le_of_not_gt
      (fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h⟩))
    apply (marginalTV_le_half_sqrt_chiSq ..).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),show -gap/4 + -gap/4 = -gap/2 by ring]
    exact hx.trans cut

private noncomputable def bandPolynomial {Q : ℕ} [NeZero Q] (K : ℕ)
    (c : ℕ → ℂ) (x : ZMod Q) : ℂ := ∑ i ∈ range K, c i * phase Q (i*x)

private theorem sample_band {n r : ℕ} (hr : 0 < r) (hu : r ≤ 2^n)
    (x : ZMod (2^(2*n))) (c : ℕ → ℂ) :
    ∑ l ∈ range (2^n), ‖bandPolynomial (Q := 2^(2*n)) (2*2^n) c (x-(l:ZMod (2^(2*n)))*r)‖^2 ≤
      (2*(Real.pi^2*(2^(2*n):ℕ)/(4*r))) * ∑ i ∈ range (2*2^n), ‖c i‖^2 := by
  let M := 2^n
  let Q := 2^(2*n)
  let C : ℝ := Real.pi^2*Q/(4*r)
  have pack : M*r ≤ Q := (Nat.mul_le_mul_left M hu).trans_eq (square_grid n).symm
  have half (b : ℕ → ℂ) : ∑ l ∈ range M, ‖bandPolynomial (Q := 2^(2*n)) M b (x-(l:ZMod (2^(2*n)))*r)‖^2 ≤
      C * ∑ i ∈ range M, ‖b i‖^2 := by
    let a (i : ℕ) := b i * phase Q (i*x)
    have term (l i : ℕ) :
        b i * phase Q (i*(x-(l:ZMod (2^(2*n)))*r)) = a i * rowTone n l (r*i) := by
      rw [← grid_tone]
      dsimp only [a]
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      push_cast
      ring
    have h := sampling_half (M := M) hr (Nat.two_pow_pos (2*n)) pack (range M)
      (fun i hi => (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hr).trans_le
        (by rw [mul_comm r M]; exact pack)) a
    have ht (l : ℕ) : bandPolynomial (Q := Q) M b (x-(l:ZMod Q)*r) =
        ∑ i ∈ range M, a i*rowTone n l (r*i) := sum_congr rfl (fun i _ => term l i)
    simp_rw [ht]
    simpa only [rowTone,Nat.cast_mul,C,Q,a,norm_mul,grid_character_norm,mul_one] using h
  let b (j : ℕ) := c (M+j)
  have split (y : ZMod Q) : bandPolynomial (Q := 2^(2*n)) (2*M) c y =
      bandPolynomial (Q := 2^(2*n)) M c y + phase Q (M*y)*bandPolynomial (Q := 2^(2*n)) M b y := by
    unfold bandPolynomial
    rw [two_mul,sum_range_add,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    simp only [b,Nat.cast_add,add_mul,AddChar.map_add_eq_mul]
    ring
  have point (l : ℕ) :
      ‖bandPolynomial (Q := 2^(2*n)) (2*M) c (x-(l:ZMod (2^(2*n)))*r)‖^2 ≤
      2*(‖bandPolynomial (Q := 2^(2*n)) M c (x-(l:ZMod (2^(2*n)))*r)‖^2+‖bandPolynomial (Q := 2^(2*n)) M b (x-(l:ZMod (2^(2*n)))*r)‖^2) := by
    rw [split]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans ?_
    rw [norm_mul,grid_character_norm,one_mul]
    nlinarith only [sq_nonneg (‖bandPolynomial (Q := 2^(2*n)) M c (x-(l:ZMod (2^(2*n)))*r)‖-‖bandPolynomial (Q := 2^(2*n)) M b (x-(l:ZMod (2^(2*n)))*r)‖)]
  have h := sum_le_sum (s := range M) (fun l _ => point l)
  rw [← mul_sum,sum_add_distrib] at h
  apply h.trans
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (half c) (half b)) (by norm_num : (0:ℝ) ≤ 2)
  refine h₂.trans_eq ?_
  change _ = (2*C) * ∑ i ∈ range (2*M), ‖c i‖^2
  rw [two_mul M,sum_range_add]
  dsimp only [b]
  ring

private theorem sample_stride {n r B : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (hB : B = 1 ∨ B = 2^n) (x : ZMod (2^(2*n))) (c : ℕ → ℂ) :
    ∑ l ∈ range (2^n), ‖bandPolynomial (Q := 2^(2*n)) (2*2^n) c (x-(l:ZMod (2^(2*n)))*r*B)‖^2 ≤
      (10*(2^n:ℕ)) * ∑ i ∈ range (2*2^n), ‖c i‖^2 := by
  let M := 2^n
  let Q := 2^(2*n)
  obtain ⟨rp,half,hu,cop⟩ := window hn hr
  have small (d : ℕ) (hd : 0 < d) (hd₁ : d ≤ M) (hd₂ : M ≤ 2*d) :
      ∑ l ∈ range M, ‖bandPolynomial (Q := 2^(2*n)) (2*M) c (x-(l:ZMod Q)*d)‖^2 ≤
      (10*(M:ℝ))*∑ i ∈ range (2*M), ‖c i‖^2 := by
    apply (sample_band hd hd₁ x c).trans
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
    have hq : (Q:ℝ) = (M:ℝ)*M := by exact_mod_cast square_grid n
    have hh : (M:ℝ) ≤ 2*d := by exact_mod_cast hd₂
    change 2*(Real.pi^2*(Q:ℝ)/(4*d)) ≤ _
    rw [mul_div_assoc',div_le_iff₀ (by positivity),hq]
    nlinarith only [mul_le_mul_of_nonneg_right pi_square_lt_ten.le
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Nat.cast_nonneg M)),
      mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg M)]
  rcases hB with rfl | rfl
  · simp only [Nat.cast_one,mul_one]
    exact small _ rp hu half
  let f (t : ZMod M) := ‖bandPolynomial (Q := 2^(2*n)) (2*M) c (x-(t.val:ZMod Q)*M)‖^2
  have scale (t : ℕ) : (((t:ZMod M).val:ℕ):ZMod Q)*M = (t:ZMod Q)*M := by
    rw [ZMod.val_natCast]
    have hz : (M:ZMod Q)*M = 0 := by rw [← Nat.cast_mul, ← square_grid n,ZMod.natCast_self]
    have ht := congrArg (Nat.cast (R := ZMod Q)) (Nat.mod_add_div t M)
    push_cast at ht
    rw [← ht,add_mul]
    linear_combination -(t/M:ℕ)*hz
  let u := ZMod.unitOfCoprime r cop.symm
  have perm := Equiv.sum_comp u.mulRight f
  change (∑ t : ZMod M, f (t*(u:ZMod M))) = ∑ t : ZMod M, f t at perm
  rw [grid_sum,grid_sum f] at perm
  simp only [u,ZMod.coe_unitOfCoprime,f] at perm
  have scaled (i : ℕ) : (((((i:ZMod M)*r).val):ℕ):ZMod Q)*M = (i:ZMod Q)*r*M := by
    simpa only [Nat.cast_mul] using scale (i*r)
  simp only [scaled,scale] at perm
  change (∑ l ∈ range M, ‖bandPolynomial (Q := 2^(2*n)) (2*M) c (x-(l:ZMod Q)*r*M)‖^2) ≤ _
  rw [perm]
  exact small _ (Nat.two_pow_pos _) le_rfl (by omega)

private theorem sample_returns {n r B : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (hB : B = 1 ∨ B = 2^n) (c : ℕ → ℂ) :
    ∑ h ∈ returnWindow (2^(2*n)) r, ‖bandPolynomial (Q := 2^(2*n)) (2*2^n) c ((h:ZMod (2^(2*n)))*r*B)‖^2 ≤
      (40*(2^n:ℕ)) * ∑ i ∈ range (2*2^n), ‖c i‖^2 := by
  let M := 2^n
  let Q := 2^(2*n)
  let H := returnWindow Q r
  let f (h : ℤ) := ‖bandPolynomial (Q := 2^(2*n)) (2*M) c ((h:ZMod Q)*(r:ZMod Q)*(B:ZMod Q))‖^2
  let emb (i : ℕ) : ℤ := 2*M-i
  have inj : Function.Injective emb := fun a b h => by simpa [emb] using h
  have incl : H ⊆ (range (4*M)).image emb := by
    intro h hh
    obtain ⟨hp,hl,_,_⟩ := window hn hr
    obtain ⟨a,b⟩ := abs_lt.mp (mem_filter.mp hh).2
    have upper : (Q:ℤ) ≤ (2*(M:ℤ))*r := by
      have hh' := Nat.mul_le_mul_left M hl
      rw [← square_grid n] at hh'
      change Q ≤ M*(2*r) at hh'
      exact_mod_cast (by nlinarith only [hh'] : Q ≤ 2*M*r)
    have rr : (0:ℤ) < r := by exact_mod_cast hp
    have lo : -(2*(M:ℤ)) < h := by
      apply (mul_lt_mul_iff_of_pos_right rr).mp
      linarith only [upper,a]
    have hi : h < 2*(M:ℤ) := lt_of_mul_lt_mul_right (b.trans_le upper) rr.le
    let i := (2*(M:ℤ)-h).toNat
    have e : (i:ℤ) = 2*M-h := Int.toNat_of_nonneg (by omega)
    refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    dsimp only [emb]
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := f) incl (fun _ _ _ => sq_nonneg _)
  rw [sum_image inj.injOn,sum_blocks, sum_comm] at h
  apply h.trans
  have block (j : ℕ) : ∑ a ∈ range M, f (emb (a+j*M)) ≤
      (10*(M:ℝ))*∑ i ∈ range (2*M), ‖c i‖^2 := by
    let x : ZMod Q := (2*M-(j:ZMod Q)*M)*r*B
    have arg (i : ℕ) : (emb (i+j*M):ZMod Q)*r*B = x-i*r*B := by
      dsimp [x,emb]
      push_cast
      ring
    dsimp only [f]
    simp_rw [arg]
    exact sample_stride hn hr hB x c
  have bound := sum_le_sum (s := range 4) (fun j _ => block j)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at bound
  exact bound.trans_eq (by dsimp [M]; push_cast; ring)

open private bitAverage wave avg_sum_phase norm_bitAverage from ShorResearch.ReadoutPhaseTransition
open private sum_two_pow_lt_of_subset_range from ShorResearch.ScatteredReadout
open private phase_parseval from ShorResearch.SignedShellOperator

/-- Normalized additive Fourier polynomial of the free binary digits in a set. -/
noncomputable def digitSymbol {Q : ℕ} [NeZero Q] (S : Finset ℕ) (x : ZMod Q) : ℂ :=
  bitAverage S (phase Q x)

private theorem digit_symbol_sq {Q : ℕ} [NeZero Q] (S : Finset ℕ) (x : ZMod Q) :
    ‖digitSymbol S x‖^2 = ∏ j ∈ S, |Real.cos (Real.pi*(2:ℝ)^j*x.val/Q)|^2 := by
  simp only [digitSymbol,bitAverage,norm_prod, ← prod_pow]
  apply prod_congr rfl
  intro j _
  have h := symbol_bits (Q := Q) j 1 x
  simp only [pow_one,Nat.Ico_succ_singleton,prod_singleton] at h
  rw [← h,runSymbol,dirichlet_geom,tone_grid]
  simp [sum_range_succ, ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,div_pow]

private theorem digit_polynomial {Q n : ℕ} [NeZero Q] (S : Finset ℕ) (hS : S ⊆ range n)
    (z : ZMod Q) : ∃ c : ℕ → ℂ, ∀ x : ZMod Q,
      digitSymbol S x * digitSymbol S (x-z) = bandPolynomial (2*2^n) c x := by
  let K : ℂ := 2^S.card
  have kn : K ≠ 0 := pow_ne_zero _ (by norm_num)
  let J := S.powerset
  let D (s : Finset ℕ) := ∑ j ∈ s, 2^j
  let k (p : Finset ℕ × Finset ℕ) := D p.1+D p.2
  let w (p : Finset ℕ × Finset ℕ) := phase Q (-(D p.2*z))/K^2
  let T := J ×ˢ J
  let c (i : ℕ) := ∑ p ∈ T.filter (fun p => k p = i), w p
  refine ⟨c,fun x => ?_⟩
  have ex (y : ZMod Q) : digitSymbol S y = (∑ s ∈ J, phase Q (D s*y))/K := by
    apply (eq_div_iff kn).mpr
    rw [mul_comm]
    change 2^S.card * bitAverage S (phase Q y) = _
    rw [← avg_sum_phase]
    apply sum_congr rfl
    intro s _
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  have lim (p : Finset ℕ × Finset ℕ) (hp : p ∈ T) : k p ∈ range (2*2^n) := by
    have bound (s : Finset ℕ) (hs : s ∈ J) : D s < 2^n :=
      sum_two_pow_lt_of_subset_range ((mem_powerset.mp hs).trans hS)
    exact mem_range.mpr (by dsimp only [k]; have := bound _ (mem_product.mp hp).1
                            have := bound _ (mem_product.mp hp).2; omega)
  rw [ex,ex,div_mul_div_comm, ← sq, sum_mul_sum, ← sum_product',sum_div,bandPolynomial]
  change (∑ p ∈ T, _) = _
  rw [← sum_fiberwise_of_maps_to (g := k) lim]
  apply sum_congr rfl
  intro i _
  rw [show c i = _ from rfl,sum_mul]
  apply sum_congr rfl
  intro p hp
  have e := (mem_filter.mp hp).2
  rw [← e]
  simp only [k,w,Nat.cast_add,← mul_div_right_comm, ← AddChar.map_add_eq_mul]
  congr 2
  ring

private theorem band_parseval {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℂ) :
    ∑ x : ZMod (2^(2*n)), ‖bandPolynomial (2*2^n) c x‖^2 =
      (2^(2*n):ℕ)*∑ i ∈ range (2*2^n), ‖c i‖^2 := by
  let Q := 2^(2*n)
  let K := 2*2^n
  have inc : range K ⊆ range Q := range_mono (by
    rw [show K = 2^(n+1) by dsimp [K]; rw [pow_succ']]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  have h := phase_parseval (Nat.two_pow_pos (2*n)) (range K) inc c
  rw [← Equiv.sum_comp (Equiv.neg (ZMod Q)) (fun x => ‖bandPolynomial K c x‖^2),grid_sum]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro y _
  change ‖∑ i ∈ range K, c i*phase Q (i*(-(y:ZMod Q)))‖^2 = _
  congr 2
  apply sum_congr rfl
  intro i _
  rw [mul_neg,mul_comm (i:ZMod Q), ← Nat.cast_mul,grid_tone]
  rfl

/-- Autocorrelation contribution from the free runs at a shift measured in cycles. -/
noncomputable def freeRunWeight (n : ℕ) (E : Finset ℕ) (z : ℝ) : ℝ :=
  ((maximalFreeRuns n E).map (fun (b,t) => runWeight (2^t) ((2:ℝ)^b*z))).prod

private theorem mask_average {n Q : ℕ} [NeZero Q] (wide : 2^(n+1) ∣ Q)
    (E : Finset ℕ) (z : ZMod Q) :
    (∑ x : ZMod Q, ‖digitSymbol (range n \ E) x * digitSymbol (range n \ E) (x-z)‖^2) =
      freeRunWeight n E (z.val/(Q:ℝ)) * Q := by
  let bs := (E ∩ range n).sort
  let R := gapsFrom 0 n bs
  have hp : bs.Pairwise (· < ·) := ((E ∩ range n).sortedLT_sort).pairwise
  have hm : ∀ b ∈ bs, 0 ≤ b ∧ b < n := fun b hb =>
    ⟨Nat.zero_le _,mem_range.mp (mem_inter.mp ((mem_sort (· ≤ ·)).mp hb)).2⟩
  have valid := gapsFrom_valid bs 0 n (Nat.zero_le _) hp hm
  have cover : runsFinset R = range n \ E := by
    have h := gapsFrom_runsFinset bs 0 n (Nat.zero_le _) hp hm
    simpa only [R,bs,Nat.Ico_zero_eq_range,sort_toFinset,sdiff_inter_self_right] using h
  have bits (x : ZMod Q) : ‖digitSymbol (range n \ E) x‖^2 = runProduct R x := by
    rw [digit_symbol_sq,← cover]
    exact (product_bits valid x).symm
  simp only [norm_mul,mul_pow,bits]
  rw [product_average (R := R) (separated_gaps bs 0 n (Nat.zero_le _) hp hm) wide]
  apply congrArg (· * (Q:ℝ))
  let f (p : ℕ × ℕ) := runWeight (2^p.2) ((2:ℝ)^p.1*(z.val/(Q:ℝ)))
  simp only [mul_div_assoc]
  change (R.map f).prod = ((R.filter (fun p => p.2 ≠ 0)).map f).prod
  generalize R = R'
  induction R' with
  | nil => rfl
  | cons p R' ih =>
    obtain ⟨b,t⟩ := p
    by_cases ht : t = 0
    · subst t
      have one : f (b,0) = 1 := by simp [f,runWeight_eq_dirichlet_sq,dirichletSum]
      simp [one,ih]
    · rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using ht)]
      simp only [List.map_cons,List.prod_cons,ih]

/-- At a fixed shift, either half-register product sampled on all signed
returns costs at most forty times the half-grid size times its exact run weight.
The two strides select the lower and upper register coordinates. -/
theorem fixedDifference_halfSampling {n r B : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (hB : B = 1 ∨ B = 2^n) (E : Finset ℕ) (z : ZMod (2^(2*n))) :
    let Q := 2^(2*n)
    ∑ h ∈ returnWindow Q r,
      ‖digitSymbol (Q := Q) (range n \ E) ((h:ZMod Q)*(r:ZMod Q)*(B:ZMod Q)) *
        digitSymbol (Q := Q) (range n \ E) ((h:ZMod Q)*(r:ZMod Q)*(B:ZMod Q)-z)‖^2 ≤
      (40*(2^n:ℕ))*freeRunWeight n E (z.val/(Q:ℝ)) := by
  intro Q
  obtain ⟨c,hc⟩ := digit_polynomial (range n \ E) sdiff_subset z
  have wide : 2^(n+1) ∣ Q := pow_dvd_pow 2 (by omega : n+1 ≤ 2*n)
  have eqn := mask_average wide E z
  simp_rw [hc] at eqn ⊢
  rw [band_parseval hn] at eqn
  rw [mul_comm (freeRunWeight ..)] at eqn
  exact (sample_returns hn hr hB c).trans_eq (by rw [mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (Nat.two_pow_pos (2*n)).ne') eqn])

/-- At the antiperiod order, the leading bits of the two outer blocks are
opposite at every nonzero floor peak. The multiplier one attains the stated
lattice separation. -/
theorem antiperiod_floor_opposite_bits {w : ℕ} (hw : 2 ≤ w) :
    let b := 2^w
    let r := b^2-b+1
    circDist (b^2) r = b-1 ∧ ∀ j, 0 < j → j < r →
      (b^4*j/r).testBit (4*w-1) ≠ (b^4*j/r).testBit (w-1) := by
  intro b r
  have big : 4 ≤ b := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
  have ar : r+b = b^2+1 := by
    dsimp only [r]
    have : b ≤ b^2 := by nlinarith
    omega
  constructor
  · rw [circDist,Nat.mod_eq_of_lt (by omega : r < b^2)]
    have : b-1 ≤ r := by nlinarith [Nat.sub_le b 1]
    omega
  · intro j hj hjr
    let y := b^4*j/r
    have comp : y/b^3+y%b = b-1 := (antiperiod_floor_blocks_complement hw).2.2.2 j hj hjr
    let H := 2^(w-1)
    have hH : H*2 = b := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ w)]
    have bit (t : ℕ) (ht : t < b) : t.testBit (w-1) = decide (H ≤ t) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      congr 1
      have bound : t/H < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
      rw [Nat.mod_eq_of_lt bound]
      apply propext
      have e : 1 ≤ t/H ↔ H ≤ t := Nat.one_le_div_iff (Nat.two_pow_pos (w-1))
      omega
    have bh : (y/b^3).testBit (w-1) = y.testBit (4*w-1) := by
      rw [show b^3 = 2^(3*w) by dsimp [b]; rw [mul_comm 3 w,pow_mul],
        Nat.testBit_div_two_pow,show w-1+3*w = 4*w-1 by omega]
    have bl : (y%b).testBit (w-1) = y.testBit (w-1) := by
      simp [b,Nat.testBit_mod_two_pow,show w-1 < w by omega]
    change y.testBit _ ≠ y.testBit _
    rw [← bh,← bl,bit (y/b^3) (by omega),bit (y%b) (Nat.mod_lt _ (by omega))]
    by_cases h : H ≤ y/b^3
    · simp [h,show ¬ H ≤ y%b by omega]
    · simp [h,show H ≤ y%b by omega]

open private marginal_signed norm_returnCoeff character_second_moment returnCoeff tri wave_sub window_mem
  from ShorResearch.ReadoutPhaseTransition

private theorem phase_int_grid (m : ℕ) (d : ℤ) : phase (2^m) (d:ZMod (2^m)) = wave m d := by
  obtain ⟨a,rfl | rfl⟩ := Int.eq_nat_or_neg d
  · simp [wave,phase_nat]
  · simp [wave,phase_neg_nat,neg_div]

private theorem physical_gram {m r : ℕ} (hr : 0 < r) (F : Finset ℕ) (hF : F ⊆ range m) :
    let Q := 2^m
    let H := (returnWindow Q r).erase 0
    let A (i : ℤ) := ‖digitSymbol (Q := Q) (range m \ F) ((i:ZMod Q)*r)‖
    let B (i : ℤ) := ‖digitSymbol (Q := Q) F ((i:ZMod Q)*r)‖
    marginalChiSq m (shorOrderLaw m r) F ≤ ∑ i ∈ H, ∑ j ∈ H, A i * A j * B (i-j) := by
  intro Q H A B
  let c := returnCoeff m r F
  let z (i : ℤ) := wave m (i*r)
  have ret (i : ℤ) (hi : i ∈ H) : ‖c i‖ ≤ A i := by
    dsimp only [c,A,digitSymbol]
    rw [show (i:ZMod Q)*r = ((i*(r:ℤ):ℤ):ZMod Q) by push_cast; rfl,phase_int_grid,norm_bitAverage,
      norm_returnCoeff F hi,aSeq,ite_eq_left hi]
    apply mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _)
    unfold tri
    exact sub_le_self _ (by positivity)
  have ker (i j : ℤ) : ‖bitAverage F (z i * starRingEnd ℂ (z j))‖ = B (i-j) := by
    dsimp only [z,B,digitSymbol]
    rw [← wave_sub,← sub_mul, ← phase_int_grid]
    push_cast
    rfl
  have ord : 0 < orderOf (generator r) := by rwa [generator_order]
  have he : (2:ℝ)^F.card * marginalChiSq m (shorOrderLaw m r) F =
      ∑ V ∈ F.powerset, (∑ i ∈ H, c i * z i ^ (∑ j ∈ V, 2^j)).re^2 := by
    simp only [marginalChiSq,mul_sum]
    apply sum_congr rfl
    intro V hV
    have s := marginal_signed (generator r) ord F hF (mem_powerset.mp hV)
    rw [generator_order] at s
    rw [← s]
    dsimp only [shorOrderLaw]
    rw [inv_pow]
    field_simp
  have hg := le_of_mul_le_mul_left (he.trans_le (character_second_moment F H c z))
    (by positivity : (0:ℝ) < 2^F.card)
  apply hg.trans
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  rw [ker]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (ret i hi) (ret j hj) (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)

/-- Queried positions in the upper register in local, least-significant-bit coordinates. -/
def upperMask (n : ℕ) (F : Finset ℕ) := (range n).filter (fun j => n+j ∈ F)

private theorem symbol_split {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2*n))
    (x : ZMod (2^(2*n))) :
    digitSymbol S x = digitSymbol (S ∩ range n) x * digitSymbol (upperMask n S) (x*2^n) := by
  let L := S ∩ range n
  let U := upperMask n S
  let shift (j : ℕ) := n+j
  have dis : Disjoint L (U.image shift) := by
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    have := mem_range.mp (mem_inter.mp hj).2
    dsimp [shift] at this
    omega
  have decomp : S = L ∪ U.image shift := by
    ext j
    constructor
    · intro hj
      by_cases hjn : j < n
      · exact mem_union_left _ (mem_inter.mpr ⟨hj,mem_range.mpr hjn⟩)
      · have h := mem_range.mp (hS hj)
        have e : shift (j-n) = j := by dsimp [shift]; omega
        exact mem_union_right _ (mem_image.mpr ⟨j-n,mem_filter.mpr
          ⟨mem_range.mpr (by omega),by change shift (j-n) ∈ S; rwa [e]⟩,e⟩)
    · intro hj
      rcases mem_union.mp hj with h | h
      · exact (mem_inter.mp h).1
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hk).2
  change digitSymbol S x = digitSymbol L x * digitSymbol U (x*2^n)
  simp only [digitSymbol,bitAverage]
  conv_lhs => rw [decomp,prod_union dis,prod_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
  congr 1
  apply prod_congr rfl
  intro j _
  simp only [pow_add, ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring_nf

private theorem free_split {n : ℕ} (F : Finset ℕ) (x : ZMod (2^(2*n))) :
    digitSymbol (range (2*n) \ F) x =
      digitSymbol (range n \ F) x * digitSymbol (range n \ upperMask n F) (x*2^n) := by
  rw [symbol_split sdiff_subset]
  have low : (range (2*n) \ F) ∩ range n = range n \ F := by
    ext j
    simp only [mem_inter,mem_sdiff,mem_range]
    grind
  have high : upperMask n (range (2*n) \ F) = range n \ upperMask n F := by
    ext j
    simp only [upperMask,mem_filter,mem_sdiff,mem_range]
    grind
  rw [low,high]

private theorem free_weight_nonneg (n : ℕ) (E : Finset ℕ) (z : ℝ) :
    0 ≤ freeRunWeight n E z := by
  apply List.prod_nonneg
  intro a ha
  obtain ⟨⟨b,t⟩,_,rfl⟩ := List.mem_map.mp ha
  exact runWeight_nonneg .. 

/-- Queried-bit Fourier magnitude times the square root of the exact free-run
autocorrelation, evaluated at one point of a finite cyclic grid. -/
noncomputable def runDifferenceFactor {Q : ℕ} [NeZero Q] (n : ℕ) (E : Finset ℕ) (z : ZMod Q) : ℝ :=
  ‖digitSymbol (E ∩ range n) z‖ * Real.sqrt (freeRunWeight n E (z.val/(Q:ℝ)))

private theorem fixed_lag {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (F : Finset ℕ) (hF : F ⊆ range (2*n)) (u : ℤ) :
    let Q := 2^(2*n)
    let z := (u:ZMod Q)*r
    let A (i : ℤ) := ‖digitSymbol (Q := Q) (range (2*n) \ F) ((i:ZMod Q)*r)‖
    ‖digitSymbol F z‖ * (∑ i ∈ (returnWindow Q r).erase 0, A i * A (i-u)) ≤
      (40*(2^n:ℕ)) * (runDifferenceFactor n F z * runDifferenceFactor n (upperMask n F) (z*2^n)) := by
  intro Q z A
  let M := 2^n
  let H := (returnWindow Q r).erase 0
  let s (B : ℕ) (E : Finset ℕ) (i : ℤ) :=
    ‖digitSymbol (Q := Q) (range n \ E) ((i:ZMod Q)*r*B) *
      digitSymbol (Q := Q) (range n \ E) ((i:ZMod Q)*r*B-z*B)‖
  let W (B : ℕ) (E : Finset ℕ) := freeRunWeight n E ((z*(B:ZMod Q)).val/(Q:ℝ))
  let C : ℝ := 40*(M:ℝ)
  have cp : 0 ≤ C := by dsimp [C]; positivity
  have bound (B : ℕ) (hb : B = 1 ∨ B = M) (E : Finset ℕ) :
      ∑ i ∈ H, (s B E i)^2 ≤ C*W B E :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => sq_nonneg _)).trans
      (fixedDifference_halfSampling hn hr hb E (z*B))
  let U := upperMask n F
  have pair (i : ℤ) : A i * A (i-u) = s 1 F i * s M U i := by
    simp only [A,free_split,norm_mul,s,Nat.cast_one,mul_one,Int.cast_sub,z,sub_mul,
      M,Nat.cast_pow,Nat.cast_ofNat,U]
    ring
  have cs := (Real.sum_mul_le_sqrt_mul_sqrt H (s 1 F) (s M U)).trans
    (mul_le_mul (Real.sqrt_le_sqrt (bound _ (Or.inl rfl) F))
      (Real.sqrt_le_sqrt (bound _ (Or.inr rfl) U)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simp only [Real.sqrt_mul cp] at cs
  have subU : upperMask n F ∩ range n = upperMask n F := inter_eq_left.mpr (filter_subset ..)
  have alg (a b x y : ℝ) : (a*b)*(Real.sqrt C*x*(Real.sqrt C*y)) = C*(a*x*(b*y)) := by
    calc _ = (Real.sqrt C*Real.sqrt C)*(a*x*(b*y)) := by ring
         _ = _ := by rw [Real.mul_self_sqrt cp]
  simp_rw [pair]
  apply (mul_le_mul_of_nonneg_left cs (norm_nonneg _)).trans_eq
  rw [symbol_split hF,norm_mul]
  simp only [runDifferenceFactor,subU,W,Nat.cast_one,mul_one,M,Nat.cast_pow,Nat.cast_ofNat,U]
  unfold C Q M at *
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using alg ‖digitSymbol (F ∩ range n) z‖
    ‖digitSymbol (upperMask n F) (z*2^n)‖ (Real.sqrt (freeRunWeight n F (z.val/(2:ℝ)^(2*n))))
    (Real.sqrt (freeRunWeight n (upperMask n F) ((z*2^n).val/(2:ℝ)^(2*n))))

private theorem separate_lags {Q r : ℕ} (hr : 0 < r) (A B : ℤ → ℝ)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) (h0 : B 0 = 1) :
    let H := (returnWindow Q r).erase 0
    let U := (returnWindow (2*Q) r).erase 0
    ∑ i ∈ H, ∑ j ∈ H, A i*A j*B (i-j) ≤
      (∑ i ∈ H, A i^2) + ∑ u ∈ U, B u * ∑ i ∈ H, A i*A (i-u) := by
  intro H U
  have row (i : ℤ) (hi : i ∈ H) :
      ∑ j ∈ H, A i*A j*B (i-j) ≤ A i^2 + ∑ u ∈ U, B u*(A i*A (i-u)) := by
    let V := (H.erase i).image (fun j => i-j)
    have inc : V ⊆ U := by
      intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      refine mem_erase.mpr ⟨sub_ne_zero.mpr (mem_erase.mp hj).1.symm,window_mem hr ?_⟩
      obtain ⟨a,b⟩ := abs_lt.mp (mem_filter.mp (mem_erase.mp hi).2).2
      obtain ⟨d,e⟩ := abs_lt.mp (mem_filter.mp (mem_erase.mp (mem_erase.mp hj).2).2).2
      rw [sub_mul,abs_lt]
      push_cast
      constructor <;> linarith
    rw [← add_sum_erase H _ hi,sub_self,h0,mul_one,sq]
    apply add_le_add_right
    have h := sum_le_sum_of_subset_of_nonneg (f := fun u => B u*(A i*A (i-u))) inc
      (fun u _ _ => mul_nonneg (hb _) (mul_nonneg (ha _) (ha _)))
    rw [sum_image (fun a _ b _ e => sub_right_inj.mp e)] at h
    simpa only [sub_sub_cancel,mul_comm (B _)] using h
  have h := sum_le_sum row
  rw [sum_add_distrib,sum_comm (t := U)] at h
  simpa only [← mul_sum] using h

private theorem order_lift_nonzero {n r : ℕ} (hr : r ∈ oddOrders n) {h : ℤ}
    (hh : h ∈ (returnWindow (2*2^(2*n)) r).erase 0) :
    (h:ZMod (2^(2*n)))*(r:ZMod (2^(2*n))) ≠ 0 := by
  let Q := 2^(2*n)
  let d := h*(r:ℤ)
  have hp : 1 < r := (Nat.one_le_two_pow).trans_lt (mem_Ioc.mp (mem_filter.mp hr).1).1
  have hn : ¬ r ∣ Q := fun e => (by omega : r ≠ 1)
    (Nat.eq_one_of_dvd_coprimes ((mem_filter.mp hr).2.coprime_two_right.pow_right (2*n)) dvd_rfl e)
  have pos : 0 < d.natAbs := Int.natAbs_pos.mpr
    (mul_ne_zero (mem_erase.mp hh).1 (by exact_mod_cast (show r ≠ 0 by omega)))
  have bound := (mem_filter.mp (mem_erase.mp hh).2).2
  rw [← Int.natCast_natAbs] at bound
  have lt : d.natAbs < 2*Q := by exact_mod_cast bound
  intro hz
  have zero : (d:ZMod Q) = 0 := by simpa only [d,Int.cast_mul,Int.cast_natCast] using hz
  have div : Q ∣ d.natAbs := by
    rw [← Int.ofNat_dvd_left]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
  have eqn : d.natAbs = Q := by
    obtain ⟨t,ht⟩ := div
    have tpos : 0 < t := by by_contra! e; simp [show t=0 by omega] at ht; omega
    have small : t < 2 := by rw [ht,mul_comm Q t] at lt; exact Nat.lt_of_mul_lt_mul_right lt
    simpa [show t=1 by omega] using ht
  apply hn
  rw [← eqn]
  simp [d,Int.natAbs_mul]

private theorem mean_returns {n : ℕ} (f : ZMod (2^(2*n)) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let Q := 2^(2*n)
    ∑ r ∈ oddOrders n, ∑ h ∈ (returnWindow (2*Q) r).erase 0, f ((h:ZMod Q)*(r:ZMod Q)) ≤
      (4*(maxDivisorCount (2*Q):ℝ))*∑ d ∈ range Q, f d := by
  intro Q
  let N := 2*Q
  let t (i : ℕ) := ((i:ℤ)-(N:ℤ)).natAbs
  let test (r i : ℕ) := t i ∈ Ico 1 N ∧ r ∣ t i
  let g (r i : ℕ) := if test r i then f i else 0
  have gn (r i : ℕ) : 0 ≤ g r i := by dsimp [g]; split <;> first | exact hf _ | rfl
  have row (r : ℕ) (hr : r ∈ oddOrders n) :
      ∑ h ∈ (returnWindow N r).erase 0, f ((h:ZMod Q)*(r:ZMod Q)) ≤ ∑ i ∈ range (4*Q), g r i := by
    let H := (returnWindow N r).erase 0
    let enc (h : ℤ) := (h*r+(N:ℤ)).toNat
    have eh (h : ℤ) (hh : h ∈ H) : (enc h:ℤ) = h*r+(N:ℤ) ∧ enc h < 4*Q := by
      obtain ⟨ha,hb⟩ := abs_lt.mp (mem_filter.mp (mem_erase.mp hh).2).2
      have eqn : (enc h:ℤ) = h*r+(N:ℤ) := Int.toNat_of_nonneg (by omega)
      refine ⟨eqn,?_⟩
      dsimp only [N] at *
      omega
    have rp : r ≠ 0 := ((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hr).1).1).ne'
    have inj : Set.InjOn enc (H : Set ℤ) := by
      intro a ha b hb e
      have he := congrArg (Nat.cast (R := ℤ)) e
      rw [(eh a ha).1,(eh b hb).1] at he
      exact mul_right_cancel₀ (show (r:ℤ) ≠ 0 by exact_mod_cast rp) (add_right_cancel he)
    have point (h : ℤ) (hh : h ∈ H) : g r (enc h) = f ((h:ZMod Q)*(r:ZMod Q)) := by
      have absEq : t (enc h) = (h*(r:ℤ)).natAbs := by simp [t,(eh h hh).1]
      have hl := (mem_filter.mp (mem_erase.mp hh).2).2
      rw [← Int.natCast_natAbs] at hl
      have z : h*(r:ℤ) ≠ 0 := mul_ne_zero (mem_erase.mp hh).1 (by exact_mod_cast rp)
      have hit : test r (enc h) := ⟨mem_Ico.mpr ⟨absEq ▸ Int.natAbs_pos.mpr z,
        absEq ▸ (by exact_mod_cast hl)⟩, by simp [absEq,Int.natAbs_mul]⟩
      simp only [g,ite_eq_left hit]
      have eqn := congrArg (Int.cast (R := ZMod Q)) (eh h hh).1
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,N,Nat.cast_mul,Nat.cast_ofNat,
        ZMod.natCast_self,mul_zero,add_zero] using congrArg f eqn
    have inc : H.image enc ⊆ range (4*Q) := by
      rintro i hi
      obtain ⟨h,hh,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (eh h hh).2
    have h := sum_le_sum_of_subset_of_nonneg (f := g r) inc (fun i _ _ => gn r i)
    rw [sum_image inj,sum_congr rfl point] at h
    exact h
  have col (i : ℕ) : ∑ r ∈ oddOrders n, g r i ≤ maxDivisorCount N * f i := by
    simp only [g,← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hf _)
    exact_mod_cast (show ((oddOrders n).filter (fun r => test r i)).card ≤ maxDivisorCount N by
      by_cases ht : t i ∈ Ico 1 N
      · apply (card_le_card (t := (t i).divisors) ?_).trans (le_sup (f := fun k : ℕ => k.divisors.card) ht)
        intro r hr
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2.2,(Nat.ne_of_gt (mem_Ico.mp ht).1)⟩
      · simp only [test,ht,false_and,filter_false,card_empty,Nat.zero_le])
  have h := sum_le_sum row
  rw [sum_comm (t := range (4*Q))] at h
  apply h.trans ((sum_le_sum (fun i _ => col i)).trans_eq ?_)
  rw [← mul_sum,sum_blocks 4 Q]
  simp [N,← mul_sum]
  ring

/-- Shared-divisor bound for an arbitrary queried mask. The upper half uses
the shift multiplied by the half-register size, hence its argument in cycles
is `d / 2^n` modulo one. The explicit constant includes both signs and both
folds of the unwrapped difference. -/
theorem oddWindow_chiSq_le_runDifference {n : ℕ} (hn : 2 ≤ n) (F : Finset ℕ)
    (hF : F ⊆ range (2*n)) :
    let M : ℕ := 2^n
    let Q : ℕ := 2^(2*n)
    (1/((oddOrders n).card:ℝ)) * ∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
      640*(maxDivisorCount (2*Q):ℝ) * ((2:ℝ)^F.card/M +
        ∑ d ∈ Ico 1 Q, runDifferenceFactor (Q := Q) n F d *
          runDifferenceFactor (Q := Q) n (upperMask n F) ((d:ZMod Q)*M)) := by
  intro M Q
  let A (x : ZMod Q) := ‖digitSymbol (range (2*n) \ F) x‖
  let B (x : ZMod Q) := ‖digitSymbol F x‖
  let Y (x : ZMod Q) := runDifferenceFactor n F x * runDifferenceFactor (Q := Q) n (upperMask n F) (x*(M:ZMod Q))
  let Z (x : ZMod Q) := if x = 0 then 0 else Y x
  let T (N r : ℕ) := (returnWindow N r).erase 0
  let D : ℝ := maxDivisorCount (2*Q)
  let R := oddOrders n
  let C : ℝ := 40*(M:ℝ)
  let V := ∑ d ∈ Ico 1 Q, Y d
  have yn (x : ZMod Q) : 0 ≤ Y x := by dsimp [Y,runDifferenceFactor]; positivity
  have zn (x : ZMod Q) : 0 ≤ Z x := by dsimp [Z]; split <;> first | exact yn _ | rfl
  have off (r : ℕ) (hr : r ∈ R) :
      marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
        (∑ h ∈ T (2*Q) r, A ((h:ZMod Q)*r)^2) + C*∑ u ∈ T (2*Q) r, Z ((u:ZMod Q)*r) := by
    let t (h : ℤ) : ZMod Q := h*r
    have rp := (window hn hr).1
    have ker : B (t 0) = 1 := by norm_num [t,B,digitSymbol,bitAverage]
    have hg := (physical_gram rp F hF).trans (separate_lags (Q := Q) rp
      (fun h => A (t h)) (fun h => B (t h)) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ker)
    apply hg.trans
    apply add_le_add
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
      intro i hi
      refine mem_erase.mpr ⟨(mem_erase.mp hi).1,window_mem rp ?_⟩
      have h := (mem_filter.mp (mem_erase.mp hi).2).2
      change |i*(r:ℤ)| < ((2*Q:ℕ):ℤ)
      exact h.trans_le (by push_cast; linarith [Int.natCast_nonneg Q])
    · rw [mul_sum]
      apply sum_le_sum
      intro u hu
      simp only [Z,ite_eq_right (order_lift_nonzero hr hu)]
      simpa only [B,t,A,C,Y,M,Nat.cast_pow,Nat.cast_ofNat] using fixed_lag hn hr F hF u
  have diag := mean_returns (n := n) (fun x => A x^2) (fun x => sq_nonneg _)
  have uniform : ∑ d ∈ range Q, A d^2 = (2:ℝ)^F.card := by
    rw [← freqCosProd_sq_sum (2*n) F hF]
    apply sum_congr rfl
    intro i _
    have hz := phase_int_grid (2*n) (i:ℤ)
    simp only [Int.cast_natCast] at hz
    change ‖bitAverage _ (phase (2^(2*n)) (i:ℕ))‖^2 = _
    rw [hz,norm_bitAverage,Int.natAbs_natCast]
  change _ ≤ 4*D*∑ d ∈ range Q, A d^2 at diag
  rw [uniform] at diag
  have other := mean_returns (n := n) Z zn
  have mass : ∑ i ∈ range Q, Z i = V := by
    rw [sum_range_eq_add_Ico _ (Nat.two_pow_pos (2*n))]
    simp only [Z,Nat.cast_zero,ite_true,zero_add]
    apply sum_congr rfl
    intro i hi
    have z : (i:ZMod Q) ≠ 0 := by
      intro h
      have hh := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (mem_Ico.mp hi).2,ZMod.val_zero] at hh
      have := (mem_Ico.mp hi).1
      omega
    rw [ite_eq_right z]
  change _ ≤ 4*D*∑ d ∈ range Q, Z d at other
  rw [mass] at other
  have h := sum_le_sum off
  rw [sum_add_distrib,← mul_sum] at h
  have rhs := h.trans (add_le_add diag (mul_le_mul_of_nonneg_left other (by dsimp [C]; positivity)))
  have eqn : ((R.card:ℝ))*4 = (M:ℝ) := by exact_mod_cast orders_card hn
  have mp : (0:ℝ) < M := by dsimp [M]; positivity
  have norm : 1/(R.card:ℝ) = 4/(M:ℝ) := by rw [← eqn]; field_simp
  rw [show 1/((oddOrders n).card:ℝ) = 4/M from norm]
  apply (mul_le_mul_of_nonneg_left rhs (by positivity : 0 ≤ 4/(M:ℝ))).trans
  change 4/(M:ℝ) * (4*D*2^F.card + C*(4*D*V)) ≤ 640*D*((2:ℝ)^F.card/M+V)
  dsimp only [C]
  field_simp
  nlinarith only [show 0 ≤ D * (2:ℝ)^F.card by dsimp [D]; positivity]

private theorem dir_norm_le (L : ℕ) (x : ℝ) : ‖dirichletSum L x‖ ≤ L := by
  rw [dirichlet_geom]
  exact (norm_sum_le ..).trans_eq (by simp [norm_pow,tone_norm])

private theorem weight_cap (L : ℕ) (x : ℝ) :
    (3*(L:ℝ)^4)*runWeight L x ≤ 2*(L:ℝ)^3+L := by
  have sums (k : ℕ) : 3*(2*(∑ j ∈ range k, (j:ℝ)^2)+(k:ℝ)^2) = 2*(k:ℝ)^3+k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,Nat.cast_succ]; linarith only [ih]
  by_cases h : L = 0
  · simp [h]
  have hn : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  rw [runWeight_eq_dirichlet_sq, ← sums L,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 4 hn)]
  have le (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) (dir_norm_le j x) 2
  linarith only [le L,sum_le_sum (s := range L) (fun j _ => le j)]

private theorem tone_distance (x : ℝ) : ‖tone x-1‖ = 2*|Real.sin (Real.pi*x)| := by
  have h : tone x = Complex.exp (Complex.I*(↑(2*(Real.pi*x)):ℂ)) := by
    unfold tone
    congr 1
    push_cast
    ring
  rw [h,Complex.norm_exp_I_mul_ofReal_sub_one,show 2*(Real.pi*x)/2 = Real.pi*x by ring,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

private theorem weight_sine (L : ℕ) (x : ℝ) :
    let s := |Real.sin (Real.pi*x)|
    runWeight L x * L^4 * s^3 ≤ L*s+1 := by
  intro s
  let z := tone x
  let D := fun j => dirichletSum j x
  have zn : ‖z‖ = 1 := tone_norm _
  have hn : ‖z-1‖ = 2*s := tone_distance x
  have geom (j : ℕ) : D j*(z-1) = z^j-1 := by rw [show D j = _ from dirichlet_geom j x,geom_sum_mul]
  have en (j : ℕ) : ‖D j‖^2*(2*s)^2 = 2-2*(z^j).re := by
    rw [← hn,← mul_pow,← norm_mul,geom,Complex.norm_sub_one_sq_eq_of_norm_eq_one (by simp [norm_pow,zn])]
    ring
  have norms : ‖D L‖*s ≤ 1 := by
    have h := (norm_sub_le (z^L) 1)
    rw [← geom,norm_mul,hn,norm_pow,zn,one_pow,norm_one] at h
    linarith
  have dre : ∑ j ∈ range L, (z^j).re = (D L).re := by
    rw [show D L = _ from dirichlet_geom L x,Complex.re_sum]
  have energy : (2*(∑ j ∈ range L, ‖D j‖^2)+‖D L‖^2)*(2*s)^2 =
      4*(L:ℝ)-2*((1+z)*D L).re := by
    have he := (sum_congr rfl (fun j (_ : j ∈ range L) => en j))
    rw [← sum_mul,sum_sub_distrib,← mul_sum,dre,sum_const,card_range,nsmul_eq_mul] at he
    have eqn : (1+z)*D L = 2*D L+(z^L-1) := by rw [← geom]; ring
    rw [eqn]
    norm_num [Complex.add_re,Complex.sub_re,Complex.mul_re]
    linarith only [he,en L]
  have lb := (Complex.abs_re_le_norm ((1+z)*D L)).trans_eq (norm_mul ..)
  have plus : ‖1+z‖ ≤ 2 := by have h := norm_add_le (1:ℂ) z; rw [norm_one,zn] at h; linarith
  have absb : -((1+z)*D L).re ≤ 2*‖D L‖ := (neg_le_abs _).trans
    (lb.trans (mul_le_mul_of_nonneg_right plus (norm_nonneg _)))
  have nn : 0 ≤ s := abs_nonneg _
  by_cases hz : L = 0
  · simp [hz]
  have hl : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
  rw [runWeight_eq_dirichlet_sq,div_mul_cancel₀ _ (pow_ne_zero _ hl)]
  change (2*(∑ j ∈ range L, ‖D j‖^2)+‖D L‖^2)*s^3 ≤ _
  nlinarith only [congrArg (· * s) energy,mul_le_mul_of_nonneg_right absb nn,norms]

-- Each field stores one nonnegative integer per cell in a 24-bit lane.
-- The potential and its intermediate transfers are symmetric across the grid.
private def packedRunRows : ℕ → ℕ
  | 0 => 0xf42400f422f0f41f50f41c90f41310f40e70f40460f3fe40f3e750f3def0f3cdf0f3c430f3a830f39c70f384e0f377b0f343b0f33430f31560f30450f2d550f2c250f29d30f288a0f24420f22d80f20180f1e960f1a7d0f18dd0f15b80f13fe0f0d890f0bab0f08120f061c0f00d90efec50efac70ef89b0ef1810eef340eeac90ee8640ee2000edf7d0edab00ed8150ece730ecbb40ec6770ec39f0ebc120eb91f0eb37e0eb0730ea6980ea36c0e9d600e9a1d0e91770e8e170e87aa0e84320e777d0e73e10e6d070e69560e5f910e5bc30e548a0e50a50e441c0e40180e38770e345b0e29870e25510e1d520e19040e09540e04e30dfc7d0df7f50dec110de76f0ddeab0dd9f30dcad60dc5ff0dbcdb0db7ee0daaff0da5fa0d9c7b0d975f0d84d60d7f9a0d75b60d70630d62700d5d030d52c70d4d470d3bb90d361a0d2b820d25ce0d16e10d11160d06260d00460ceb0e0ce50f0cd9c20cd3ad0cc3cc0cbda00cb2000cabbf0c97e20c91870c858f0c7f1f0c6e570c67d00c5b880c54ee0c3d320c367b0c29da0c23100c11620c0a800bfd940bf6a00be09d0bd98f0bcc510bc5330bb2ae0bab790b9df00b96a80b7c9c0b753a0b67610b5fed0b4c960b450d0b36ec0b2f530b175c0b0fab0b01400af97e0ae5620add8c0acedc0ac6f60aaad00aa2d10a93da0a8bcb0a76f20a6ecf0a5f980a57660a3daa0a35630a25eb0a1d940a080c09ffa309efec09e77509c97109c0e409b0ec09a850099222098974097943097088095542094c75093c0b09332e091c650913790902d908f9e108da4208d13708c05e08b746089fed0896c70885bd087c89085ff00856ae084572083c22082448081aea08098108001807df2007d5a807c41007ba8c07a23a0798aa0786e9077d4e075f9c0755f407440c073a5807219e0717e00705d106fc0806d9fc06d02906bdf306b416069afd069115067ebf0674cf065645064c4b0639d6062fd3061669060c5e05f9cd05efb805ccdf05c2c205b01405a5ef058c42058215056f4f05651c0545fa053bbe0528e1051ea00504bc04fa7404e78404dd35
  | 1 => 0x15ea0015eb0015eb0015eb0015eb0015eb0015ec0015ec0015ed0015ed0015ee0015ee0015ef0015f00015f00015f10015f20015f30015f40015f50015f60015f70015f90015fa0015fb0015fd0015fe00160000160100160300160400160600160800160a00160b00160d00160f00161100161300161600161800161a00161c00161f00162100162400162600162900162b00162e00163100163400163700163900163c00164000164300164600164900164c00165000165300165700165a00165e00166100166500166900166c00167000167400167800167c00168000168500168900168d00169200169600169a00169f0016a40016a80016ad0016b20016b70016bc0016c10016c60016cb0016d00016d50016db0016e00016e50016eb0016f00016f60016fc00170200170700170d00171300171900171f00172600172c00173200173900173f00174600174c00175300175a00176100176800176e00177600177d00178400178b00179200179a0017a10017a90017b10017b80017c00017c80017d00017d80017e00017e80017f10017f900180200180a00181300181b00182400182d00183600183f00184800185100185b00186400186e00187700188100188b00189400189e0018a80018b20018bd0018c70018d10018dc0018e60018f10018fc00190700191200191d00192800193300193f00194a00195600196100196d00197900198500199100199d0019aa0019b60019c30019cf0019dc0019e90019f6001a03001a10001a1e001a2b001a39001a46001a54001a62001a70001a7e001a8d001a9b001aaa001ab8001ac7001ad6001ae5001af4001b04001b13001b23001b33001b43001b53001b63001b73001b84001b94001ba5001bb6001bc7001bd8001be9001bfb001c0d001c1e001c30001c43001c55001c67001c7a001c8d001ca0001cb3001cc6001cda001ced001d01001d15001d29001d3e001d52001d67001d7c001d91001da6001dbc001dd1001de7001dfd001e14001e2a001e41001e58001e6f001e86001e9e001eb6001ece001ee6001efe001f17001f30001f49001f62001f7c001f96001fb0001fca001fe500200000201b00203600205200206e00208a0020a60020c30020e00020fd00211b0021380021570021750021940021b30021d20021f20022120022320022530022740022950022b60022d80022fb00231d0023400023640023870023ac0023d00023f500241a00244000246600248c0024b30024da00250200252a00255300257c0025a50025cf0025f900262400265000267b0026a80026d400270200272f00275e00278d0027bc0027ec00281c00284d00287f0028b10028e400291700294b0029800029b50029eb002a21002a58002a90002ac9002b02002b3c002b76002bb2002bee002c2b002c68002ca7002ce6002d26002d67002da9002deb002e2f002e73002eb8002eff002f46002f8e002fd700302100306c0030b80031050031540031a30031f40032450032980032ec0033420033980033f00034490034a30034ff00355c0035bb00361b00367d0036e00037440037ab00381200387c0038e70039540039c3003a34003aa6003b1a003b91003c09003c83003d00003d7f003e00003e83003f08003f9000401b0040a80041370041c900425e0042f600439100442e0044cf00457300461a0046c50047730048240048d9004992004a4f004b10004bd4004c9e004d6b004e3d004f14004ff00050d00051b60052a10053920054880055850056870057900058a00059b6005ad4005bf9005d25005e5a005f970060dc00622b0063830064e40066500067c6006948006ad5006c6e006e14006fc7007188007357007536007725007924007b35007d59007f900081dc00843d0086b6008947008bf1008eb700919900949a0097bc009b00009e6900a1f900a5b400a99b00adb300b1fe00b68000bb3f00c03e00c58300cb1300d0f600d73100ddce00e4d500ec5100f44c00fcd50105f9010fca011a5c0125c5013220013f8a014e28015e25016fb201830d01987f01b06101cb2001e947020b810232aa0233f50233f50233f50233f50233f50233f50233f50233f50233f50233f50233f50233f50233f50233f50233f50233f5
  | 2 => 0x7b10007b10007b10007b10007b10007b10007b10007b10007b20007b20007b20007b20007b20007b30007b30007b30007b40007b40007b40007b50007b50007b50007b60007b60007b70007b70007b80007b80007b90007b90007ba0007ba0007bb0007bc0007bc0007bd0007be0007be0007bf0007c00007c10007c10007c20007c30007c40007c50007c60007c70007c70007c80007c90007ca0007cb0007cc0007cd0007ce0007d00007d10007d20007d30007d40007d50007d60007d80007d90007da0007db0007dd0007de0007df0007e10007e20007e40007e50007e70007e80007e90007eb0007ed0007ee0007f00007f10007f30007f50007f60007f80007fa0007fb0007fd0007ff00080100080300080400080600080800080a00080c00080e00081000081200081400081600081800081a00081c00081f00082100082300082500082700082a00082c00082e00083100083300083500083800083a00083d00083f00084200084400084700084a00084c00084f00085200085400085700085a00085d00085f00086200086500086800086b00086e00087100087400087700087a00087d00088000088400088700088a00088d00089100089400089700089b00089e0008a20008a50008a90008ac0008b00008b30008b70008bb0008be0008c20008c60008ca0008ce0008d10008d50008d90008dd0008e10008e50008e90008ee0008f20008f60008fa0008ff00090300090700090c00091000091500091900091e00092200092700092b00093000093500093a00093f00094300094800094d00095200095700095d00096200096700096c00097100097700097c00098200098700098d00099200099800099d0009a30009a90009af0009b50009ba0009c00009c60009cd0009d30009d90009df0009e50009ec0009f20009f90009ff000a06000a0c000a13000a1a000a21000a27000a2e000a35000a3c000a44000a4b000a52000a59000a61000a68000a70000a77000a7f000a87000a8e000a96000a9e000aa6000aae000ab6000abf000ac7000acf000ad8000ae0000ae9000af2000afa000b03000b0c000b15000b1e000b28000b31000b3a000b44000b4d000b57000b61000b6b000b74000b7e000b89000b93000b9d000ba8000bb2000bbd000bc7000bd2000bdd000be8000bf3000bff000c0a000c16000c21000c2d000c39000c45000c51000c5d000c69000c76000c82000c8f000c9c000ca9000cb6000cc3000cd1000cde000cec000cfa000d08000d16000d24000d33000d41000d50000d5f000d6e000d7d000d8d000d9c000dac000dbc000dcc000ddd000ded000dfe000e0f000e20000e31000e42000e54000e66000e78000e8a000e9d000eb0000ec3000ed6000ee9000efd000f11000f25000f39000f4e000f63000f78000f8e000fa3000fb9000fd0000fe6000ffd00101400102c00104300105b00107400108d0010a60010bf0010d90010f300110d00112800114300115f00117b0011970011b40011d10011ef00120d00122b00124a00126a00128a0012aa0012cb0012ec00130e00133000135300137700139b0013bf0013e400140a00143000145700147f0014a70014d00014fa00152400155000157b0015a80015d50016040016330016630016930016c50016f700172b00175f0017950017cb00180300183b0018750018b00018ec0019290019680019a80019e9001a2b001a6f001ab5001afc001b44001b8e001bda001c27001c76001cc7001d1a001d6f001dc6001e1f001e7a001ed7001f37001f99001ffe0020650020cf00213c0021ac00221f00229500230e00238b00240b00248f0025170025a40026340026c90027630028010028a500294e0029fd002ab2002b6d002c2f002cf8002dc8002e9f002f8000306800315a00325600335c00346d0035890036b20037e900392d003a81003be5003d5a003ee200407e0042300043f90045dc0047da0049f7004c34004e9500511d0053d00056b30059cb005d1c0060af00648b0068b8006d4100723200779b007d8c00841a008b5f00937b009c9300a6d900b28a00bff500cf8300e1be00f7650111820131920159d1018db9018eb5018eb5018eb5018eb5018eb5018eb5018eb5018eb5
  | 3 => 0x2b60002b60002b60002b60002b60002b60002b60002b60002b60002b60002b60002b60002b60002b60002b60002b70002b70002b70002b70002b70002b70002b70002b70002b80002b80002b80002b80002b80002b80002b90002b90002b90002b90002ba0002ba0002ba0002ba0002ba0002bb0002bb0002bb0002bc0002bc0002bc0002bc0002bd0002bd0002bd0002be0002be0002be0002bf0002bf0002bf0002c00002c00002c10002c10002c10002c20002c20002c30002c30002c30002c40002c40002c50002c50002c60002c60002c70002c70002c80002c80002c90002c90002ca0002ca0002cb0002cb0002cc0002cc0002cd0002cd0002ce0002cf0002cf0002d00002d10002d10002d20002d20002d30002d40002d40002d50002d60002d60002d70002d80002d90002d90002da0002db0002db0002dc0002dd0002de0002df0002df0002e00002e10002e20002e30002e30002e40002e50002e60002e70002e80002e90002ea0002ea0002eb0002ec0002ed0002ee0002ef0002f00002f10002f20002f30002f40002f50002f60002f70002f80002f90002fa0002fb0002fc0002fd0002ff00030000030100030200030300030400030500030700030800030900030a00030b00030d00030e00030f00031000031200031300031400031600031700031800031a00031b00031c00031e00031f00032100032200032300032500032600032800032900032b00032c00032e00032f00033100033200033400033600033700033900033a00033c00033e00033f00034100034300034500034600034800034a00034c00034d00034f00035100035300035500035700035900035b00035c00035e00036000036200036400036600036800036a00036d00036f00037100037300037500037700037900037c00037e00038000038200038500038700038900038c00038e00039000039300039500039800039a00039d00039f0003a20003a40003a70003a90003ac0003af0003b10003b40003b70003ba0003bc0003bf0003c20003c50003c80003cb0003cd0003d00003d30003d60003d90003dd0003e00003e30003e60003e90003ec0003f00003f30003f60003fa0003fd00040000040400040700040b00040e00041200041500041900041d00042000042400042800042c00043000043400043800043c00044000044400044800044c00045000045400045800045d00046100046600046a00046e00047300047800047c00048100048600048a00048f00049400049900049e0004a30004a80004ad0004b30004b80004bd0004c30004c80004ce0004d30004d90004de0004e40004ea0004f00004f60004fc00050200050800050e00051500051b00052100052800052f00053500053c00054300054a00055100055800055f00056600056e00057500057d00058500058c00059400059c0005a40005ac0005b50005bd0005c50005ce0005d70005e00005e90005f20005fb00060400060e00061700062100062b00063500063f00064900065400065e00066900067400067f00068a0006960006a10006ad0006b90006c50006d10006de0006ea0006f700070400071200071f00072d00073b0007490007580007660007750007840007940007a40007b40007c40007d50007e50007f700080800081a00082c00083e00085100086500087800088c0008a00008b50008ca0008e00008f600090c00092300093b00095300096b00098400099e0009b80009d20009ee000a09000a26000a43000a61000a80000a9f000abf000ae0000b02000b24000b48000b6c000b91000bb8000bdf000c08000c31000c5c000c88000cb5000ce4000d14000d45000d78000dac000de2000e1a000e54000e8f000ecd000f0d000f4f000f93000fda00102300106f0010be0011100011650011be00121a00127a0012de0013470013b400142700149e00151c00159f00162a0016bb0017540017f50018a0001954001a12001add001bb4001c99001d8d001e93001fab0020d700221b0023790024f5002691002853002a40002c5e002eb500314f00343700377c003b31003f6c00444c0049fc0050b10058b8006280006eab007e340092b200aee700d80b0119350119ea0119ea0119ea0119ea
  | 5 => 0x324d00324d00324d00324e00324e00325000325000325200325100325400325500325900325900325c00325e00326300325f00326400326600326d00326c00327200327600327c00327900328100328400328d00328c0032950032990032a30032990032a30032a70032b30032b10032bd0032c30032cf0032c90032d60032dc0032e90032e90032f70032fe00330d00330200331200331800332900332700333800334100335200334b00335d00336600337900337900338d0033970033ac0033970033ad0033b70033cd0033ce0033e40033f00034080033fe00341700342200343c00343c00345800346400348000346c0034890034970034b50034b40034d30034e20035020034f600351700352600354900354900356c00357d0035a10035820035a70035b90035df0035e100360700361b0036440036370036610036760036a10036a40036d00036e70037150036fa00372a0037420037730037760037a90037c40037f80037ea00381f00383c0038730038790038b30038d100390d0038e30039200039410039800039870039c90039ec003a30003a22003a68003a8f003ad6003ae1003b2c003b56003ba3003b83003bd4003c00003c54003c62003cb9003cea003d43003d38003d95003dcb003e2c003e40003ea5003ee0003f48003f17003f83003fc300403500404f0040c500410d0041880041850042050042540042da00430000438c0043e500447700445e0044f800455b0045fb0046300046da0047480047fb00480e0048c9004947004a0d004a5a004b2b004bbb004c9b004c7c004d66004e0a004f04004f7100507b00513b0052580052a10053d00054b00055f900569d0057fe00590a005a89005ad5005c71005db3005f750060760062630063ee00660f006701006957006b45006de2006f9600728200750100785100798c007d4500808f0084dc008810008d0e0091a300978c009ba200a2ab00a96500b20300b97700c43300cf0600dcdd00d8d500d8d400d75a00d75900d4a000d4a000d32400d32400cf6700cf6700cdea00cdea00cb2f00cb2f00c9b200c9b1
  | 6 => 0x71f00071f00071f10071f10071f40071f40071f90071f90071fa0071fa00720500720500720b00720b00721a00721a00721a00721a00722c00722c00723800723800724c00724c00725400725400726e00726e00728000728000729d00729d0072980072980072bb0072bb0072d00072d00072f80072f800730300730300732f00732f00734b00734b00737a00737a00737c00737c0073b00073b00073d20073d200740d00740d00741f00741f00745e00745e0074870074870074ca0074ca0074b80074b800750000750000752f00752f00757e00757e0075980075980075eb0075eb00762400762400767e00767e0076870076870076e70076e700772700772700778e00778e0077b50077b500782300782300786e00786e0078e30078e30078de0078de00795c00795c0079b30079b3007a37007a37007a6c007a6c007afc007afc007b5f007b5f007bf9007bf9007c16007c16007cb9007cb9007d2b007d2b007ddb007ddb007e27007e27007ee2007ee2007f68007f680080320080320080280080280080fd0080fd00819700819700827d00827d0082ea0082ea0083e10083e10084980084980085a30085a30085f30085f30087110087110087e80087e80089200089200089c60089c6008b16008b16008c1c008c1c008d8b008d8b008de2008de2008f6f008f6f0090aa0090aa00925e00925e00935f00935f00953f00953f0096c40096c40098d80098d80099d00099d0009c1a009c1a009e02009e0200a09300a09300a24900a24900a52900a52900a7a400a7a400aaea00aaea00ac2f00ac2f00afde00afde00b32400b32400b76800b76800ba9d00ba9d00bf9200bf9200c42400c42400ca0500ca0500ce1e00ce1e00d52100d52100dbd700dbd700e46f00e46f00ebe400ebe400f69900f69901016a01016a010f3c010f3c010b38010b38010b32010b320109b60109b60109b20109b20106f90106f90106f50106f50105780105780105750105750101b90101b90101b70101b701003a01003a01003801003800fd7d00fd7d00fd7c00fd7c00fbff00fbff00fbfe00fbfe
  | 7 => 0x1005a01005a01005a01005a0100650100650100650100650100790100790100790100790100a40100a40100a40100a40100c50100c50100c50100c501010c01010c01010c01010c0101510101510101510101510101b90101b90101b90101b90101ec0101ec0101ec0101ec0102700102700102700102700102e40102e40102e40102e401038c01038c01038c01038c0103fd0103fd0103fd0103fd0104c90104c90104c90104c90105780105780105780105780106690106690106690106690106c50106c50106c50106c50107dd0107dd0107dd0107dd0108cd0108cd0108cd0108cd010a13010a13010a13010a13010aed010aed010aed010aed010c66010c66010c66010c66010dab010dab010dab010dab010f5f010f5f010f5f010f5f01104e01104e01104e01104e01123e01123e01123e01123e0113ed0113ed0113ed0113ed01162b01162b01162b01162b0117c70117c70117c70117c7011a58011a58011a58011a58011ca4011ca4011ca4011ca4011fa2011fa2011fa2011fa20120f90120f90120f90120f9012465012465012465012465012782012782012782012782012b87012b87012b87012b87012eaa012eaa012eaa012eaa0133640133640133640133640137d40137d40137d40137d4013d81013d81013d81013d8101419801419801419801419801486c01486c01486c01486c014f06014f06014f06014f06015772015772015772015772015edc015edc015edc015edc0169690169690169690169690174250174250174250174250181d40181d40181d40181d4017dd5017dd5017dd5017dd5017db2017db2017db2017db2017c24017c24017c24017c24017c06017c06017c06017c0601794501794501794501794501792d01792d01792d01792d0177a40177a40177a40177a401778f01778f01778f01778f0173d30173d30173d30173d30173c20173c20173c20173c201723f01723f01723f01723f017232017232017232017232016f76016f76016f76016f76016f70016f70016f70016f70016df0016df0016df0016df0016dee016dee016dee016dee
  | 8 => 0x2409b02409b02409b02409b02409b02409b02409b02409b0241090241090241090241090241090241090241090241090241da0241da0241da0241da0241da0241da0241da0241da02434e02434e02434e02434e02434e02434e02434e02434e0244d50244d50244d50244d50244d50244d50244d50244d5024751024751024751024751024751024751024751024751024a12024a12024a12024a12024a12024a12024a12024a12024dcf024dcf024dcf024dcf024dcf024dcf024dcf024dcf0250f70250f70250f70250f70250f70250f70250f70250f7025617025617025617025617025617025617025617025617025b6c025b6c025b6c025b6c025b6c025b6c025b6c025b6c02625f02625f02625f02625f02625f02625f02625f02625f0268ef0268ef0268ef0268ef0268ef0268ef0268ef0268ef027236027236027236027236027236027236027236027236027c02027c02027c02027c02027c02027c02027c02027c0202889902889902889902889902889902889902889902889902843e02843e02843e02843e02843e02843e02843e02843e02832a02832a02832a02832a02832a02832a02832a02832a0280ed0280ed0280ed0280ed0280ed0280ed0280ed0280ed028003028003028003028003028003028003028003028003027cd1027cd1027cd1027cd1027cd1027cd1027cd1027cd1027c11027c11027c11027c11027c11027c11027c11027c11027a14027a14027a14027a14027a14027a14027a14027a1402797b02797b02797b02797b02797b02797b02797b02797b02758c02758c02758c02758c02758c02758c02758c02758c02751302751302751302751302751302751302751302751302734b02734b02734b02734b02734b02734b02734b02734b0272f70272f70272f70272f70272f70272f70272f70272f702701a02701a02701a02701a02701a02701a02701a02701a026fe9026fe9026fe9026fe9026fe9026fe9026fe9026fe9026e55026e55026e55026e55026e55026e55026e55026e55026e48026e48026e48026e48026e48026e48026e48026e48
  | 9 => 0x50cd7050cd7050cd7050cd7050cd7050cd7050cd7050cd7050cd7050cd7050cd7050cd7050cd7050cd7050cd7050cd704ff2c04ff2c04ff2c04ff2c04ff2c04ff2c04ff2c04ff2c04ff2c04ff2c04ff2c04ff2c04ff2c04ff2c04ff2c04ff2c04f32304f32304f32304f32304f32304f32304f32304f32304f32304f32304f32304f32304f32304f32304f32304f32304e8f204e8f204e8f204e8f204e8f204e8f204e8f204e8f204e8f204e8f204e8f204e8f204e8f204e8f204e8f204e8f204df3004df3004df3004df3004df3004df3004df3004df3004df3004df3004df3004df3004df3004df3004df3004df3004d77d04d77d04d77d04d77d04d77d04d77d04d77d04d77d04d77d04d77d04d77d04d77d04d77d04d77d04d77d04d77d04d02b04d02b04d02b04d02b04d02b04d02b04d02b04d02b04d02b04d02b04d02b04d02b04d02b04d02b04d02b04d02b04ca7204ca7204ca7204ca7204ca7204ca7204ca7204ca7204ca7204ca7204ca7204ca7204ca7204ca7204ca7204ca7204c35b04c35b04c35b04c35b04c35b04c35b04c35b04c35b04c35b04c35b04c35b04c35b04c35b04c35b04c35b04c35b04bf2504bf2504bf2504bf2504bf2504bf2504bf2504bf2504bf2504bf2504bf2504bf2504bf2504bf2504bf2504bf2504ba9c04ba9c04ba9c04ba9c04ba9c04ba9c04ba9c04ba9c04ba9c04ba9c04ba9c04ba9c04ba9c04ba9c04ba9c04ba9c04b7cc04b7cc04b7cc04b7cc04b7cc04b7cc04b7cc04b7cc04b7cc04b7cc04b7cc04b7cc04b7cc04b7cc04b7cc04b7cc04b36804b36804b36804b36804b36804b36804b36804b36804b36804b36804b36804b36804b36804b36804b36804b36804b1c304b1c304b1c304b1c304b1c304b1c304b1c304b1c304b1c304b1c304b1c304b1c304b1c304b1c304b1c304b1c304af5e04af5e04af5e04af5e04af5e04af5e04af5e04af5e04af5e04af5e04af5e04af5e04af5e04af5e04af5e04af5e04aee304aee304aee304aee304aee304aee304aee304aee304aee304aee304aee304aee304aee304aee304aee304aee3
  | 10 => 0x6c41606c40e06c40206c3f106c3dd06c3c406c3a706c38606c36106c33706c30906c2d806c2a206c26706c22906c1e706c1a006c15506c10606c0b306c05b06c00006bfa006bf3c06bed406be6806bdf806bd8406bd0b06bc8e06bc0d06bb8806bb5d06baca06ba3306b99706b8f806b85406b7ad06b70106b65106b59d06b4e406b42806b36806b2a306b1da06b10d06b03c06af6706ae8d06adb006acce06abe906aaff06aa1106a91f06a82906a72f06a63006a52e06a42806a31d06a20e06a14506a027069f05069de0069cb6069b88069a560699200697e50696a706956506941f0692d4069185069033068edc068d81068c23068ac00689590687ef06868006850d06839606821b06809c067f19067d93067c07067a780678e506774f0676d906753406738a0671dd06702c066e77066cbd066b0006693f06677a0665b10663e406621306603f065e66065c89065aa90658c40656dc0654ef0652ff06510b064f13064d17064b1706491406470c0645000642f20640de063ec7063cac063a3a06380f0635e00633ae063177062f3c062cff062abc06287706262d0623e006218f061f3a061ce2061a850618250615c10613590610ee060e7f060c0c06099506071b06049d06021b05ff9605fd0c05fa7f05f7ef05f55a05f2c205f02705eeea05ec3f05e99005e6de05e42805e16e05deb105dbf105d92c05d66405d39905d0c905cdf605cb2005c84605c56905c28805bfa305bcbb05b9cf05b6e005b3ed05b0f705adfd05ab0005a7ff05a4fb05a1f3059ee8059bd80598c70595b1059298058f71058c4805891b0585ea0582b6057f7f057c440579070575c5057281056f39056bed05689e05654c0561f7055e9e055b420557e305548005511a054db1054a440546d4054361053feb053c710538f40535750531f1052e6b052ae10528310524970520f8051d580519b405160c051262050eb4050b0305075005039904ffdf04fc2204f86204f49e04f0d804ed0f04e94204e57304e1a004ddcb04d9f304d61704d23904ce5804ca7304c68c04c2a204beb404bac404b6d104b2db
  | 11 => 0x8d3c308d3bd08d39f08d38b08d35608d33508d2e908d2bb08d25508d21a08d19e08d15508d0c308d06d08cfc208cf5e08ce9d08ce2c08cd5308ccd508cbe508cb5a08ca5308c9ba08c89b08c7f608c6c008c60e08c4bf08c40008c29c08c1ce08c05308bf7808bde508bcfe08bb5408ba6008b89f08b79d08b5c508b4b608b2c708b1ab08afa508ae7d08ac6008ab2a08a8f608a7b308a56908a41a08a1b708a05b089de3089c790899eb0898750895ce08944b08918f089000088d2d088b910889290887800884770882c3087fa3087de2087aae0878e00875950873bb087058086e72086afa08690608657a08637a085fd6085dc9085a110857f808542a085204084e1f084bee0847f30845b50841a6083f5c083b370838e10834a7083245082df6082b870827220824a808202e081da80819190816870811e4080f45080a8d0807e308031708006007fb7f07f8bd07f3c907f0fb07ebf107e91707e3fa07e11607dbe307d8f307d3ad07d0b107cb5607c84f07c2e307bfd007ba4f07b73107b17e07ae5507a8a107a56d079fa7079c6807968e079344078d57078a010784020780a2077a90077726077101076d8b0767550763d4075d8a0759ff0753a507500f0749a2074601073f81073bd7073545073191072aee07272f07207b071cb20715ec071218070b4107076407007c06fc9506f59c06f1ab06eaa106e6a606df8c06db8706d45c06d04d06c91306c4fb06bdb006b98e06b23306ae0806a69d06a268069aee0696b0068f27068ae0068347067ef606774f0672f5066b3e0666dc065fdb065b71065392064f1f06472f0642b3063ab8063633062e2906299c062183061ced0614c806102a0607f606035005fb0e05f66005ee1305e95c05e10105dc4305d3db05cf1405c6a005c1d205b95105b47b05abed05a710059e760599920590ec058c0105834e057e5b05759f0570a40567db0562da055a060554fe054c20054710053e2605391005301d052b00052202051cde0513d5050eab05059905006804f74c04f21504e8ee04e3b104da8204d53f04cc0604c6bd04bd7b04b82c
  | 12 => 0xae9950ae98c0ae96a0ae94f0ae8ee0ae8bf0ae85c0ae81d0ae7620ae70f0ae6680ae6050ae4f20ae47b0ae3930ae30b0ae19e0ae1020adfd70adf2a0add670adca60adb390ada670ad84a0ad7650ad5b80ad4c30ad24d0ad1450acf540ace3a0acb6e0aca400ac80e0ac6d00ac3ab0ac25a0abfe70abe850abb0b0ab9950ab6e00ab55a0ab1890aaff00aacfa0aab500aa7280aa56b0aa2350aa0680a9be90a9a090a96940a94a30a8fd00a8dcc0a8a160a88020a82db0a80b40a7cc00a7a890a750c0a72c20a6e8e0a6c340a66630a63f70a5f860a5d0a0a56e60a54570a4fa80a4d0a0a46930a43e20a3ef50a3c340a356d0a329a0a2d700a2a8e0a23760a20820a1b1b0a18170a10af0a0d980a07f60a04d109fd1909f9e309f40609f0c009e8ba09e56309df4a09dbe409d38f09d01809c9c609c64009bd9f09ba0809b37c09afd509a6ea09a333099c6e0998a9098f73098b9c0984a10980bb09773b097346096c1209680e095e47095a330952c9094ea60944980940650938c7093487092ab2092663091e91091a35090f8d090b2009031b08fea008f3b308ef2908e6f008e25908d72c08d28708ca1b08c56808b9f808b53608ac9b08a7cc089c1b08973e088e71088987087d990878a1086fa5086aa0085e73085960085036084b17083ead083981083029082af0081e4e081908080f83080a3107fd5407f7f507ee4607e8db07dbc607d64e07cc7407c6f107b9a707b41707aa1307a4780796f90791520787250781730773c0076e010763af075de6075001074a2c073fb40739d5072bbf0725d5071b380715440706fe0700ff06f63e06f03406e1c406dbb006d0cb06caae06bc1006b5e806aae306a4b10695ea068faf068489067e45066f55066908065dc206576a0648540641f40636910630270620ee061a7c060efc06088105f92305f2a105e70405e07a05d0fa05ca6705beb105b81605a87605a1d4059604058f5a057f9c0578eb056d0405664a05566f054faf0543b2053cea052cf6052628051a1505134105033204fc5704f03104e95004d92a04d24204c60a04bf1c
  | 13 => 0xd02c40d02b80d028b0d02680d01f40d01b90d013a0d00ea0cffc40cff590cfe7f0cfdff0cfc9e0cfc060cfad80cfa2b0cf7e70cf71f0cf5980cf4ba0cf26e0cf1770cef9d0cee920ceb380cea120ce7e00ce6a60ce36b0ce2190cdf930cde2b0cd9b70cd8340cd5550cd3be0ccf9d0ccdee0ccabd0cc8f90cc36d0cc18f0cbe060cbc130cb70b0cb5000cb1250caf060ca8680ca62f0ca1fd0c9fb00c99c10c975c0c92d90c90600c88b10c861d0c81450c7e9d0c77cf0c75100c6fe80c6d150c64580c616b0c5bf00c58f00c51410c4e290c485f0c45340c3b710c382d0c320f0c2eb80c262e0c22bf0c1c560c18d40c0e0b0c0a700c03b60c00070bf6a90bf2e50bebdd0be8060bdc410bd8500bd0f90bccf70bc2c60bbeae0bb70d0bb2e20ba6250ba1e30b99f30b959e0b8aa00b86360b7dfe0b79820b6bd40b67410b5ebd0b5a180b4e510b49970b40cd0b3c010b2d680b28850b1f710b1a7c0b0df60b08ee0aff950afa7c0aeafe0ae5cf0adc2f0ad6ee0ac9ad0ac4590aba770ab5120aa4b90a9f3f0a95180a8f8e0a81960a7bf80a71920a6be40a5ab60a54f30a4a4a0a44780a35d30a2fee0a25060a1f120a0d1c0a071409fbed09f5d509e68809e05f09d4fd09cec509bc0b09b5c109aa2009a3c70993db098d70098197097b1f0967ad09612209550f094e76093df2093749092b0109244a09102809096008fce108f60b08e4f608de1108d15d08ca6b08b5a608aea308a1bb089aab0889110881f30874d9086dae0858520851170843ce083c87082a6f08231a0815a3080e4307f85507f0e607e34307dbc907c93807c1b107b3e407ac510795de078e3f07804707789c0765a0075de9074fca07480807311c07294f071b0907133106ffd106f7ef06e98406e19706ca3d06c24606b3b806abb60697fd068ff206814206792d066171065952064a8306425c062e53062622061735060efc05f6ea05eea805df9f05d75505c30405bab305ab9005a336058ad805827605733a056ad1055645054dd5053e8205360c051d6f0514f105058904fd0504e84604dfbb04d04004c7af
  | 14 => 0xf1ece0f1ebc0f1e820f1e570f1dc00f1d770f1cd80f1c760f1b0a0f1a860f19780f18dd0f17210f16670f14f30f14210f10e80f0ff20f0e0a0f0cfb0f0a120f08e50f06980f05520f01140effad0efcf40efb750ef7660ef5ca0ef2ac0ef0f60eea900ee8b60ee5270ee3350eddfd0edbee0ed7fa0ed5d30ececa0ecc820ec8220ec5c20ebf6d0ebcef0eb82d0eb5980eac0d0ea9540ea4230ea1520e99d70e96ea0e91570e8e520e848e0e81690e7b6c0e78300e6f9e0e6c460e65e90e62790e55e10e524d0e4b840e47db0e3e2d0e3a680e33400e2f640e22f70e1efc0e176e0e135c0e08a00e04730dfc880df8440de8b70de4510ddbff0dd7820dcbb80dc7210dbe720db9c50daacb0da5ff0d9cf00d98100d8b3e0d86440d7cdb0d77cb0d656e0d603d0d56700d512a0d43570d3df70d33d30d2e5f0d1cfa0d17680d0ce90d07420cf8780cf2ba0ce7e40ce2110ccd0c0cc71a0cbbe70cb5e00ca6240ca0060c94810c8e4f0c7aa20c74550c68790c62180c51750c4afd0c3ed20c38470c20c30c1a1c0c0d980c06de0bf5590bee870be1b90bdad50bc5060bbe080bb0e90ba9da0b97810b905c0b82f30b7bbc0b61ec0b5a9b0b4ce20b45800b32550b2ade0b1cde0b15560afd970af5f80ae7ae0adffe0acc110ac44d0ab5c00aadec0a92070a8a1b0a7b470a734a0a5ea20a56920a477e0a3f5f0a25e00a1dac0a0e580a061409f0bd09e86809d8d509d07209b2b509aa3c099a690991e1097be609734d096341095a9a093f940936db092697091dcf09073b08fe6408edea08e50708c5b108bcbb08ac0908a307088be30882d20871f00868d1084c7b08434e08323a08290008115d08081507f6d507ed8107ccd607c37407b20507a89707907d07870407756c076be7074e7a0744e907332a07298d07110c07076506f58006ebce06ca1106c05406ae4906a483068ba40681d3066fa80665cf06478d063da9062b5f06217306084405fe5005ebea05e1ed05bf6505b55f05a2dd0598cf057f5e0575490562ae0558930539b9052f95051ce40512bb04f91304eee304dc1f04d1e8
  | 21 => 0x119900119800119900119900119900119a00119a00119b00119a00119b00119b00119d00119d00119f00119e0011a000119f0011a10011a10011a40011a40011a60011a60011a90011a70011aa0011ac0011af0011ae0011b20011b30011b60011b30011b60011b80011bb0011bb0011bf0011c10011c50011c30011c70011c90011ce0011ce0011d30011d50011da0011d60011db0011de0011e40011e30011e90011ec0011f10011ef0011f60011f80011ff0011fe00120500120900121000120900121100121400121b00121a00122200122700122f00122b00123400123900124100124100124900124e00125800125100125a00125f00126a00126900127400127800128300127f00128a00128f00129c00129c0012a70012ad0012b90012af0012bb0012c10012cf0012ce0012dc0012e20012f10012eb0012fa00130000131000131000131f00132700133700132d00133d00134500135600135700136800137100138300137e00139000139a0013ac0013ad0013c20013cc0013e00013d10013e60013f100140600140900141f00142a00144200143c00145400146000147a00147c0014960014a40014be0014b20014ce0014dc0014f90014fd00151a00152b00154800154400156400157600159600159c0015be0015d20015f50015e300160800161d00164300164c00167300168b0016b40016b20016dd0016f700172300173000175e00177b0017ad0017a30017d70017f700182c00183d00187600189a0018d50018d900191800194100198300199b0019e0001a0f001a59001a4d001a99001acf001b21001b44001b9c001bda001c37001c4c001cb0001cf8001d64001d97001e0a001e60001edd001ef3001f78001fdf0020710020c10021600021dd00228d0022d600239500243100250700258e00267b0027440028500028aa0029d7002adb002c35002d2f002ebd0030250031f9003330003559003762003a02003c3b003f770042b00046d3004a09004f6900551f005c8b00642e006f06007bb9008d24008ad3008ad30089c60089c60087d80087d80086ca0086ca
  | 22 => 0x27b10027b10027b20027b20027b30027b30027b30027b30027b50027b50027b90027b90027ba0027ba0027c00027c00027bf0027bf0027c50027c50027c80027c80027d10027d10027d20027d20027db0027db0027e10027e10027eb0027eb0027e90027e90027f50027f50027fb0027fb00280900280900280d00280d00281a00281a00282500282500283300283300283500283500284600284600285200285200286400286400286b00286b00287f00287f00288d00288d0028a40028a400289c00289c0028b50028b50028c40028c40028df0028df0028e80028e800290200290200291500291500293300293300293500293500295500295500296b00296b00298c00298c00299a00299a0029bd0029bd0029d50029d50029fe0029fe0029fb0029fb002a25002a25002a40002a40002a6d002a6d002a7e002a7e002aaf002aaf002ace002ace002b00002b00002b08002b08002b3f002b3f002b63002b63002b9d002b9d002bb6002bb6002bf4002bf4002c20002c20002c62002c62002c5d002c5d002ca2002ca2002cd4002cd4002d1f002d1f002d43002d43002d94002d94002dd0002dd0002e26002e26002e3d002e3d002e9c002e9c002ee1002ee1002f47002f47002f7b002f7b002fe8002fe800303b00303b0030b30030b30030cd0030cd00314d00314d0031b20031b200323f00323f00328f00328f0033290033290033a40033a400345000345000349b00349b0035560035560035f00035f00036c20036c20037490037490038330038330038fa0038fa003a03003a03003a60003a60003b8a003b8a003c8d003c8d003de3003de3003ede003ede0040690040690041cf0041cf0043a00043a00044d90044d90046ff0046ff004908004908004ba6004ba6004ddf004ddf005118005118005451005451005872005872005ba9005ba90061070061070066be0066be006e28006e280075cb0075cb0080a10080a1008d54008d54009ebe009ebe009c6e009c6e009c6d009c6d009b60009b60009b5f009b5f009971009971009971009971009862009862009863009863
  | 23 => 0x58bf0058bf0058bf0058bf0058c20058c20058c20058c20058c80058c80058c80058c80058d50058d50058d50058d50058e00058e00058e00058e00058f70058f70058f70058f700590f00590f00590f00590f00592e00592e00592e00592e00593d00593d00593d00593d00596a00596a00596a00596a0059900059900059900059900059c50059c50059c50059c50059e80059e80059e80059e8005a28005a28005a28005a28005a60005a60005a60005a60005aae005aae005aae005aae005acb005acb005acb005acb005b22005b22005b22005b22005b6f005b6f005b6f005b6f005bd9005bd9005bd9005bd9005c1b005c1b005c1b005c1b005c94005c94005c94005c94005cf9005cf9005cf9005cf9005d85005d85005d85005d85005dce005dce005dce005dce005e6b005e6b005e6b005e6b005ef2005ef2005ef2005ef2005faa005faa005faa005faa0060280060280060280060280060f70060f70060f70060f70061af0061af0061af0061af00629f00629f00629f00629f00630400630400630400630400641700641700641700641700650c00650c00650c00650c00664e00664e00664e00664e0067420067420067420067420068bb0068bb0068bb0068bb006a15006a15006a15006a15006bd5006bd5006bd5006bd5006d0c006d0c006d0c006d0c006f24006f24006f24006f240071220071220071220071220073b30073b30073b30073b30075e80075e80075e80075e8007913007913007913007913007c46007c46007c46007c4600805b00805b00805b00805b0083940083940083940083940088e80088e80088e80088e8008e99008e99008e99008e990095fa0095fa0095fa0095fa009d9c009d9c009d9c009d9c00a86900a86900a86900a86900b51900b51900b51900b51900c67d00c67d00c67d00c67d00c42e00c42e00c42e00c42e00c42700c42700c42700c42700c31900c31900c31900c31900c31400c31400c31400c31400c12400c12400c12400c12400c12400c12400c12400c12400c01400c01400c01400c01400c01400c01400c01400c014
  | 24 => 0xc5a300c5a300c5a300c5a300c5a300c5a300c5a300c5a300c5c600c5c600c5c600c5c600c5c600c5c600c5c600c5c600c60300c60300c60300c60300c60300c60300c60300c60300c67600c67600c67600c67600c67600c67600c67600c67600c6ec00c6ec00c6ec00c6ec00c6ec00c6ec00c6ec00c6ec00c7ad00c7ad00c7ad00c7ad00c7ad00c7ad00c7ad00c7ad00c88000c88000c88000c88000c88000c88000c88000c88000c9a300c9a300c9a300c9a300c9a300c9a300c9a300c9a300ca9100ca9100ca9100ca9100ca9100ca9100ca9100ca9100cc1d00cc1d00cc1d00cc1d00cc1d00cc1d00cc1d00cc1d00cdb600cdb600cdb600cdb600cdb600cdb600cdb600cdb600cfce00cfce00cfce00cfce00cfce00cfce00cfce00cfce00d1c100d1c100d1c100d1c100d1c100d1c100d1c100d1c100d48200d48200d48200d48200d48200d48200d48200d48200d76800d76800d76800d76800d76800d76800d76800d76800db2600db2600db2600db2600db2600db2600db2600db2600de4200de4200de4200de4200de4200de4200de4200de4200e34800e34800e34800e34800e34800e34800e34800e34800e8c100e8c100e8c100e8c100e8c100e8c100e8c100e8c100efe200efe200efe200efe200efe200efe200efe200efe200f76100f76100f76100f76100f76100f76100f76100f7610101f90101f90101f90101f90101f90101f90101f90101f9010e83010e83010e83010e83010e83010e83010e83010e83011fba011fba011fba011fba011fba011fba011fba011fba011d5c011d5c011d5c011d5c011d5c011d5c011d5c011d5c011d36011d36011d36011d36011d36011d36011d36011d36011c10011c10011c10011c10011c10011c10011c10011c10011bf4011bf4011bf4011bf4011bf4011bf4011bf4011bf40119f90119f90119f90119f90119f90119f90119f90119f90119ec0119ec0119ec0119ec0119ec0119ec0119ec0119ec0118d60118d60118d60118d60118d60118d60118d60118d60118d30118d30118d30118d30118d30118d30118d30118d3
  | 25 => 0x1b96801b96801b96801b96801b96801b96801b96801b96801b96801b96801b96801b96801b96801b96801b96801b96801bab001bab001bab001bab001bab001bab001bab001bab001bab001bab001bab001bab001bab001bab001bab001bab001bd4301bd4301bd4301bd4301bd4301bd4301bd4301bd4301bd4301bd4301bd4301bd4301bd4301bd4301bd4301bd4301c1a301c1a301c1a301c1a301c1a301c1a301c1a301c1a301c1a301c1a301c1a301c1a301c1a301c1a301c1a301c1a301c72f01c72f01c72f01c72f01c72f01c72f01c72f01c72f01c72f01c72f01c72f01c72f01c72f01c72f01c72f01c72f01cfaf01cfaf01cfaf01cfaf01cfaf01cfaf01cfaf01cfaf01cfaf01cfaf01cfaf01cfaf01cfaf01cfaf01cfaf01cfaf01daa001daa001daa001daa001daa001daa001daa001daa001daa001daa001daa001daa001daa001daa001daa001daa001ea4b01ea4b01ea4b01ea4b01ea4b01ea4b01ea4b01ea4b01ea4b01ea4b01ea4b01ea4b01ea4b01ea4b01ea4b01ea4b01e6ff01e6ff01e6ff01e6ff01e6ff01e6ff01e6ff01e6ff01e6ff01e6ff01e6ff01e6ff01e6ff01e6ff01e6ff01e6ff01e5b601e5b601e5b601e5b601e5b601e5b601e5b601e5b601e5b601e5b601e5b601e5b601e5b601e5b601e5b601e5b601e3bd01e3bd01e3bd01e3bd01e3bd01e3bd01e3bd01e3bd01e3bd01e3bd01e3bd01e3bd01e3bd01e3bd01e3bd01e3bd01e2e001e2e001e2e001e2e001e2e001e2e001e2e001e2e001e2e001e2e001e2e001e2e001e2e001e2e001e2e001e2e001e06f01e06f01e06f01e06f01e06f01e06f01e06f01e06f01e06f01e06f01e06f01e06f01e06f01e06f01e06f01e06f01dfef01dfef01dfef01dfef01dfef01dfef01dfef01dfef01dfef01dfef01dfef01dfef01dfef01dfef01dfef01dfef01de9c01de9c01de9c01de9c01de9c01de9c01de9c01de9c01de9c01de9c01de9c01de9c01de9c01de9c01de9c01de9c01de7601de7601de7601de7601de7601de7601de7601de7601de7601de7601de7601de7601de7601de7601de7601de76
  | 26 => 0x3d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03d14a03c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603c05603b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03b36c03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03aa0f03a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a21203a212039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d32039d3203994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c03994c0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de0397de
  | 27 => 0x52afc052af4052ae9052adb052aca052ab6052a9e052a84052a66052a45052a200529f90529ce0529a005296f05293b0529030528c905288b05284a0528060527bf0527740527270526d605268205262b0525d00525730525120524ae0524470523dd05236f0522ff05228b05221405219a05211d05209c052019051f92051f08051e7b051deb051d57051cc1051c27051b8a051aea051a470519a10518f705184b05179b0516e80516320515790514bd0513fd05133b0512750511ac0510e005113505105b050f7d050e9d050db9050cd2050be8050afb050a0a05091705082105072705062a05052b05042805032205021905010d04fffd04feeb04fdd604fcbd04fba204fa8304f96204f83d04f71504f5ea04f4bc04f38b04f25704f12004efe604eea904ed6804ec2504eadf04e99604e84904e6fa04e5a704e45204e2fa04e19e04e03f04dede04dd7904dc1204daa804d93a04d7ca04d65604d4e004d36604d1ea04d06a04cee804cd6304cbda04ca4f04c8c104c73004c59c04c40504c3c104c21904c06f04bec204bd1104bb5e04b9a804b7ef04b63304b47404b2b304b0ee04af2604ad5c04ab8f04a9bf04a7ec04a61604a43d04a26104a083049ea1049cbd049ad60498ec04970004951004931e049128048f30048d35048b3804893704873404852e04832504811a047f0b047cfa047ae60478cf0476b604749a04727b047059046e35046c0e0469e40467b7046588046356046121045eea045caf045a720458330455f10453ac045164044f1a044ccd044a7d04482b0445d70445670442ff044095043e29043bb90439480436d304345c0431e2042f66042ce8042a660427e204255c0422d3042047041db9041b280418950415ff0413670410cc040e2f040b8f0408ed0406480403a10400f703fe4b03fb9c03f8eb03f63703f38103f0c903ee0d03eb5003e89103e5cf03e30a03e04303dd7a03daae03d7e003d50f03d23c03cf6703cc9003c9b603c6d903c3fb03c11a03be3703bb5103b86a03b57f03b29303afa403acb303a9c003a6cb03a3d303a0d9039ddd039ade
  | 28 => 0x6bfd306bfcf06bfb606bfa706bf7e06bf6506bf2906bf0606beb706be8a06be2a06bdf306bd8206bd4106bcbd06bc7206bbdb06bb8606badf06ba8006b9c706b95d06b89206b81f06b74106b6c406b5d606b54e06b44e06b3bc06b2aa06b20f06b0eb06b04506af0f06ae5f06ad1806ac5f06ab0606aa4206a8d806a80b06a68e06a5b706a42906a34806a1a906a0bd069f0d069e18069c56069b5706998406987b06969606958306938d069270069069068f42068d2a068bfa0689d106889706865c0685180682cc06817f067f22067dcb067b5d0679fd06777e067614067384067210066f70066df2066b410669ba0666f80665670662960660fb065e19065c750659820657d50654d106531a065006064e47064b2206495906462406445206410d063f31063bdc0639f70636930634a506312f062f38062bb40629b306261e062415062070061e5e061aaa06188f0614cc0612a7060ed4060ca70608c406068e06029c06005e05fc5c05fa1505f60405f3b305ef9505ed3c05e90e05e6ad05e3bf05e15705dcfc05da8b05d62205d3a805cf3205ccaf05c82905c59e05c10b05be7805b9d505b73a05b28905afe605ab2705a87b05a3af05a0fb059c2105996605947d0591b9058cc30589f70584f4058220057d0f057a34057515057232056d06056a1b0564e20561ef055ca90559af05545c05515a054bfb0548f1054385054074053afc0537e305325e052f3f0529ad0526860520e9051dba0518110514dc050f26050be90506280502e504fd1704f9cd04f3f404f0a304eabf04e76704e17704de1804d81e04d4b904ceb204cb4504c53504c1c204bba704b82f04b20904ae8904a85804a4d2049e97049b0a0494c5049133048ae304874a0480f1047d520476ef047349046cdc0469320462bb045f0a04588b0454d5044e4b044a8f0443fc04403a04399f0435d8042f34042b670424ba0420e7041a3104165a040f9c040bbf0404f804011603fa4803f66003ef8a03eb9d03e4bf03e0cd03d9e803d5f103cf0403cb0903c41403c01403b91703b51303ae1003aa0603a2fc039eee
  | 29 => 0x8599d08599708597f08596b08591e0858fb0858b10858810857ef0857b00857330856e80856140855ba0855090854a208538908531208522f0851ac085051084fbe084ea9084e0a084c6a084bbc084a750849ba0847d608470c0845940844bd0842960841b0084004083f12083caa083ba80839cb0838bd0836120834f50832e60831bd082ecf082d97082b57082a120826e208258f08231d0821bd081e4d081cde081a3b0818c008150e0813840810b1080f1b080b280809840806800804cf08009c07fedd07fba907f9de07f56a07f39107f02d07ee4807e99507e7a207e40e07e20f07dd1d07db0f07d74d07d53307d00407cddc07c9eb07c7b807c24a07c00907bbea07b99d07b3f307b19807ad4c07aae507a4fd07a289079e10079b9107956d0792e1078e3a078ba107854407829e077dcb077b1a0774820771c4076cc60769fc07632a076053075b2907584707513d074e4e0748fa074600073ebd073bb7073639073328072bad0728900722e8071fc00718100714db070f0b070bcc0703e507009a06faa006f74b06ef3006ebce06e5ae06e24206d9f206d67a06d03206ccb006c42e06c0a106ba3306b69c06ade806aa4506a3b306a00606972206936a068cb10688f0067fda067c0e06753106715b066817066436065d3506594c064fda064be50644c30640c506372606331d062bd80627c7061dfd0619e206127c060e5706046206003405f8ad05f47605ea5705e61705de7105da2805cfe105cb8e05c3c905bf6e05b50005b09d05a8ba05a44e0599b9059544058d440588c8057e0d05798805716b056cde056200055d6b0555340550960545960540f105389f0533f20528d005241b051baf0516f3050bb10506ee04fe6a04f99f04ee3e04e96c04e0d004dbf704d07804cb9804c2e504bdfe04b26404ad7704a4ad049fb9049404048f0a04862a04812a04755b04705404676104625404566d04515a04485404433b04373c04321e0429060423e30417cd0412a404097b04044c03f82203f2ee03e9b503e47c03d83f03d30203c9b803c47503b82703b2df03a98803a43c
  | 30 => 0x9f54209f53809f51609f4fb09f4a009f47309f41109f3d409f2fa09f2a809f20009f19f09f09009f01b09ef3309eeaf09ecfc09ec6309eb3709ea8e09e8ca09e80d09e6a209e5d609e34c09e26b09e0bd09dfcc09dd5509dc5209da6309d95009d5f009d4c809d29609d15e09ce3609ccec09ca7b09c92109c4ed09c37f09c0cb09bf4d09bb7309b9e309b6f009b55009b04809ae9409ab5f09a99c09a51309a33e099fcb099de609980e099615099261099059098b230989090985180982ef097c4b097a0e0975db097390096db0096b530966e5096479095d0a095a8b0955dc09534e094cc7094a2709453f094290093a5b093799093273092fa2092878092597092035091d4509144f09114c090baf09089e0900d208fdb008f7da08f4ab08eaf608e7b408e1a208de5208d5eb08d28a08cc4108c8d308be6708bae608b46308b0d508a7d508a437089d7e0899d3088eb3088af608840608803b0876a80872ce086ba80867c2085bf40857fc0850a0084c9b084278083e650836d70832b608263f08220f081a4b08160e080b5f08071307ff1f07fac707edaf07e94707e12007dcac07d17a07ccf807c4a007c01207b26007adc307a53c07a0930794e007902a0787750782b307746c076f9c0766b70761dc0755af0750c60747b70742c30733ef072eee0725b30720a6071406070eed07058807006506f10b06ebda06e24b06dd1006d00206cabc06c10506bbb406abdc06a67f069ca00697390689c4068452067a4d0674d2066485065efd0654d5064f4306416d063bd1063185062be1061b27061577060b0806055005f71e05f15b05e6cd05e10205cfe205ca0d05bf5d05b98005aafc05a515059a470594590582dc057ce40571f9056bf9055d28055720054c19054609053437052e1f0522fd051cdd050dc90507a104fc6704f63804e41b04dde404d29004cc5404bd0204b6be04ab5404a5090492a9048c580480d7047a80046af804649b0459070452a304400a0439a1042dfb04278b0417d404115f0405a603ff2c03ec6403e5e503da1b03d39703c3ba03bd3103b15a03aacc
  | 31 => 0xb93bc0b93ae0b93820b93610b92ed0b92b60b923b0b91f10b90d90b90750b8fa60b8f2f0b8ddb0b8d4d0b8c310b8b910b891b0b885e0b86e90b861a0b83e00b82f90b81380b803e0b7cff0b7bed0b79d80b78b30b75970b745c0b71f90b70aa0b6bc70b6a5c0b67a20b66250b62280b60950b5d8f0b5bea0b56880b54c90b51700b4f9f0b4ac60b48df0b453b0b43410b3bf80b39e30b35e90b33c20b2e090b2bcc0b27880b25390b1dc00b1b580b16c30b14490b0dbb0b0b2c0b064d0b03ac0afa0e0af7510af2200aef530ae7ec0ae50a0adf900adc9b0ad31c0ad0100aca480ac72b0abef50abbc20ab5b30ab26f0aa68f0aa3320a9cd30a99640a905f0a8cdd0a86370a82a30a77310a73850a6c970a68dc0a5f0e0a5b3f0a540b0a502b0a42240a3e2b0a36ac0a32a30a280f0a23f30a1c310a18040a0ab70a067409fe6b09fa1909eec909ea6409e21a09dda509cd9609c90909c07809bbdb09afd309ab2509a253099d95098e890989b70980a3097bc1096f09096a160960c7095bc50949ce0944b7093b240935ff09289609235e09199309144c09039f08fe4608f43b08eed508e0cb08db5408d11108cb8c08b7d508b23c08a7bc08a21508936b088db40882ff087d3b086b1208653d085a4e08546c08452d083f3c08341b082e1d0818cf0812c008076708014a07f17c07eb5107dfc807d99107c61007bfca07b40f07adbc079d68079708078b1e0784b2076dfb07677f075b640754dc07440b073d77073130072a910715e6070f390702c606fc0f06eaca06e40606d76b06d09e06b8ae06b1d206a50b069e26068c7206858206789806719d065bf10654eb0647da0640ca062eb506279b061a6706134505fa4e05f32005e5c905de9305cc2105c4e105b76b05b0220599a20592500584bb057d60056aa105633e05558c054e2105345a052ce6051f1905179e05049804fd1504ef2d04e7a304d07e04c8ed04baed04b35504a011049872048a5e0482b90468590460ad045284044ad204375a042fa20421660419a904021003fa4e03ec0103e43903d09903c8cd03ba7103b29f
  | 32 => 0xd34940d34830d344b0d34230d33950d33520d32bf0d32670d310d0d30960d2f9e0d2f110d2d780d2cd00d2b7b0d2abe0d27ae0d26cf0d25120d241d0d216c0d205c0d1e450d1d1f0d19240d17e00d15660d140d0d104f0d0edb0d0c050d0a7b0d03d30d02250cfee20cfd1e0cf84a0cf66c0cf2cf0cf0dc0cea400ce8300ce4300ce20a0cdc300cd9ef0cd5980cd3420cca330cc7bd0cc3000cc0750cb98b0cb6e70cb1d00caf170ca5ef0ca3180c9da30c9ab70c92cf0c8fca0c89ff0c86e50c79cf0c76920c705f0c6d100c641d0c60b40c5a2b0c56ad0c4b060c476d0c40870c3cda0c32ef0c2f290c27f10c24170c15550c115c0c09c50c05b80bfad60bf6b20beec60bea8e0bdc860bd8320bcff10bcb8b0bbfba0bbb3c0bb2aa0bae190b9b080b96580b8d670b88a40b7be10b77070b6dc70b68db0b588d0b53870b49f40b44dc0b37380b32090b282b0b22ea0b0efc0b099f0aff6c0af9fd0aeb7b0ae5f70adb7a0ad5e50ac3790abdcb0ab3000aad400a9dee0a981a0a8d0a0a87250a6ec30a68c30a5d5e0a574d0a47240a40ff0a35580a2f220a1aba0a146e0a087e0a022309f13b09eacd09de9a09d81c09bfae09b91809ac9e09a5f8099452098d9a0980e1097a1a0963e9095d0e0950130949290936d3092fd70922a2091b9808febc08f79c08ea2208e2f308cff008c8b108bb0008b3b3089be1089482088696087f29086b8b08640f0855ed084e6408324d082ab1081c560814ad08007a07f8c307ea3607e27207c93c07c16907b2aa07aaca07960f078e21077f3407773c0756e7074edd073fbc0737a807226b071a4a070aff0702d306e86a06e03206d0bb06c87706b2c806aa79069adb0692820673b7066b51065b8c06531c063d030634890624a0061c1c0600ba05f82c05e82005df8805c91805c07705b04c05a7a30584f3057c3f056bf2056337054c740543b1053349052a7d050e5c05058904f50604ec2c04d52504cc4304bbaa04b2c10492510489610478b1046fbb04587c044f80043ebc0435ba04191a04101303ff3d03f63103dec603d5b403c4cf03bbb8
  | 37 => 0x63000063100063100063100063100063100063100063200063100063100063300063300063200063300063300063400063300063400063300063500063500063500063500063700063600063800063700063900063900063a00063a00063c00063a00063b00063c00063d00063d00063e00063f00064000063f00064100064200064300064300064500064500064700064600064700064800064b00064b00064d00064e00065000064e00065100065100065500065400065700065700065a00065800065a00065b00065e00065e00066000066200066500066400066600066700066b00066a00066e00066f00067300067000067400067500067900067900067c00067f00068200068100068400068600068a00068a00068f00069100069400069100069600069700069c00069c0006a10006a20006a80006a60006ab0006ae0006b20006b20006b80006bb0006c00006bd0006c30006c40006ca0006cb0006d10006d40006da0006d80006de0006e20006e80006e90006ef0006f30006fa0006f50006fc0006ff00070700070700070f00071400071c00071a00072200072600072f00072f00073800073e00074700074200074b00075000075b00075c00076600076b00077500077400077f00078500079100079200079e0007a50007b10007aa0007b70007bf0007cb0007ce0007dc0007e40007f20007f100080000080900081800081c00082c00083600084700084300085500086000087200087800088b0008970008ac0008ad0008c30008d00008e70008ef00090600091600092f00092a00094500095700097300097f00099c0009b10009d10009d70009f9000a11000a36000a47000a6d000a8a000ab5000aba000ae8000b0a000b3b000b55000b8b000bb5000bef000c07000c47000c7a000cc2000cee000d3d000d7f000dd7000df3000e57000eac000f1d000f6e000ff00010650010fe0011610012130012bb0013930014470015500016550017a40018a2001a50001c16001e630020b60024050027d8002d0e0032f6003c3d004933005e76005d53005d53005c94005c94
  | 38 => 0xdef000def000def000def000dee000dee000df0000df0000def000def000df1000df1000df2000df2000df4000df4000df4000df4000df6000df6000df7000df7000dfa000dfa000df9000df9000dfc000dfc000e01000e01000e04000e04000e02000e02000e06000e06000e08000e08000e0d000e0d000e0e000e0e000e14000e14000e16000e16000e1b000e1b000e1c000e1c000e21000e21000e26000e26000e2d000e2d000e2e000e2e000e35000e35000e3b000e3b000e42000e42000e3e000e3e000e48000e48000e4e000e4e000e55000e55000e58000e58000e62000e62000e68000e68000e73000e73000e73000e73000e7f000e7f000e85000e85000e91000e91000e95000e95000ea1000ea1000eaa000eaa000eb7000eb7000eb6000eb6000ec4000ec4000ece000ece000edc000edc000ee3000ee3000ef2000ef2000efd000efd000f10000f10000f12000f12000f25000f25000f30000f30000f45000f45000f4d000f4d000f61000f61000f70000f70000f87000f87000f84000f84000f9c000f9c000fae000fae000fc7000fc7000fd4000fd4000fed000fed00100200100200101f00101f00102700102700104700104700105e00105e0010810010810010920010920010b50010b50010d10010d10010fb0010fb00110100110100112d00112d00114f00114f00117e00117e0011980011980011cd0011cd0011f60011f600122e00122e0012470012470012860012860012b80012b80012ff0012ff00132b00132b0013790013790013ba0013ba00141100141100142f00142f0014910014910014e60014e60015560015560015a70015a700162700162700169d00169d0017340017340017980017980018480018480018f00018f00019c80019c8001a7c001a7c001b83001b83001c89001c89001dd7001dd7001ed6001ed60020830020830022490022490024950024950026e90026e9002a38002a38002e09002e0900333f00333f00392800392800426e00426e004f64004f640064a70064a70063840063840063840063840062c50062c50062c40062c4
  | 39 => 0x1f0b001f0b001f0b001f0b001f0c001f0c001f0c001f0c001f0f001f0f001f0f001f0f001f14001f14001f14001f14001f19001f19001f19001f19001f1d001f1d001f1d001f1d001f27001f27001f27001f27001f31001f31001f31001f31001f37001f37001f37001f37001f44001f44001f44001f44001f50001f50001f50001f50001f64001f64001f64001f64001f6e001f6e001f6e001f6e001f83001f83001f83001f83001f95001f95001f95001f95001fb1001fb1001fb1001fb1001fb8001fb8001fb8001fb8001fd7001fd7001fd7001fd7001ff0001ff0001ff0001ff00020130020130020130020130020290020290020290020290020520020520020520020520020750020750020750020750020a10020a10020a10020a10020ba0020ba0020ba0020ba0020ee0020ee0020ee0020ee00211a00211a00211a00211a0021570021570021570021570021800021800021800021800021c70021c70021c70021c700220200220200220200220200224f00224f00224f00224f0022710022710022710022710022cc0022cc0022cc0022cc00231b00231b00231b00231b0023840023840023840023840023d40023d40023d40023d400244d00244d00244d00244d0024be0024be0024be0024be0025500025500025500025500025b30025b30025b30025b300265e00265e00265e00265e0027040027040027040027040027d60027d60027d60027d600288900288900288900288900298b00298b00298b00298b002a8f002a8f002a8f002a8f002bd9002bd9002bd9002bd9002cda002cda002cda002cda002e84002e84002e84002e8400304500304500304500304500328e00328e00328e00328e0034e30034e30034e30034e300382f00382f00382f00382f003bff003bff003bff003bff00413300413300413300413300471c00471c00471c00471c005060005060005060005060005d55005d55005d55005d550072960072960072960072960071740071740071740071740071720071720071720071720070b40070b40070b40070b40070b30070b30070b30070b3
  | 40 => 0x44c00044c00044c00044c00044c00044c00044c00044c00044ce0044ce0044ce0044ce0044ce0044ce0044ce0044ce0044e20044e20044e20044e20044e20044e20044e20044e200450400450400450400450400450400450400450400450400452b00452b00452b00452b00452b00452b00452b00452b0045670045670045670045670045670045670045670045670045ac0045ac0045ac0045ac0045ac0045ac0045ac0045ac00460a00460a00460a00460a00460a00460a00460a00460a0046540046540046540046540046540046540046540046540046d30046d30046d30046d30046d30046d30046d30046d30047560047560047560047560047560047560047560047560047ff0047ff0047ff0047ff0047ff0047ff0047ff0047ff00489c00489c00489c00489c00489c00489c00489c00489c00497b00497b00497b00497b00497b00497b00497b00497b004a66004a66004a66004a66004a66004a66004a66004a66004b91004b91004b91004b91004b91004b91004b91004b91004c8b004c8b004c8b004c8b004c8b004c8b004c8b004c8b004e19004e19004e19004e19004e19004e19004e19004e19004fc8004fc8004fc8004fc8004fc8004fc8004fc8004fc80051fc0051fc0051fc0051fc0051fc0051fc0051fc0051fc00544700544700544700544700544700544700544700544700577f00577f00577f00577f00577f00577f00577f00577f005b43005b43005b43005b43005b43005b43005b43005b4300606a00606a00606a00606a00606a00606a00606a00606a00664d00664d00664d00664d00664d00664d00664d00664d006f87006f87006f87006f87006f87006f87006f87006f87007c72007c72007c72007c72007c72007c72007c72007c720091af0091af0091af0091af0091af0091af0091af0091af009088009088009088009088009088009088009088009088009081009081009081009081009081009081009081009081008fc0008fc0008fc0008fc0008fc0008fc0008fc0008fc0008fbe008fbe008fbe008fbe008fbe008fbe008fbe008fbe
  | 41 => 0x981c00981c00981c00981c00981c00981c00981c00981c00981c00981c00981c00981c00981c00981c00981c00981c00987f00987f00987f00987f00987f00987f00987f00987f00987f00987f00987f00987f00987f00987f00987f00987f009943009943009943009943009943009943009943009943009943009943009943009943009943009943009943009943009a98009a98009a98009a98009a98009a98009a98009a98009a98009a98009a98009a98009a98009a98009a98009a98009c46009c46009c46009c46009c46009c46009c46009c46009c46009c46009c46009c46009c46009c46009c46009c46009ed5009ed5009ed5009ed5009ed5009ed5009ed5009ed5009ed5009ed5009ed5009ed5009ed5009ed5009ed5009ed500a21600a21600a21600a21600a21600a21600a21600a21600a21600a21600a21600a21600a21600a21600a21600a21600a6be00a6be00a6be00a6be00a6be00a6be00a6be00a6be00a6be00a6be00a6be00a6be00a6be00a6be00a6be00a6be00ac5700ac5700ac5700ac5700ac5700ac5700ac5700ac5700ac5700ac5700ac5700ac5700ac5700ac5700ac5700ac5700b53300b53300b53300b53300b53300b53300b53300b53300b53300b53300b53300b53300b53300b53300b53300b53300c1d900c1d900c1d900c1d900c1d900c1d900c1d900c1d900c1d900c1d900c1d900c1d900c1d900c1d900c1d900c1d900d6da00d6da00d6da00d6da00d6da00d6da00d6da00d6da00d6da00d6da00d6da00d6da00d6da00d6da00d6da00d6da00d58c00d58c00d58c00d58c00d58c00d58c00d58c00d58c00d58c00d58c00d58c00d58c00d58c00d58c00d58c00d58c00d56300d56300d56300d56300d56300d56300d56300d56300d56300d56300d56300d56300d56300d56300d56300d56300d48e00d48e00d48e00d48e00d48e00d48e00d48e00d48e00d48e00d48e00d48e00d48e00d48e00d48e00d48e00d48e00d47e00d47e00d47e00d47e00d47e00d47e00d47e00d47e00d47e00d47e00d47e00d47e00d47e00d47e00d47e00d47e
  | 42 => 0x153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150153150157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490157490160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae0160ae017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017320017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024017024016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016ea6016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016d0d016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a016c9a
  | 43 => 0x2e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402e34402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402cf5402c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602c45602bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf02bfaf
  | 44 => 0x3f30c03f30403f2f903f2eb03f2dc03f2c903f2b503f29e03f28403f26803f24903f22803f20503f1df03f1b703f18d03f15f03f13003f0fe03f0ca03f09303f05a03f01e03efe003efa003ef5d03ef1703eed003ee8503ee3903edea03ed9803ed4403ecee03ec9503ec3a03ebdc03eb7c03eb1a03eab503ea4e03e9e403e97803e90a03e89903e82603e7b003e73803e6bd03e64003e5c103e53f03e4bb03e43403e3ab03e32003e29203e20203e16f03e0da03e04303dfaa03df0d03de6f03ddce03dd2b03dc8503dbdd03db3203da8603d9d703d92503d87103d7bb03d70203d64703d58a03d4ca03d40803d34303d27c03d1b303d0e803d01a03cf4903ce7703cda203ccca03cbf103cb1503ca3603c95603c87303c78d03c6a603c5bc03c4cf03c3e103c2f003c1fc03c10703c00f03bf1403be1803bd1903bc1803bb1403ba0f03b90603b7fc03b6ef03b5e003b4cf03b3bc03b2a603b18e03b07303af5703ae3803ad1703abf303aacd03a9a503a87b03a74f03a62003a4ef03a3bc03a5d903a49203a34803a1fc03a0ad039f5d039e0a039cb5039b5e039a040398a903974b0395ea0394880393240391bd039054038ee9038d7b038c0c038a9a0389260387b00386380384bd0383410381c2038041037ebd037d38037bb1037a2703789b03770d03757d0373eb0372570370c1036f28036d8e036bf1036a520368b103670e0365690363c103621803606d035ebf035d0f035b5e0359aa0357f403563c0354820352c6035108034f48034d86034bc20349fc03483303466903449d0342cf0340fe033f2c033d58033b810339a90337cf0335f2033414033234033052032e6d032c87032a9f0328b50326c90324db0322eb0320fa031f06031d10031b1903191f031723031526031327031126030f23030d1e030b1703090e0307040304f80302e90300d902fec702fcb302fa9e02f88602f66d02f45202f23502f01602edf502ebd302e9af02e78902e56102e33702e10c02dedf02dcb002da7f02d84d02d61802d3e202d1ab02cf7102cd3602caf902c8ba02c67a02c43802c1f4
  | 45 => 0x5293105292f05291805290e0528ea0528d80528a605288d05284c05282b0527dd0527b50527590527290526c00526880526120525d205254d05250505247405242505238505232e052281052222052167052101052039051fcb051ef5051e7f051d9c051d1e051c2e051ba9051aaa051a1e05191205187e0517650516c90515a20514fe0513cb05131f0511de05112b050fdd050f22050dc6050d05050b9b050ad205095c05088b05070605062e05049d0503bd05022005013804ff8c04fe9d04fce504fbef04fa2904f92c04f75904f65404f47504f36904f17d04f06904ee7004ed5504eb4f04ea2c04e81a04e6f004e4d004e39f04e17404e03b04de0204dcc304da7d04d93704d6e504d59704d33804d1e304cf7804ce1c04cba504ca4204c7be04c65404c3c404c25204bfb704be3e04bb9604ba1704b76204b5db04b31b04b18e04aec104ad2d04aa5404a8b904a5d504a43304a143049f9b049c9f049af00497e804963204931f049162048e42048c7f04895504878b048455048285047f44047d6d047a1f0478420474eb047306046fa4046db9046a4a0468590464e10462ea045f66045d690459d90457d504543c045232044e8e044c7d0448cf0446b80442fe0440e2043d1e043afb04372d04350504312c042efd042b1a0428e60424f90422be041ec7041c87041887041641041236040fea040bd504098304056504030e03fee503fc8803f85703f5f403f1ba03ef5103eb0d03e89f03e45203e1df03dd8903db1003d6b003d43203cfca03cd4603c8d503c64c03c1d303bf4503bac303b82f03b3a403b10b03ac7803a9da03a53f03a29c039df8039b510396a50393f8038f44038c920387d603852003805c037da20378d6037616037142036e7e0369a30366da0361f8035f2a035a4103576f03527e034fa7034aaf0347d40342d5033ff6033af003380c033300033018032b040328190322fe03200e031aee0317fa0312d2030fdb030aad0307b203027f02ff7f02fa4502f74202f20302eefb02e9b602e6ab02e16002de5102d90102d5ef02d09902cd8302c82802c50f
  | 46 => 0x660ef0660e90660d50660c606609106607606603c066017065fb0065f7f065f1d065ee3065e49065e03065d7c065d2c065c5b065c00065b52065aed0659eb06597b0658a606582c0656f60656700655750654e606537b0652e00651be06511a064f7d064ecd064d85064ccc064afc064a370648c90647fa0645f806451e06438a0642a6064070063f81063dc8063cd0063a680639640637850636770633dd0632c50630c1062f9f062cd3062ba606297c0628450625480624070621b806206d061d3f061be90619750618160614b606134c0610b5060f42060bb3060a350607790605f20602320600a005fdc005fc2505f83505f68f05f38b05f1dc05edbe05ec0505e8de05e71c05e2ce05e10105ddb805dbe205d76605d58605d21905d03005cb8805c99505c60605c40a05bf3305bd2d05b97d05b76e05b26c05b05205ac8105aa6005a53105a306059f13059cdf059784059546059133058eec0589670587180582e405808c057adc05787b0574270571bd056be5056972056500056284055c820559fe05556c0552df054cb5054a1f0545700542d2053c800539d905350b05325d052be505292e052442052183051ae505181d0513160510470509830506ab05018704fea804f7bf04f4d804ef9704eca904e59b04e2a404dd4a04da4c04d31c04d01504caa104c79404c04104bd2c04b79d04b48104ad0c04a9e804a44104a11604998104964f04908e048d550485a1048261047c8704794004716d046e2004682e0464da045ce804598d0453850450240448150444ac043e8e043b200432f5042f8004294c0425d2041d8a041a090413c00410390407d804044b03fdee03fa5b03f1df03ee4603e7d703e43803dba403d7ff03d17c03cdd203c52703c17803bae303b72e03ae6a03aab003a40a03a04b0397730393ae038cf703892e038042037c730375ab0371d80368d70364ff035e28035a4c035139034d5803467103428c03396703357d032e89032a9b032165031d7303167103127b03093503053b02fe2e02fa3002f0db02ecd902e5bf02e1ba02d85802d44e02cd2a02c91e
  | 47 => 0x79c3e079c37079c1d079c09079bc3079ba0079b55079b26079a80079a410799c10799760798a807984f07979d0797380795ed0795780794930794110792b8079228079112079076078e88078ddc078c93078bdb0789f70789320787b80786e50784540783720781c40780d6077e6c077d70077b92077a8a07775507763d07742b077308077016076ee4076ca4076b660767900766430763d0076278075eff075d98075af607598407550f07538d0750b8074f2b074b310749960746930744ec073fda073e24073aef07392e0734b20732e4072f82072da80727fc07261307228007208d071b8f07198e0715ce0713c1070d7e070b6307077307054c06ffd406fda006f98406f74506f06f06ee2206e9d806e78006e18b06df2706dab106d84206d0dc06ce5e06c9bb06c73306c0c606be3206b96406b6c506aed206ac2506a72c06a475069d93069ad00695ad0692e0068a62068787068239067f54067802067511066f9b066ca006639f066097065af70657e5065026064d0906474306441c063a9a063767063178062e3b0626110622c9061cb6061964060f66060c080605cd06026705f9d705f66605f00705ec8c05e21905de9305d80e05d47f05cb8e05c7f505c14d05bdab05b2c605af1805a84d05a497059b4b05978b05909e058cd6058186057db30576a40572c805692205653d055e10055a23054e6d054a76054329053f2a0535300531280529bc0525ad05199405157b050df10509d004ff8804fb5f04f3b804ef8804e31704dede04d71a04d2d904c84704c3fe04bc2004b7d104ab0e04a6b6049ebc049a5d048f85048b1f04830e047ea004718f046d1b0464f004607504555e0450dc04489b0444120436bb04322b0429d304253e0419eb04154f040ce204084103faa803f60003ed7e03e8d003dd4a03d89603d00103cb4803bd7703b8b803b01003ab4c039f96039acd039214038d45037f40037a6d0371a3036ccb0360ed035c10035337034e56034025033b3f033257032d6d03216a031c7b031387030e9403004002fb4902f24702ed4d02e12d02dc2f02d32302ce21
  | 48 => 0x8d94908d93f08d91d08d90408d8ac08d88108d82308d7eb08d71508d6c808d62b08d5d008d4cd08d46008d38708d30c08d12b08d09a08cf7e08cedf08cd2b08cc7b08cb2408ca6508c7ea08c71808c58108c4a108c24208c15108bf7e08be7e08bac408b9ae08b79908b67608b36908b23508afe608aea408aa8708a93208a6a408a54008a18b08a016089d4f089bcc08963b0894a408919a088ff5088b960889e108869e0884da087f26087d500879d00877eb0872e80870f4086d3c086b390863e10861ca085dd2085bae0856060853d1084fa1084d5f08461d0843c9083f5e083cfd0836b7083446082fa5082d26082416082183081ca6081a06081322081074080b600808a407ffe407fd1607f7ca07f4f007ed7307ea8907e50907e21307d75c07d45307ce9807cb8307c36f07c04b07ba5d07b72c07ad0307a9c107a39d07a0500797ac079450078dfb078a93077e50077ad607744a0770c40767910763fe075d410759a1074e21074a72074383073fc8073610073248072b2b0727570719a20715be070e6e070a7f07003f06fc4206f4c606f0be06e40006dfea06d83e06d41d06c96306c53606bd5e06b92606aa1906a5d2069dcd06997b068e460689e80681ba067d52066f72066afe0662a3065e2406527e064df40645720640de06309b062bf906234d061ea106128d060dd706050606004705f15f05ec9405e39c05dec705d24e05cd6f05c45505bf6d05ae1505a921059fe0059ae3058e09058902057fa0057a91056ac60565ac055c290557070549d40544a9053b070535d405238f051e5105148f050f4a0501c304fc7504f29604ed4104dcb004d75204cd5704c7f204ba2004b4b304aa9c04a52804921a048c9d04826c047ce9046ed1046947045efe04596c04483b0442a20438410432a304244f041eaa041434040e8903fadb03f52903ea9d03e4e503d65b03d09d03c5fe03c03b03ae8a03a8c2039e0f03984203898a0383b70378f503731d035efb03591f034e4c03486b03398a0333a40328c40322da0310d1030ae302fff502fa0402eb0402e50f02da1602d41c
  | 49 => 0xa18270a181a0a17ef0a17d10a17640a17310a16c10a167d0a15750a15190a145c0a13f00a12b60a12360a11320a10a20a0e4b0a0da00a0c4d0a0b910a09830a08b30a07190a06380a032f0a02380a005309ff4b09fc6e09fb5209f92709f7fa09f2e509f19c09ef1e09edc509ea1509e8a809e5e509e46709df5a09ddc609dab709d91309d49a09d2e209cf9109cdc809c6dc09c4fa09c15b09bf6a09ba2209b81d09b43909b22409ab2509a8f909a4cd09a292099c87099a380995ca09936c09896f0986f6098238097fb10978d909763e097140096e950965ac0962ec095da8095ad8095344095062094ade0947ec093ca509399c0933cf0930b709286409253a091f2d091bf309113b090dec09079d09044008fb3908f7ca08f13e08edc008df3108db9b08d4c708d12308c76108c3ac08bc9b08b8d708ac6208a88a08a13a089d540892e8088ef208876808836408742908700f08684408641d0859070854d0084ccc084888083a7308361c082ddd082978081dc308194e0810d9080c5807f9bb07f52507ec6f07e7cd07db7507d6c207cdda07c91b07b98307b4b307ab9307a6b70799cb0794e1078b8f0786980773eb076ee307655a0760450752c9074da70743ee073ec0072dca07288c071ea1071958070b550705ff06fbe606f68506e07c06db0a06d0bd06cb4006bcb906b72f06acb806a7240694f0068f4e0684ab067efe067000066a47065f7a0659b8064441063e70063376062d9c061e2c061846060d2806073905f3f405edf905e2b405dcaf05ccd805c6c905bb6105b54a059c99059674058ae40584b705747c056e46056295055c560548270541de05360c052fbb051f2a0518d0050ce105068004eef704e88b04dc7e04d60b04c52804bead04b28504ac0304971704908d048449047db7046c920465f904599d0452ff0438830431dc042567041ebb040d550406a203fa1903f36003dde103d72203ca8303c3bf03b22603ab5d039ead0397de037f1303783e036b7d0364a40352e0034c02033f3203385003226f031b88030eab0307c002f5db02eeed02e20302db10
  | _ => 0

open private node grid_cos_bounds testRange test_range_sound from ShorResearch.SimultaneousAndSharpCeiling

private def runRowEntry (k i : ℕ) := (packedRunRows k >>> (24*i)) % 16777216

private def stagePotential (l j i : ℕ) :=
  runRowEntry (if j = 0 then 0 else (l-5)*16+4+j) (min i (511-i))

private def stageEntry (l j i : ℕ) :=
  let k := min i (1023-i)
  if j = 0 then runRowEntry (l-4) k
  else if j < l then 1000000 else (node 1 k+99)/100

private def allCells (f : ℕ → Bool) := testRange (fun j => testRange f (32*j) 32) 0 16

private theorem cells_true {f : ℕ → Bool} (h : allCells f = true) {i : ℕ} (hi : i < 512) :
    f i = true := by
  have outer := test_range_sound h (i := i/32) (by omega)
  simp only [zero_add] at outer
  have inner := test_range_sound outer (Nat.mod_lt i (by decide : 0 < 32))
  simpa only [Nat.div_add_mod] using inner

private def freeEntryCheck (l i : ℕ) : Bool :=
  let L := 2^l
  let w := runRowEntry (l-4) i
  let a := node 0 (512-i)
  decide (1000000^2*(2*L^3+L) ≤ 3*L^4*w^2 ∨
    0 < a ∧ 1000000^2*(L*a+100000000)*100000000^2 ≤ L^4*w^2*a^3)

private def stageCheck (l j i : ℕ) : Bool :=
  Nat.ble (stageEntry l j i * stagePotential l j (i/2) +
    stageEntry l j (512+i)*stagePotential l j ((512+i)/2))
    (1000000 * stagePotential l (j+1) i)

private def finalCheck (l b num i : ℕ) : Bool :=
  Nat.ble (1000*stagePotential l (l+b) i) (num*stagePotential l 0 i)

private theorem checked_free (l : ℕ) (h : 5 ≤ l ∧ l ≤ 7) :
    allCells (freeEntryCheck l) = true := by
  obtain ⟨_,_⟩ := h
  interval_cases l <;> decide +kernel

private theorem checked_five : testRange (fun j => allCells (stageCheck 5 j)) 0 10 = true := by decide +kernel
private theorem checked_six : testRange (fun j => allCells (stageCheck 6 j)) 0 12 = true := by decide +kernel
private theorem checked_seven : testRange (fun j => allCells (stageCheck 7 j)) 0 13 = true := by decide +kernel

private theorem checked_final : allCells (finalCheck 5 5 991) = true ∧
    allCells (finalCheck 6 5 761) = true ∧ allCells (finalCheck 6 6 866) = true ∧
    allCells (finalCheck 7 6 662) = true := by decide +kernel

private theorem checked_potential : allCells (fun i => Nat.ble 250000 (stagePotential 5 0 i) &&
    Nat.ble (stagePotential 5 0 i) 1000000) = true := by decide +kernel

private theorem trig_cell {i : ℕ} (hi : i < 1024) {x : ℝ}
    (hl : (i:ℝ) ≤ 1024*x) (hu : 1024*x ≤ i+1) :
    let k := min i (1023-i)
    100000000*|Real.cos (Real.pi*x)| ≤ node 1 k ∧
      (node 0 (512-k):ℝ) ≤ 100000000*|Real.sin (Real.pi*x)| := by
  intro k
  have half {j : ℕ} (hj : j < 512) {y : ℝ} (ha : (j:ℝ) ≤ 1024*y) (hb : 1024*y ≤ j+1) :
      100000000*|Real.cos (Real.pi*y)| ≤ node 1 j ∧
      (node 0 (512-j):ℝ) ≤ 100000000*|Real.sin (Real.pi*y)| := by
    let a := Real.pi*j/1024
    let b := Real.pi*y
    have h₁ : 0 ≤ a := by dsimp [a]; positivity [Real.pi_pos]
    have h₂ : a ≤ b := by dsimp [a,b]; linarith only [mul_le_mul_of_nonneg_left ha Real.pi_pos.le]
    have h₃ : b ≤ Real.pi/2 := by
      have m : (j:ℝ)+1 ≤ 512 := by exact_mod_cast hj
      dsimp only [b]
      linarith only [mul_le_mul_of_nonneg_left (hb.trans m) Real.pi_pos.le]
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi h₁ (by linarith [Real.pi_pos] : b ≤ Real.pi) h₂
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h₃ h₂
    have s := (grid_cos_bounds (512-j) (by omega)).1
    rw [show Real.pi*(512-j:ℕ)/1024 = Real.pi/2-a by rw [Nat.cast_sub hj.le]; dsimp [a]; ring,
      Real.cos_pi_div_two_sub] at s
    have cp := Real.cos_nonneg_of_mem_Icc (show b ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos],h₃⟩)
    have sp := Real.sin_nonneg_of_nonneg_of_le_pi (h₁.trans h₂) (by linarith [Real.pi_pos] : b ≤ Real.pi)
    change 100000000*|Real.cos b| ≤ _ ∧ _ ≤ 100000000*|Real.sin b|
    rw [abs_of_nonneg cp,abs_of_nonneg sp]
    constructor
    · have h := (grid_cos_bounds j hj.le).2
      change 100000000*Real.cos a ≤ _ at h
      linarith only [h,hcos]
    · linarith only [s,hsin]
  by_cases side : i < 512
  · exact (show k = i by dsimp [k]; omega) ▸ half side hl hu
  · have h : k = 1023-i := by dsimp [k]; omega
    have ek : (k:ℝ) = 1023-i := by rw [h,Nat.cast_sub (by omega : i ≤ 1023)]; norm_num
    have a := half (j := k) (by omega) (y := 1-x) (by linarith) (by linarith)
    rwa [mul_sub,mul_one,Real.cos_pi_sub,Real.sin_pi_sub,abs_neg] at a

private theorem cubic_envelope {P L a s : ℝ} (p : 0 ≤ P) (a₀ : 0 < a) (h : a ≤ s)
    (hh : L*a+1 ≤ P*a^3) : L*s+1 ≤ P*s^3 := by
  have nn : 0 ≤ P*a^2-L := by
    by_contra! neg
    nlinarith only [hh,mul_neg_of_neg_of_pos neg a₀]
  have more := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a₀.le h 2) p
  have e := mul_le_mul (sub_le_sub_right more L) h a₀.le (nn.trans (sub_le_sub_right more L))
  nlinarith only [hh,e]

private noncomputable def runStageWeight (l j : ℕ) (x : ℝ) : ℝ :=
  if j = 0 then Real.sqrt (runWeight (2^l) x) else if j < l then 1 else |Real.cos (Real.pi*x)|

private theorem stage_majorant {l j i : ℕ} (hlen : 5 ≤ l ∧ l ≤ 7) (hi : i < 1024)
    {x : ℝ} (hl : (i:ℝ) ≤ 1024*x) (hu : 1024*x ≤ i+1) :
    runStageWeight l j x ≤ (stageEntry l j i : ℝ)/1000000 := by
  let k := min i (1023-i)
  have hk : k < 512 := by dsimp [k]; omega
  obtain ⟨cq,sq⟩ := trig_cell hi hl hu
  by_cases hz : j = 0
  · subst j
    let L := 2^l
    let w := runRowEntry (l-4) k
    let a := node 0 (512-k)
    have row := cells_true (checked_free l hlen) hk
    change decide (_ ∨ _) = true at row
    replace row := of_decide_eq_true row
    change Real.sqrt (runWeight L x) ≤ (w:ℝ)/1000000
    apply (Real.sqrt_le_left (by positivity)).mpr
    have lp : (0:ℝ) < L := by dsimp [L]; positivity
    rcases row with cap | ⟨ap,env⟩
    · have chk : (1000000:ℝ)^2*(2*L^3+L) ≤ 3*(L:ℝ)^4*w^2 := by exact_mod_cast cap
      have h := weight_cap L x
      apply le_of_mul_le_mul_right (a := 3*(L:ℝ)^4) _ (by positivity)
      nlinarith only [h,chk]
    · have sp : 0 < (a:ℝ)/100000000 := by positivity
      have lower : (a:ℝ)/100000000 ≤ |Real.sin (Real.pi*x)| := by
        change (a:ℝ) ≤ 100000000*_ at sq
        linarith
      have chk : (1000000:ℝ)^2*((L:ℝ)*a+100000000)*100000000^2 ≤ (L:ℝ)^4*w^2*a^3 := by
        exact_mod_cast env
      have cub := cubic_envelope (P := ((w:ℝ)/1000000)^2*L^4) (L := (L:ℝ))
        (by positivity) sp lower (by nlinarith only [chk])
      apply le_of_mul_le_mul_right (a := (L:ℝ)^4*|Real.sin (Real.pi*x)|^3) _
        (by positivity [sp.trans_le lower])
      nlinarith only [weight_sine L x,cub]
  · by_cases early : j < l
    · norm_num [runStageWeight,stageEntry,hz,early]
    · have div : node 1 k ≤ ((node 1 k+99)/100)*100 := by omega
      have cast : (node 1 k:ℝ) ≤ (((node 1 k+99)/100:ℕ):ℝ)*100 := by exact_mod_cast div
      simp only [runStageWeight,stageEntry,ite_eq_right hz,ite_eq_right early]
      change _ ≤ (↑((node 1 k+99)/100:ℕ):ℝ)/1000000
      change 100000000*_ ≤ (node 1 k:ℝ) at cq
      linarith

/-- The four allowed blocks, written from least significant to most significant bit. -/
inductive RunBlock where
  | fiveFive | sixFive | sixSix | sevenSix
  deriving DecidableEq

/-- Number of consecutive free bits in one block. -/
def RunBlock.freeWidth : RunBlock → ℕ
  | .fiveFive => 5
  | .sixFive | .sixSix => 6
  | .sevenSix => 7

/-- Number of consecutive queried bits following the free run. -/
def RunBlock.queryWidth : RunBlock → ℕ
  | .fiveFive | .sixFive => 5
  | .sixSix | .sevenSix => 6

/-- Numerator over 1000 of the certified row contraction. -/
def RunBlock.numerator : RunBlock → ℕ
  | .fiveFive => 991
  | .sixFive => 761
  | .sixSix => 866
  | .sevenSix => 662

private def stagePermitted (l j : ℕ) : Prop :=
  (l = 5 ∧ j < 10) ∨ (l = 6 ∧ j < 12) ∨ (l = 7 ∧ j < 13)

private theorem stage_checked {l j i : ℕ} (hs : stagePermitted l j) (hi : i < 512) :
    stageEntry l j i * stagePotential l j (i/2) +
    stageEntry l j (512+i)*stagePotential l j ((512+i)/2) ≤
    1000000*stagePotential l (j+1) i := by
  have test : allCells (stageCheck l j) = true := by
    rcases hs with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · simpa only [Nat.zero_add] using test_range_sound (f := fun j => allCells (stageCheck 5 j)) (start := 0) (n := 10) checked_five h
    · simpa only [Nat.zero_add] using test_range_sound (f := fun j => allCells (stageCheck 6 j)) (start := 0) (n := 12) checked_six h
    · simpa only [Nat.zero_add] using test_range_sound (f := fun j => allCells (stageCheck 7 j)) (start := 0) (n := 13) checked_seven h
  exact Nat.ble_eq.mp (cells_true test hi)

private noncomputable def inverseStep (w f : ℝ → ℝ) (x : ℝ) :=
  w (x/2)*f (x/2) + w ((1+x)/2)*f ((1+x)/2)

private noncomputable def stageTransfer (l : ℕ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0,f => f
  | j+1,f => inverseStep (runStageWeight l j) (stageTransfer l j f)

/-- Unnormalized inverse-doubling transfer for one block. -/
noncomputable def RunBlock.transfer (b : RunBlock) :=
  stageTransfer b.freeWidth (b.freeWidth+b.queryWidth)

/-- Common positive piecewise-constant potential for the four block transfers. -/
noncomputable def runPotential (x : ℝ) : ℝ := stagePotential 5 0 ⌊512*x⌋₊

private theorem stage_positive (l j : ℕ) (x : ℝ) : 0 ≤ runStageWeight l j x := by
  unfold runStageWeight
  split_ifs <;> positivity

private theorem potential_at_stage {l j : ℕ} (hlen : 5 ≤ l ∧ l ≤ 7)
    (steps : ∀ h < j, stagePermitted l h) {i : ℕ} (hi : i < 512) {x : ℝ}
    (hl : (i:ℝ) ≤ 512*x) (hu : 512*x < i+1) :
    stageTransfer l j runPotential x ≤ (stagePotential l j i:ℝ) := by
  induction j generalizing i x with
  | zero =>
    have id := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) i] : 0 ≤ 512*x)).mpr ⟨hl,hu⟩
    simp [stageTransfer,runPotential,id,stagePotential]
  | succ j ih =>
    have branch (k : ℕ) (hk : k < 1024) (y : ℝ) (ha : (k:ℝ) ≤ 1024*y) (hb : 1024*y < k+1) :
        runStageWeight l j y * stageTransfer l j runPotential y ≤
          ((stageEntry l j k:ℝ)/1000000)*stagePotential l j (k/2) := by
      have fl : ((k/2:ℕ):ℝ)*2 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 2
      have fu : (k:ℝ)+1 ≤ ((k/2:ℕ):ℝ)*2+2 := by exact_mod_cast (by omega : k+1 ≤ k/2*2+2)
      have h := ih (fun h hh => steps h (by omega)) (i := k/2) (by omega) (x := y)
        (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_left h (stage_positive ..)).trans
        (mul_le_mul_of_nonneg_right (stage_majorant hlen hk ha hb.le) (Nat.cast_nonneg _))
    have left := branch i (by omega) (x/2) (by linarith) (by linarith)
    have right := branch (512+i) (by omega) ((1+x)/2) (by push_cast; linarith) (by push_cast; linarith)
    have test : (stageEntry l j i:ℝ)*stagePotential l j (i/2) +
        (stageEntry l j (512+i):ℝ)*stagePotential l j ((512+i)/2) ≤
        1000000*(stagePotential l (j+1) i:ℝ) := by exact_mod_cast stage_checked (steps j (by omega)) hi
    dsimp only [stageTransfer,inverseStep]
    linarith only [left,right,test]

/-- The common potential contracts for each entire block, pointwise on the
unit interval. The four multipliers are 991, 761, 866 and 662 over 1000. -/
theorem runDifference_commonBlockCertificate (b : RunBlock) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    b.transfer runPotential x ≤ ((b.numerator:ℝ)/1000)*runPotential x := by
  let i := ⌊512*x⌋₊
  have hx' := Nat.floor_le (by positivity [hx.1] : 0 ≤ 512*x)
  have hu := Nat.lt_floor_add_one (512*x)
  have hi : i < 512 := (Nat.floor_lt (by positivity [hx.1])).mpr (by norm_num; linarith [hx.2])
  have h := potential_at_stage (l := b.freeWidth) (j := b.freeWidth+b.queryWidth)
    (by cases b <;> decide) (by cases b <;> simp [RunBlock.freeWidth,RunBlock.queryWidth,stagePermitted]; omega)
    hi hx' hu
  have test : allCells (finalCheck b.freeWidth b.queryWidth b.numerator) = true := by
    cases b
    · exact checked_final.1
    · exact checked_final.2.1
    · exact checked_final.2.2.1
    · exact checked_final.2.2.2
  have chk := Nat.ble_eq.mp (cells_true test hi)
  have bound : 1000*(stagePotential b.freeWidth (b.freeWidth+b.queryWidth) i:ℝ) ≤
      b.numerator * (stagePotential b.freeWidth 0 i:ℝ) := by exact_mod_cast chk
  apply h.trans
  change _ ≤ _*(stagePotential b.freeWidth 0 i:ℝ)
  linarith only [bound]

open private dirichletSum_add_int from ShorResearch.ScatteredReadout

private theorem weight_period (L : ℕ) (x : ℝ) (k : ℤ) :
    runWeight L (x+k) = runWeight L x := by simp [runWeight_eq_dirichlet_sq,dirichletSum_add_int]

private theorem stage_period (l j : ℕ) (x : ℝ) (k : ℕ) :
    runStageWeight l j (x+k) = runStageWeight l j x := by
  have h := weight_period (2^l) x (k:ℤ)
  simp only [Int.cast_natCast] at h
  simp [runStageWeight,h,mul_add,mul_comm Real.pi (k:ℝ),Real.cos_add_nat_mul_pi,abs_mul,abs_pow]

private noncomputable def forwardWord : List (ℝ → ℝ) → ℝ → ℝ
  | [],_ => 1
  | w::ws,x => w x * forwardWord ws (2*x)

private noncomputable def wordTransfer (ws : List (ℝ → ℝ)) (f : ℝ → ℝ) :=
  ws.foldl (fun g w => inverseStep w g) f

private noncomputable def letters (b : RunBlock) : List (ℝ → ℝ) :=
  (List.range (b.freeWidth+b.queryWidth)).map (runStageWeight b.freeWidth)

private theorem forward_append (a b : List (ℝ → ℝ)) (x : ℝ) :
    forwardWord (a++b) x = forwardWord a x * forwardWord b ((2:ℝ)^a.length*x) := by
  induction a generalizing x with
  | nil => simp [forwardWord]
  | cons w a ih =>
    simp only [List.cons_append,forwardWord,ih,List.length_cons,pow_succ,mul_assoc]

private theorem forward_period (ws : List (ℝ → ℝ))
    (hw : ∀ w ∈ ws, ∀ x : ℝ, ∀ k : ℕ, w (x+k) = w x) (x : ℝ) (k : ℕ) :
    forwardWord ws (x+k) = forwardWord ws x := by
  induction ws generalizing x k with
  | nil => rfl
  | cons w ws ih =>
    rw [forwardWord,forwardWord,hw w (by simp),mul_add,show 2*(k:ℝ) = ((2*k:ℕ):ℝ) by push_cast; rfl,
      ih (fun v hv => hw v (List.mem_cons_of_mem w hv))]

private theorem word_grid (ws : List (ℝ → ℝ)) (f : ℝ → ℝ)
    (hw : ∀ w ∈ ws, ∀ x : ℝ, ∀ k : ℕ, w (x+k) = w x) (x : ℝ) :
    (∑ d ∈ range (2^ws.length), forwardWord ws ((d+x)/(2:ℝ)^ws.length) * f ((d+x)/(2:ℝ)^ws.length)) =
      wordTransfer ws f x := by
  induction ws generalizing f with
  | nil => simp [forwardWord,wordTransfer]
  | cons w ws ih =>
    let K := 2^ws.length
    have kp : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
    have per := fun y k => forward_period ws (fun v hv => hw v (List.mem_cons_of_mem _ hv)) y k
    change _ = wordTransfer ws (inverseStep w f) x
    rw [← ih _ (fun v hv => hw v (List.mem_cons_of_mem _ hv))]
    simp only [List.length_cons,pow_succ (2:ℕ),mul_two,sum_range_add,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    let y := (d+x)/(K:ℝ)
    have a : (d+x)/(2:ℝ)^(ws.length+1) = y/2 := by dsimp [y,K]; push_cast; rw [pow_succ]; ring
    have b : (((2^ws.length+d:ℕ):ℝ)+x)/(2:ℝ)^(ws.length+1) = (1+y)/2 := by
      change ((↑(K+d:ℕ):ℝ)+x)/_ = _
      rw [Nat.cast_add,pow_succ, ← show (K:ℝ) = 2^ws.length by simp [K]]
      dsimp [y]
      field_simp
      ring
    simp only [a,b,forwardWord,show 2*(y/2) = y by ring, show 2*((1+y)/2) = y+(1:ℕ) by ring,
      per y 1,inverseStep]
    rw [← show y = ((d:ℝ)+x)/2^ws.length by simp [y,K]]
    ring

private theorem letters_transfer (b : RunBlock) (f : ℝ → ℝ) :
    wordTransfer (letters b) f = b.transfer f := by
  have eqn (k : ℕ) : wordTransfer ((List.range k).map (runStageWeight b.freeWidth)) f =
      stageTransfer b.freeWidth k f := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [List.range_succ,List.map_append,List.map_singleton,wordTransfer,
        List.foldl_append,List.foldl_cons,List.foldl_nil,stageTransfer] using congrArg (inverseStep (runStageWeight b.freeWidth k)) ih
  exact eqn _

private theorem transfer_mono (ws : List (ℝ → ℝ)) {f g : ℝ → ℝ} {c : ℝ}
    (hn : ∀ v ∈ ws, ∀ y, 0 ≤ v y) (h : ∀ y ∈ Set.Ico (0:ℝ) 1, f y ≤ c*g y) :
    ∀ y ∈ Set.Ico (0:ℝ) 1, wordTransfer ws f y ≤ c*wordTransfer ws g y := by
  induction ws generalizing f g with
  | nil => exact h
  | cons w ws ih =>
    apply ih (f := inverseStep w f) (g := inverseStep w g) (fun v hv => hn v (List.mem_cons_of_mem _ hv))
    intro y hy
    have ha := h (y/2) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hb := h ((1+y)/2) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    unfold inverseStep
    linarith only [mul_le_mul_of_nonneg_left ha (hn w (List.mem_cons_self ..) (y/2)),
      mul_le_mul_of_nonneg_left hb (hn w (List.mem_cons_self ..) ((1+y)/2))]

private noncomputable def wordLetters (bs : List RunBlock) := bs.flatMap letters

private noncomputable def blockRate (bs : List RunBlock) : ℝ :=
  (bs.map (fun b => (b.numerator:ℝ)/1000)).prod

private theorem common_word (bs : List RunBlock) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    wordTransfer (wordLetters bs) runPotential x ≤ blockRate bs * runPotential x := by
  induction bs with
  | nil => simp [wordLetters,wordTransfer,blockRate]
  | cons b bs ih =>
    have pos : ∀ v ∈ wordLetters bs, ∀ y, 0 ≤ v y := by
      intro v hv
      obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact fun _ => stage_positive ..
    have step := transfer_mono (wordLetters bs) pos (fun y hy => runDifference_commonBlockCertificate b hy) x hx
    change wordTransfer (letters b ++ wordLetters bs) runPotential x ≤ _
    rw [wordTransfer,List.foldl_append]
    change wordTransfer (wordLetters bs) (wordTransfer (letters b) runPotential) x ≤ _
    rw [letters_transfer]
    exact step.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by simp [blockRate,mul_assoc]))

/-- Total number of register positions occupied by a block word. -/
def runWordWidth : List RunBlock → ℕ
  | [] => 0
  | b::bs => b.freeWidth+b.queryWidth+runWordWidth bs

private def blockRuns (a : ℕ) : List RunBlock → List (ℕ × ℕ)
  | [] => []
  | b::bs => (a,b.freeWidth)::blockRuns (a+b.freeWidth+b.queryWidth) bs

private def queryRuns (a : ℕ) : List RunBlock → Finset ℕ
  | [] => ∅
  | b::bs => Ico (a+b.freeWidth) (a+b.freeWidth+b.queryWidth) ∪ queryRuns (a+b.freeWidth+b.queryWidth) bs

/-- Queried-bit mask of a complete block word starting at bit zero. -/
def runWordMask := queryRuns 0

private theorem word_parts (bs : List RunBlock) (a : ℕ) :
    runsFinset (blockRuns a bs) ∪ queryRuns a bs = Ico a (a+runWordWidth bs) ∧
      Disjoint (runsFinset (blockRuns a bs)) (queryRuns a bs) := by
  induction bs generalizing a with
  | nil => simp [blockRuns,queryRuns,runsFinset,runWordWidth]
  | cons b bs ih =>
    let c := a+b.freeWidth+b.queryWidth
    obtain ⟨cover,dis⟩ := ih c
    simp only [blockRuns,runsFinset,queryRuns,runWordWidth]
    constructor
    · ext j
      have h := Finset.ext_iff.mp cover j
      simp only [mem_union,mem_Ico] at h ⊢
      dsimp only [c] at h
      grind
    · apply disjoint_left.mpr
      intro j hj hk
      have h := Finset.ext_iff.mp cover j
      simp only [mem_union,mem_Ico] at hj hk h
      have hd := fun (h₁ : j ∈ runsFinset (blockRuns c bs)) => disjoint_left.mp dis h₁
      dsimp only [c] at hd h
      grind

private theorem word_width_letters (bs : List RunBlock) : (wordLetters bs).length = runWordWidth bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [wordLetters,List.flatMap_cons,List.length_append,letters,List.length_map,List.length_range,
      runWordWidth] at ih ⊢
    rw [ih]

private noncomputable def runRoots (R : List (ℕ × ℕ)) (x : ℝ) :=
  (R.map (fun (a,w) => Real.sqrt (runWeight (2^w) ((2:ℝ)^a*x)))).prod

private noncomputable def bitCosine (j : ℕ) (x : ℝ) := |Real.cos (Real.pi*((2:ℝ)^j*x))|

private theorem forward_block (b : RunBlock) (a : ℕ) (x : ℝ) :
    forwardWord (letters b) ((2:ℝ)^a*x) = Real.sqrt (runWeight (2^b.freeWidth) ((2:ℝ)^a*x)) *
      ∏ j ∈ Ico (a+b.freeWidth) (a+b.freeWidth+b.queryWidth), bitCosine j x := by
  let l := b.freeWidth
  let w := b.freeWidth+b.queryWidth
  have eval (k : ℕ) : forwardWord ((List.range k).map (runStageWeight l)) ((2:ℝ)^a*x) =
      ∏ j ∈ range k, runStageWeight l j ((2:ℝ)^(a+j)*x) := by
    induction k with
    | zero => simp [forwardWord]
    | succ k ih =>
      simp only [List.range_succ,List.map_append,List.map_singleton,forward_append,List.length_map,
        List.length_range,forwardWord,mul_one,ih,prod_range_succ,pow_add]
      congr 2
      ring
  change forwardWord ((List.range w).map _) _ = _
  rw [eval, ← prod_range_mul_prod_Ico _ (show l ≤ w by dsimp [w,l]; omega)]
  have lp : 0 < l := by cases b <;> decide
  rw [prod_range_eq_mul_Ico _ lp]
  simp only [runStageWeight,Nat.add_zero,ite_true]
  have ones : ∏ j ∈ Ico 1 l, (if j=0 then Real.sqrt (runWeight (2^l) ((2:ℝ)^(a+j)*x))
      else if j<l then 1 else |Real.cos (Real.pi*((2:ℝ)^(a+j)*x))|) = 1 := by
    apply prod_eq_one
    intro j hj
    simp [(mem_Ico.mp hj).2,show j ≠ 0 by have := (mem_Ico.mp hj).1; omega]
  rw [ones,mul_one]
  congr 1
  rw [show a+b.freeWidth+b.queryWidth = (b.freeWidth+b.queryWidth)+a by omega,
    add_comm a b.freeWidth,← prod_Ico_add (fun j => bitCosine j x) l w a]
  apply prod_congr rfl
  intro j hj
  obtain ⟨ha,_⟩ := mem_Ico.mp hj
  simp [bitCosine,show j ≠ 0 by omega,show ¬ j<l by omega]

private theorem word_factor (bs : List RunBlock) (a : ℕ) (x : ℝ) :
    forwardWord (wordLetters bs) ((2:ℝ)^a*x) =
      runRoots (blockRuns a bs) x * ∏ j ∈ queryRuns a bs, bitCosine j x := by
  induction bs generalizing a with
  | nil => simp [wordLetters,forwardWord,runRoots,blockRuns,queryRuns]
  | cons b bs ih =>
    let c := a+b.freeWidth+b.queryWidth
    have hd : Disjoint (Ico (a+b.freeWidth) c) (queryRuns c bs) := by
      apply disjoint_left.mpr
      intro j hj hk
      have hh : j ∈ Ico c (c+runWordWidth bs) := (word_parts bs c).1 ▸ mem_union_right _ hk
      exact (mem_Ico.mp hj).2.not_ge (mem_Ico.mp hh).1
    change forwardWord (letters b ++ wordLetters bs) _ = _
    rw [forward_append,forward_block,show (2:ℝ)^(letters b).length*(2^a*x) = 2^c*x by
      simp only [letters,List.length_map,List.length_range,c,pow_add]; ring,ih,queryRuns,prod_union hd]
    change (_*_)*(_*_) = (_*runRoots (blockRuns c bs) x)*(_*_)
    ring

private def selectedRuns (lo w : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (b,t)::R => if lo ≤ b ∧ b+t ≤ lo+w then (b-lo,t)::selectedRuns lo w R else selectedRuns lo w R

private theorem sep_weaken {a b m : ℕ} {R : List (ℕ × ℕ)} (h : a ≤ b)
    (hr : separated b m R) : separated a m R := by
  cases R with
  | nil => trivial
  | cons p R => exact ⟨h.trans hr.1,hr.2⟩

private theorem selected_sep {a m : ℕ} {R : List (ℕ × ℕ)} (hr : separated a m R) (lo w : ℕ) :
    separated (a-lo) w (selectedRuns lo w R) := by
  induction R generalizing a with
  | nil => trivial
  | cons p R ih =>
    obtain ⟨b,t⟩ := p
    obtain ⟨ha,_,ht⟩ := hr
    rw [selectedRuns]
    split_ifs with h
    · refine ⟨by omega,by omega,?_⟩
      rw [show b-lo+t+1 = b+t+1-lo by omega]
      exact ih ht
    · exact sep_weaken (by omega : a-lo ≤ b+t+1-lo) (ih ht)

private theorem selected_mem {lo w j : ℕ} (R : List (ℕ × ℕ))
    (h : j ∈ runsFinset (selectedRuns lo w R)) : lo+j ∈ runsFinset R := by
  induction R with
  | nil => simp [selectedRuns,runsFinset] at h
  | cons p R ih =>
    obtain ⟨b,t⟩ := p
    rw [selectedRuns] at h
    rw [runsFinset,mem_union]
    split_ifs at h with hit
    · rcases mem_union.mp h with hj | hj
      · exact Or.inl (mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hj; omega))
      · exact Or.inr (ih hj)
    · exact Or.inr (ih h)

open private validRunsFrom_mono from ShorResearch.ScatteredReadout

private theorem sep_valid {a n : ℕ} {R : List (ℕ × ℕ)} (hr : separated a n R) :
    ValidRunsFrom (min a n) n R := by
  induction R generalizing a with
  | nil => exact min_le_right ..
  | cons p R ih =>
    obtain ⟨b,t⟩ := p
    obtain ⟨h1,h2,h3⟩ := hr
    exact ⟨(min_le_left ..).trans h1,h2,validRunsFrom_mono (by omega : b+t ≤ min (b+t+1) n) (ih h3)⟩

private theorem block_separated {a bs n : ℕ} (B : List RunBlock) (ha : a ≤ bs)
    (hw : bs+runWordWidth B ≤ n) : separated a n (blockRuns bs B) := by
  induction B generalizing a bs with
  | nil => trivial
  | cons b B ih =>
    change bs+(b.freeWidth+b.queryWidth+runWordWidth B) ≤ n at hw
    have hq : 1 ≤ b.queryWidth := by cases b <;> decide
    exact ⟨ha,by omega,ih (by omega) (by omega)⟩

private theorem roots_nn (R : List (ℕ × ℕ)) (x : ℝ) : 0 ≤ runRoots R x := by
  apply List.prod_nonneg
  intro v hv
  obtain ⟨⟨b,t⟩,_,rfl⟩ := List.mem_map.mp hv
  exact Real.sqrt_nonneg _

private theorem part_bound {n Q a : ℕ} [NeZero Q] {R : List (ℕ × ℕ)}
    (hR : separated a n R) (wide : 2^(n+1) ∣ Q) (E : Finset ℕ)
    (inc : runsFinset R ⊆ range n \ E) (z : ZMod Q) :
    Real.sqrt (freeRunWeight n E (z.val/(Q:ℝ))) ≤ runRoots R (z.val/(Q:ℝ)) := by
  have factor (x : ZMod Q) : ‖digitSymbol (range n \ E) x‖^2 ≤ runProduct R x := by
    rw [digit_symbol_sq,product_bits (sep_valid hR)]
    apply prod_le_prod_of_subset_of_le_one₀ inc (fun _ _ => sq_nonneg _)
    intro j _ _
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have h := sum_le_sum (s := (univ : Finset (ZMod Q))) (fun x _ =>
    mul_le_mul (factor x) (factor (x-z)) (sq_nonneg _) ((sq_nonneg _).trans (factor x)))
  simp only [← mul_pow,← norm_mul,mask_average wide] at h
  rw [product_average hR wide] at h
  have val := le_of_mul_le_mul_right h (Nat.cast_pos.mpr (NeZero.pos Q))
  apply (Real.sqrt_le_left (roots_nn ..)).mpr
  apply val.trans_eq
  have eqn (P : List (ℕ × ℕ)) :
      (P.map (fun (b,t) => runWeight (2^t) ((2:ℝ)^b*z.val/Q))).prod = runRoots P (z.val/(Q:ℝ))^2 := by
    induction P with
    | nil => simp [runRoots]
    | cons p P ih =>
      obtain ⟨b,t⟩ := p
      simp only [List.map_cons,List.prod_cons,ih]
      change _ = (Real.sqrt _ * runRoots P _)^2
      rw [mul_pow,Real.sq_sqrt (runWeight_nonneg ..),mul_div_assoc]
  exact eqn R

private theorem weight_scale {Q : ℕ} [NeZero Q] (z : ZMod Q) (M j L : ℕ) :
    runWeight L ((2:ℝ)^j*((z*(M:ZMod Q)).val/(Q:ℝ))) =
      runWeight L ((2:ℝ)^j*(M*(z.val/(Q:ℝ)))) := by
  let t := z.val*M
  let k := t/Q
  have val : (z*(M:ZMod Q)).val = t%Q := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z,← Nat.cast_mul,ZMod.val_natCast]
  have div := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div t Q)
  push_cast at div
  have h : (2:ℝ)^j*(M*(z.val/(Q:ℝ))) = (2:ℝ)^j*((z*(M:ZMod Q)).val/(Q:ℝ)) +
      ((2^j*k:ℕ):ℤ) := by
    rw [val]
    push_cast
    have he : ((t%Q:ℕ):ℝ)+(Q:ℝ)*k = (z.val:ℝ)*M := by simpa only [t,Nat.cast_mul,k] using div
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne Q)]
    linear_combination -he
  rw [h,weight_period]

private theorem roots_lower (t : ℕ) (ht : 1 ≤ t ∧ t ≤ 7) (x : ℝ) :
    1 ≤ 16384 * Real.sqrt (runWeight (2^t) x) := by
  let L := 2^t
  have hl : 1 < L := Nat.one_lt_two_pow (by omega)
  have bound : L ≤ 128 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ht.2
  have one : ‖dirichletSum 1 x‖^2 = 1 := by simp [dirichletSum]
  have sm : 1 ≤ ∑ j ∈ range L, ‖dirichletSum j x‖^2 := one ▸
    single_le_sum (fun j _ => sq_nonneg ‖dirichletSum j x‖) (mem_range.mpr hl)
  have hh : (1/16384:ℝ)^2 ≤ runWeight L x := by
    rw [runWeight_eq_dirichlet_sq,le_div_iff₀ (by positivity : (0:ℝ) < (L:ℝ)^4)]
    have hb := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L) (by exact_mod_cast bound : (L:ℝ) ≤ 128) 4
    nlinarith only [hb,sm,sq_nonneg ‖dirichletSum L x‖]
  have h := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1/16384) (runWeight_nonneg L x)).mpr hh
  linarith

private theorem split_roots {Q n : ℕ} [NeZero Q] (B : List RunBlock) (a : ℕ)
    (hw : a+runWordWidth B ≤ 2*n) (z : ZMod Q) :
    let R := blockRuns a B
    let x := z.val/(Q:ℝ)
    let y := (z*(2^n:ℕ)).val/(Q:ℝ)
    runRoots (selectedRuns 0 n R) x * runRoots (selectedRuns n n R) y ≤
      (if a < n then 16384 else 1)*runRoots R x := by
  dsimp only
  let x := z.val/(Q:ℝ)
  let y := (z*(2^n:ℕ)).val/(Q:ℝ)
  induction B generalizing a with
  | nil => simp [blockRuns,selectedRuns,runRoots]; split <;> norm_num
  | cons b B ih =>
    let l := b.freeWidth
    let c := a+l+b.queryWidth
    let R := blockRuns c B
    let w := Real.sqrt (runWeight (2^l) ((2:ℝ)^a*x))
    let A := runRoots (selectedRuns 0 n R) x
    let U := runRoots (selectedRuns n n R) y
    let W := runRoots R x
    have ht : c+runWordWidth B ≤ 2*n := by dsimp [c,l]; change a+(_+_+_) ≤ _ at hw; omega
    have tail : A*U ≤ (if c < n then 16384 else 1)*W := ih c ht
    have widths : 1 ≤ l ∧ l ≤ 7 := by cases b <;> decide
    have wp : 0 ≤ w := Real.sqrt_nonneg _
    have Wp : 0 ≤ W := roots_nn ..
    have right : a+l ≤ n+n := by dsimp only [c] at ht; omega
    change runRoots (selectedRuns 0 n ((a,l)::R)) x * runRoots (selectedRuns n n ((a,l)::R)) y ≤
      (if a<n then 16384 else 1)*(w*W)
    simp only [selectedRuns,Nat.zero_le,true_and,zero_add,Nat.sub_zero,right,and_true]
    by_cases low : a+l ≤ n
    · have ha : a < n := by omega
      simp only [low,ite_true,ite_eq_right (show ¬ n ≤ a by omega),ha]
      change (w*A)*U ≤ 16384*(w*W)
      have price : A*U ≤ 16384*W := by split_ifs at tail <;> linarith only [tail,Wp]
      linarith only [mul_le_mul_of_nonneg_left price wp]
    · by_cases high : n ≤ a
      · simp only [ite_eq_right low,high,ite_true,ite_eq_right (not_lt.mpr high)]
        have eqn : Real.sqrt (runWeight (2^l) ((2:ℝ)^(a-n)*y)) = w := by
          dsimp [w,y,x]
          rw [weight_scale,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← pow_add,Nat.sub_add_cancel high]
        change A*(Real.sqrt (runWeight (2^l) ((2:ℝ)^(a-n)*y))*U) ≤ 1*(w*W)
        rw [eqn,one_mul]
        rw [ite_eq_right (by dsimp [c]; omega : ¬ c<n),one_mul] at tail
        linarith only [mul_le_mul_of_nonneg_left tail wp]
      · simp only [ite_eq_right low,ite_eq_right high,ite_eq_left (by omega : a<n)]
        change A*U ≤ 16384*(w*W)
        rw [ite_eq_right (by dsimp [c]; omega : ¬ c<n),one_mul] at tail
        have factor : 1 ≤ 16384*w := roots_lower l widths _
        linarith only [tail,mul_le_mul_of_nonneg_right factor Wp]

private theorem digit_cosines {Q : ℕ} [NeZero Q] (F : Finset ℕ) (z : ZMod Q) :
    ‖digitSymbol F z‖ = ∏ j ∈ F, bitCosine j (z.val/(Q:ℝ)) := by
  apply le_antisymm <;> apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
  · exact prod_nonneg (fun j _ => abs_nonneg _)
  · rw [digit_symbol_sq,← prod_pow]
    exact le_of_eq (prod_congr rfl fun j _ => by simp [bitCosine,mul_div_assoc,mul_assoc])
  · exact norm_nonneg _
  · rw [digit_symbol_sq,← prod_pow]
    exact le_of_eq (prod_congr rfl fun j _ => by simp [bitCosine,mul_div_assoc,mul_assoc])

private theorem runs_bounded {a n j : ℕ} {R : List (ℕ × ℕ)} (hr : separated a n R)
    (hj : j ∈ runsFinset R) : j < n := by
  induction R generalizing a with
  | nil => simp [runsFinset] at hj
  | cons p R ih =>
    obtain ⟨b,t⟩ := p
    rcases mem_union.mp hj with h | h
    · exact (mem_Ico.mp h).2.trans_le hr.2.1
    · exact ih hr.2.2 h

private theorem physical_word_factor {n : ℕ} (hn : 2 ≤ n) (bs : List RunBlock) (hw : runWordWidth bs = 2*n)
    (z : ZMod (2^(2*n))) :
    let F := runWordMask bs
    runDifferenceFactor n F z * runDifferenceFactor n (upperMask n F) (z*2^n) ≤
      16384*forwardWord (wordLetters bs) (z.val/(2:ℝ)^(2*n)) := by
  intro F
  let Q := 2^(2*n)
  let R := blockRuns 0 bs
  let U := upperMask n F
  have parts := word_parts bs 0
  have cov : runsFinset R ∪ F = range (2*n) := by
    change runsFinset (blockRuns 0 bs) ∪ queryRuns 0 bs = _
    simpa only [hw,zero_add,Nat.Ico_zero_eq_range] using parts.1
  have dis : Disjoint (runsFinset R) F := parts.2
  have sub : F ⊆ range (2*n) := cov ▸ subset_union_right
  have sep : separated 0 (2*n) R := block_separated bs le_rfl (by omega)
  have inc (lo : ℕ) {j : ℕ} (h : j ∈ runsFinset (selectedRuns lo n R)) :
      j < n ∧ lo+j ∉ F := by
    exact ⟨runs_bounded (selected_sep sep lo n) h,disjoint_left.mp dis (selected_mem R h)⟩
  have wide : 2^(n+1) ∣ Q := pow_dvd_pow 2 (by omega : n+1 ≤ 2*n)
  have low := part_bound (selected_sep sep 0 n) wide F (fun j h =>
    mem_sdiff.mpr ⟨mem_range.mpr (inc 0 h).1,by simpa using (inc 0 h).2⟩) z
  have high := part_bound (selected_sep sep n n) wide U (fun j h =>
    mem_sdiff.mpr ⟨mem_range.mpr (inc n h).1,fun hh => (inc n h).2 (mem_filter.mp hh).2⟩) (z*2^n)
  have both := (mul_le_mul low high (Real.sqrt_nonneg _) (roots_nn ..)).trans
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat,ite_eq_left (by omega : 0 < n),R,Q] using
      split_roots (Q := Q) bs 0 (n := n) (by omega) z)
  have hsym := congrArg norm (symbol_split sub z)
  rw [norm_mul] at hsym
  have hq : U ∩ range n = U := inter_eq_left.mpr (filter_subset ..)
  change runDifferenceFactor n F z * runDifferenceFactor n U (z*2^n) ≤ _
  simp only [runDifferenceFactor,hq]
  rw [← show (2:ℝ)^0*(z.val/(2:ℝ)^(2*n)) = z.val/(2:ℝ)^(2*n) by simp,word_factor]
  have qty := mul_le_mul_of_nonneg_left both (norm_nonneg (digitSymbol F z))
  conv_rhs at qty => rw [digit_cosines]
  conv_lhs at qty => rw [hsym]
  simp only [Q,Nat.cast_pow,Nat.cast_ofNat] at qty
  change _ ≤ 16384*(runRoots R _*∏ j ∈ F, _)
  simpa only [R,U,Q,Nat.cast_pow,Nat.cast_ofNat,mul_comm,mul_left_comm,mul_assoc] using qty

private theorem forward_nn (ws : List (ℝ → ℝ)) (hw : ∀ v ∈ ws, ∀ y, 0 ≤ v y) (x : ℝ) :
    0 ≤ forwardWord ws x := by
  induction ws generalizing x with
  | nil => exact zero_le_one
  | cons w ws ih => exact mul_nonneg (hw w (by simp) x) (ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)) _)

private theorem word_mass (bs : List RunBlock) :
    let m := runWordWidth bs
    ∑ i ∈ range (2^m), forwardWord (wordLetters bs) (i/(2:ℝ)^m) ≤ 4*blockRate bs := by
  intro m
  let ws := wordLetters bs
  have hw : ws.length = m := word_width_letters bs
  have pos : ∀ w ∈ ws, ∀ y, 0 ≤ w y := by
    intro w h
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact stage_positive _ _
  have period : ∀ w ∈ ws, ∀ x : ℝ, ∀ k : ℕ, w (x+k) = w x := by
    intro w h
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact stage_period _ _
  have pot {x : ℝ} (hx : x ∈ Set.Ico 0 1) : 250000 ≤ runPotential x ∧ runPotential x ≤ 1000000 := by
    have hi : ⌊512*x⌋₊ < 512 := (Nat.floor_lt (by positivity [hx.1])).mpr (by norm_num; linarith [hx.2])
    have hp := cells_true checked_potential hi
    rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at hp
    unfold runPotential
    exact ⟨by exact_mod_cast hp.1,by exact_mod_cast hp.2⟩
  have scaled (i : ℕ) (hi : i ∈ range (2^m)) :=
    mul_le_mul_of_nonneg_left (pot (x := i/(2:ℝ)^m) ⟨by positivity,
      (div_lt_one (by positivity)).mpr (by exact_mod_cast mem_range.mp hi)⟩).1 (forward_nn ws pos (i/(2:ℝ)^m))
  have total := sum_le_sum scaled
  rw [← sum_mul] at total
  have eqn := word_grid ws runPotential period 0
  simp only [hw,add_zero] at eqn
  rw [eqn] at total
  have fac : 0 ≤ blockRate bs := by
    apply List.prod_nonneg
    intro v hv
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    positivity
  have h := total.trans ((common_word bs (x := 0) ⟨le_rfl,zero_lt_one⟩).trans
    (mul_le_mul_of_nonneg_left (pot (x := 0) ⟨le_rfl,zero_lt_one⟩).2 fac))
  change (∑ i ∈ range (2^m), forwardWord ws (i/(2:ℝ)^m)) ≤ _
  linarith only [h]

private theorem fourblock_mean {n : ℕ} (hn : 2 ≤ n) (bs : List RunBlock) (hw : runWordWidth bs = 2*n) :
    let F := runWordMask bs
    (1/((oddOrders n).card:ℝ)) * ∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
      640*(maxDivisorCount (2*2^(2*n)):ℝ) *
        ((2:ℝ)^F.card/(2:ℝ)^n + 65536*blockRate bs) := by
  intro F
  have cover := (word_parts bs 0).1
  rw [hw,zero_add,Nat.Ico_zero_eq_range] at cover
  have hF : F ⊆ range (2*n) := cover ▸ subset_union_right
  apply (oddWindow_chiSq_le_runDifference hn F hF).trans
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  let Q := 2^(2*n)
  let W (i : ℕ) := forwardWord (wordLetters bs) (i/(2:ℝ)^(2*n))
  have row (i : ℕ) := physical_word_factor hn bs hw (i:ZMod Q)
  have weight (i : ℕ) (hi : i ∈ Ico 1 Q) :
      runDifferenceFactor (Q := Q) n F i * runDifferenceFactor (Q := Q) n (upperMask n F) (i*2^n) ≤
      16384*W i := by
    simpa only [W,ZMod.val_natCast_of_lt (mem_Ico.mp hi).2] using row i
  have sum := sum_le_sum weight
  rw [← mul_sum] at sum
  have all := word_mass bs
  change (∑ i ∈ range (2^runWordWidth bs), forwardWord (wordLetters bs) _) ≤ _ at all
  rw [hw] at all
  have h₀ : 0 ≤ W 0 := by
    apply forward_nn
    intro w h
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact stage_positive _ _
  change (∑ i ∈ range Q, W i) ≤ _ at all
  rw [sum_range_eq_add_Ico _ (Nat.two_pow_pos (2*n))] at all
  linarith only [sum,all,h₀]

private theorem rate_per_bit (b : RunBlock) :
    (b.numerator:ℝ)/1000 ≤ (2:ℝ)^(-((b.freeWidth+b.queryWidth:ℕ):ℝ)/1000) := by
  let q (t : RunBlock) := match t with
    | .fiveFive => (100:ℕ)
    | _ => 50
  have qp : 0 < q b := by cases b <;> decide
  have check : b.numerator^(q b) * 2 ≤ 1000^(q b) := by cases b <;> decide +kernel
  calc
    _ ≤ (2:ℝ)^(-(1:ℝ)/(q b:ℝ)) := by
      apply le_of_pow_le_pow_left₀ (n := q b) qp.ne' (by positivity)
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        div_mul_cancel₀ _ (by exact_mod_cast qp.ne'),Real.rpow_neg (by norm_num),Real.rpow_one,
        div_pow,← one_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
      exact_mod_cast check
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      cases b <;> norm_num [q,RunBlock.freeWidth,RunBlock.queryWidth]

private theorem word_rate (bs : List RunBlock) :
    blockRate bs ≤ (2:ℝ)^(-(runWordWidth bs:ℝ)/1000) := by
  induction bs with
  | nil => simp [blockRate,runWordWidth]
  | cons b bs ih =>
    have h := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (b.numerator:ℝ)/1000)
    change (b.numerator:ℝ)/1000 * blockRate bs ≤ _
    apply h.trans
    apply (mul_le_mul_of_nonneg_right (rate_per_bit b) (by positivity)).trans_eq
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    simp only [runWordWidth,Nat.cast_add]
    ring

/-- Every complete concatenation obeys the sum of the diagonal density term
and an exponentially decreasing off-diagonal term. The diagonal term decays
exponentially at every fixed queried density strictly below one half. -/
theorem runDifference_fourBlock_mean_chiSq {n : ℕ} (hn : 2 ≤ n) (bs : List RunBlock)
    (hw : runWordWidth bs = 2*n) :
    let F := runWordMask bs
    (1/((oddOrders n).card:ℝ)) * ∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
      640*(maxDivisorCount (2*2^(2*n)):ℝ) *
        ((2:ℝ)^F.card/(2:ℝ)^n + 65536*(2:ℝ)^(-((2*n:ℕ):ℝ)/1000)) := by
  intro F
  apply (fourblock_mean hn bs hw).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (hw ▸ word_rate bs) (by norm_num)

/-- Repetition of the 25-bit word with six and seven free bits alternating,
each followed by six queried bits. -/
def periodicWord : ℕ → List RunBlock
  | 0 => []
  | k+1 => .sixSix :: .sevenSix :: periodicWord k

private theorem periodic_data (k : ℕ) (a : ℕ) :
    runWordWidth (periodicWord k) = 25*k ∧ (queryRuns a (periodicWord k)).card = 12*k ∧
      blockRate (periodicWord k) = ((866/1000:ℝ)*(662/1000))^k := by
  have card (B : List RunBlock) (p : RunBlock) (t : ℕ) :
      (queryRuns t (p::B)).card = p.queryWidth+(queryRuns (t+p.freeWidth+p.queryWidth) B).card := by
    let c := t+p.freeWidth+p.queryWidth
    have hd : Disjoint (Ico (t+p.freeWidth) c) (queryRuns c B) := by
      apply disjoint_left.mpr
      intro j hj hk
      have hh : j ∈ Ico c (c+runWordWidth B) := (word_parts B c).1 ▸ mem_union_right _ hk
      exact (mem_Ico.mp hj).2.not_ge (mem_Ico.mp hh).1
    rw [queryRuns,card_union_of_disjoint hd,Nat.card_Ico,Nat.add_sub_cancel_left]
  induction k generalizing a with
  | zero => simp [periodicWord,runWordWidth,queryRuns,blockRate]
  | succ k ih =>
    simp only [periodicWord,runWordWidth,card,RunBlock.freeWidth,RunBlock.queryWidth,blockRate,
      List.map_cons,List.prod_cons,RunBlock.numerator,Nat.cast_ofNat]
    have data := ih (a+6+6+7+6)
    change _ ∧ _ ∧ 866/1000*(662/1000*blockRate (periodicWord k)) = _
    rw [data.1,data.2.1,data.2.2,pow_succ]
    exact ⟨by omega,by omega,by ring⟩

/-- At half-register width `25*k`, the periodic mask queries exactly `24*k`
of the `50*k` bits. Its undithered odd-window mean chi-square decays at rate
`2^(-m/50)`, with an explicit absolute constant and divisor factor. -/
theorem runDifference_fourBlock_breaks_young_ceiling_048 {k : ℕ} (hk : 0 < k) :
    let n := 25*k
    let F := runWordMask (periodicWord (2*k))
    F.card = 24*k ∧
      (1/((oddOrders n).card:ℝ)) * ∑ r ∈ oddOrders n, marginalChiSq (2*n) (shorOrderLaw (2*n) r) F ≤
        41943680*(maxDivisorCount (2*2^(2*n)):ℝ)*(2:ℝ)^(-((2*n:ℕ):ℝ)/50) := by
  intro n F
  obtain ⟨hw,hc,hr⟩ := periodic_data (2*k) 0
  have card : F.card = 24*k := hc.trans (by ring)
  refine ⟨card,?_⟩
  have h := fourblock_mean (n := n) (by dsimp [n]; omega) (periodicWord (2*k))
    (hw.trans (by dsimp [n]; ring))
  apply h.trans
  change 640*_ * ((2:ℝ)^F.card/2^n+65536*blockRate _) ≤ _
  rw [card,hr,pow_mul ((866/1000:ℝ)*(662/1000))]
  have off := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ ((866/1000:ℝ)*(662/1000))^2)
    (by norm_num : ((866/1000:ℝ)*(662/1000))^2 ≤ 1/2) k
  have scale : (2:ℝ)^(-((2*n:ℕ):ℝ)/50) = (1/2:ℝ)^k := by
    rw [show -((2*n:ℕ):ℝ)/50 = -(k:ℝ) by dsimp [n]; push_cast; ring,Real.rpow_neg (by norm_num),
      Real.rpow_natCast,one_div,inv_pow]
  have diag : (2:ℝ)^(24*k)/2^n = (1/2:ℝ)^k := by
    rw [one_div,inv_pow]
    dsimp [n]
    rw [show 25*k = 24*k+k by omega,pow_add]
    field_simp
  rw [scale,diag]
  have D := Nat.cast_nonneg (α := ℝ) (maxDivisorCount (2*2^(2*n)))
  nlinarith only [mul_le_mul_of_nonneg_left off D]

#print axioms runDifference_fourBlock_mean_chiSq
#print axioms runDifference_fourBlock_breaks_young_ceiling_048
#print axioms runDifference_commonBlockCertificate
#print axioms oddWindow_chiSq_le_runDifference
#print axioms antiperiod_floor_opposite_bits
#print axioms fixedDifference_halfSampling
#print axioms fewRun_goodOrders_simultaneous_tv
#print axioms shell_dirichlet_diagonalization
#print axioms oddShell_conductor_split_half
#print axioms shellEnergy_periodic_le
#print axioms balancedFive_mean_chiSq_lower
#print axioms freeRun_shifted_autocorrelation
#print axioms runWeight_fourier
#print axioms fewRunExcision_card_le
#print axioms excisedFrequencies_card_le
#print axioms goodOrder_band_expectation
#print axioms runWeight_eq_dirichlet_sq
#print axioms runWeight_nonneg
#print axioms oddWindow_shortRelation_card_le
#print axioms antiperiod_floor_blocks_complement

end ShorResearch.RunAutocorrelationAndDirichletShell
