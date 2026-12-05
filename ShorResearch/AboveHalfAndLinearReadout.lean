import ShorResearch.SimultaneousAndSharpCeiling

/-!
# Finite-register factorization, parity readouts and peak concentration

All spatial frequencies use counting measure. The Walsh words are indexed by their
supports, as in `walshBias`.
-/

namespace ShorResearch.AboveHalfAndLinearReadout

open Finset SingleWalshReadout ReadoutPhaseTransition ScatteredReadout
open private phase phase_nat phase_neg_nat coeff inversion char_eq char_sum grid_sum sum_blocks
  kernel kernel_scale transform period_reduce law_nonneg law_mass law_collision generator
  from ShorResearch.SingleWalshReadout

private theorem lift_coeff {e l r s : ℕ} (u : ℕ) (hu : u < 2^l)
    (hd : ∀ a, r ∣ 2^e*a ↔ s ∣ a) :
    shorFourierCoeff (e+l) r (2^e*u : ℕ) = shorFourierCoeff l s u := by
  have h : 2^e*u < 2^(e+l) := by rw [pow_add]; gcongr
  unfold shorFourierCoeff
  rw [ZMod.val_natCast_of_lt h, ZMod.val_natCast_of_lt hu]
  simp only [pow_add, ← Nat.mul_sub, hd, Nat.cast_mul]
  split_ifs <;> push_cast <;> field_simp

/-- Both triangular lifts vanish off the multiples of the dyadic factor.
On those multiples the folded coefficient is exactly the reduced coefficient. -/
theorem shorFourierCoeff_scale_twoPow (e l s : ℕ) (d : ZMod (2^(e+l))) :
    shorFourierCoeff (e+l) (2^e*s) d =
      if 2^e ∣ d.val then shorFourierCoeff l s (d.val / 2^e : ℕ) else 0 := by
  have ht : 0 < 2^e := by positivity
  have hl := lt_of_lt_of_eq d.val_lt (pow_add 2 e l)
  split_ifs with hd
  · obtain ⟨u,hu⟩ := hd
    have h := lift_coeff (e := e) (l := l) u
      (by rw [hu] at hl; exact Nat.lt_of_mul_lt_mul_left hl)
      (fun a => Nat.mul_dvd_mul_iff_left ht : ∀ a, 2^e*s ∣ 2^e*a ↔ s ∣ a)
    rw [← hu, ZMod.natCast_zmod_val] at h
    simpa only [hu, Nat.mul_div_cancel_left _ ht] using h
  · have h₁ : ¬ 2^e*s ∣ d.val := fun h => hd (dvd_trans (dvd_mul_right ..) h)
    have h₂ : ¬ 2^e*s ∣ 2^(e+l)-d.val := by
      intro h
      have a : 2^e ∣ 2^(e+l) := by rw [pow_add]; exact dvd_mul_right ..
      exact hd ((Nat.dvd_sub_iff_right d.val_lt.le a).mp (dvd_trans (dvd_mul_right ..) h))
    simp [shorFourierCoeff,h₁,h₂]

private theorem law_kernel (m r d : ℕ) (hd : d < 2^m) :
    (∑ y ∈ range (2^m), (shorOrderLaw m r y : ℂ)*kernel (2^m) d y) =
      (shorFourierCoeff m r d : ℂ) := by
  have h := congrArg (starRingEnd ℂ) (char_eq m r (d : ZMod (2^m))).symm
  simp only [shorCharFunc, ZMod.val_natCast_of_lt hd, map_sum, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_div₀, map_natCast, map_ofNat, Complex.conj_I] at h
  rw [← h]
  refine sum_congr rfl fun y _ => congrArg _ ?_
  rw [kernel, phase_neg_nat]
  congr 1
  ring

private theorem kernel_ext {m : ℕ} (p q : ℕ → ℂ)
    (h : ∀ d < 2^m, (∑ y ∈ range (2^m), p y * kernel (2^m) d y) =
      ∑ y ∈ range (2^m), q y * kernel (2^m) d y) {x : ℕ} (hx : x < 2^m) : p x = q x := by
  have key (g : ℕ → ℂ) (d : ZMod (2^m)) :
      coeff (fun y : ZMod (2^m) => g y.val) d = transform (2^m) g d.val := by
    rw [coeff, transform, grid_sum]
    congr 1
    exact sum_congr rfl fun y hy => by simp [kernel, ZMod.val_natCast_of_lt (mem_range.mp hy)]
  have a := inversion (fun y : ZMod (2^m) => p y.val) (x : ZMod (2^m))
  have b := inversion (fun y : ZMod (2^m) => q y.val) (x : ZMod (2^m))
  simp only [ZMod.val_natCast_of_lt hx, key, transform, h _ (ZMod.val_lt _)] at a b
  exact a.symm.trans b

/-- The high bits of an order with a dyadic factor are independent fair coins. -/
theorem shorOrderLaw_top_uniform (e l s z h : ℕ) (hz : z < 2^l) (hh : h < 2^e) :
    shorOrderLaw (e+l) (2^e*s) (z+h*2^l) = ((2:ℝ)^e)⁻¹ * shorOrderLaw l s z := by
  let P (y : ℕ) : ℂ := shorOrderLaw l s (y % 2^l)
  have hQ : 2^e*2^l = 2^(e+l) := (pow_add ..).symm
  have small (d : ℕ) (hd : d < 2^l) : transform (2^l) P d =
      (shorFourierCoeff l s d : ℂ)/(2:ℂ)^l := by
    unfold transform
    rw [← law_kernel l s d hd]
    push_cast
    congr 1
    exact sum_congr rfl fun y hy => by simp [P, Nat.mod_eq_of_lt (mem_range.mp hy)]
  have he := kernel_ext (m := e+l) (fun y => (shorOrderLaw (e+l) (2^e*s) y : ℂ))
    (fun y => ((2:ℂ)^e)⁻¹ * P y) (x := z+h*2^l) ?_ ?_
  · apply Complex.ofReal_injective
    simpa [P, Nat.mod_eq_of_lt hz] using he
  · intro d hd
    rw [law_kernel _ _ _ hd, shorFourierCoeff_scale_twoPow, ZMod.val_natCast_of_lt hd]
    simp_rw [mul_assoc, ← mul_sum]
    have red := period_reduce hQ P (fun a _ j _ => by simp [P]) d
    unfold transform at red
    replace red := (div_eq_iff (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide : 2 ≠ 0)))).mp red
    split_ifs at red ⊢ with ha
    · have hu : d / 2^e < 2^l := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        (by simpa [pow_add, Nat.mul_comm] using hd)
      have sm := small (d/2^e) hu
      unfold transform at sm
      rw [sm] at red
      rw [red]
      push_cast
      rw [pow_add]
      field_simp
    · simp [red]
  · rw [← hQ]
    calc
      _ < 2^l + h*2^l := by omega
      _ = (h+1)*2^l := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hh

private theorem cancel_gcd (r t : ℕ) (ht : 0 < t) (a : ℕ) :
    r ∣ t*a ↔ r / r.gcd t ∣ a := by
  let g := r.gcd t
  have hg : 0 < g := Nat.gcd_pos_of_pos_right r ht
  have hr : g * (r/g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hs : g * (t/g) = t := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  change _ ↔ r/g ∣ a
  conv_lhs => rw [← hr, ← hs, Nat.mul_assoc, Nat.mul_dvd_mul_iff_left hg]
  exact ⟨(Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left,
    fun h => dvd_mul_of_dvd_right h _⟩

/-- Pushing a dyadic grid onto its low bits divides the order by the common
factor of the order and the grid compression ratio. -/
theorem lowBits_orderLaw_eq {b m : ℕ} (hb : b ≤ m) (r z : ℕ) (hz : z < 2^b) :
    (∑ y ∈ range (2^m), if y % 2^b = z then shorOrderLaw m r y else 0) =
      shorOrderLaw b (r / r.gcd (2^(m-b))) z := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_comm b e, Nat.add_sub_cancel]
  let P (x : ℕ) := ∑ y ∈ range (2^(e+b)), if y % 2^b = x then shorOrderLaw (e+b) r y else 0
  change P z = _
  apply Complex.ofReal_injective
  apply kernel_ext (m := b) _ _ _ hz
  intro d hd
  rw [law_kernel b _ d hd, ← lift_coeff (e := e) d hd (cancel_gcd r _ (by positivity))]
  have hQ : 2^e*2^b = 2^(e+b) := (pow_add ..).symm
  rw [← law_kernel _ _ _ (by rw [← hQ]; exact Nat.mul_lt_mul_of_pos_left hd (by positivity))]
  simp only [P, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero, sum_mul,
    ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt _ (by positivity))), kernel_scale hQ]
  simp [kernel]

/-- An odd order is unchanged by low-bit projection. -/
theorem oddOrderLaw_lowBits {b m r : ℕ} (hb : b ≤ m) (ho : Odd r) {z : ℕ} (hz : z < 2^b) :
    (∑ y ∈ range (2^m), if y % 2^b = z then shorOrderLaw m r y else 0) = shorOrderLaw b r z := by
  rw [lowBits_orderLaw_eq hb r z hz, (ho.coprime_two_right.pow_right _).gcd_eq_one, Nat.div_one]

/-! ## Bottom-bit lattice geometry -/

/-- The integer lattice determined by a bottom-bit observation. -/
def bottomLattice (B y : ℤ) : Set (ℤ × ℤ) := {v | ∃ h : ℤ, v.2 = v.1*y-B*h}

/-- Below the determinant threshold every independent lattice vector is strictly longer.
The determinant argument also applies to nonprimitive input vectors. -/
theorem bottomLattice_primitive_shortest {B y r e s t : ℤ}
    (hr : (r,e) ∈ bottomLattice B y) (hs : (s,t) ∈ bottomLattice B y)
    (hB : r^2+e^2 < B) (hind : r*t ≠ s*e) : r^2+e^2 < s^2+t^2 := by
  obtain ⟨h, he⟩ := hr
  obtain ⟨k, ht⟩ := hs
  change e = r*y-B*h at he
  change t = s*y-B*k at ht
  subst e t
  have hdet : r*(s*y-B*k)-s*(r*y-B*h) = B*(s*h-r*k) := by ring
  have hn : s*h-r*k ≠ 0 := by intro hz; rw [hz,mul_zero, sub_eq_zero] at hdet; exact hind hdet
  have hone : 1 ≤ (s*h-r*k)^2 := (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hn)
  have hsq := mul_le_mul_of_nonneg_left hone (sq_nonneg B)
  by_contra! hc
  have hprod := mul_le_mul_of_nonneg_left hc (add_nonneg (sq_nonneg r) (sq_nonneg (r*y-B*h)))
  have hlt := mul_self_lt_mul_self (add_nonneg (sq_nonneg r) (sq_nonneg _)) hB
  have hid : (r^2+(r*y-B*h)^2)*(s^2+(s*y-B*k)^2) =
      (B*(s*h-r*k))^2 + (r*s+(r*y-B*h)*(s*y-B*k))^2 := by ring
  rw [hid] at hprod
  nlinarith only [hsq,hprod,hlt,sq_nonneg (r*s+(r*y-B*h)*(s*y-B*k))]

/-- Two coprime nearest-peak witnesses give the same six low bits on the 1024-point grid.
Their order coordinates alone exceed the norm of the lattice vector `(1,7)`. -/
theorem bottomBit_collision_counterexample_1024 :
    Nat.Coprime 19 12 ∧ Nat.Coprime 29 2 ∧ 647 % 64 = 7 ∧ 71 % 64 = 7 ∧
    (19*647-12*1024 : ℤ) = 5 ∧ (29*71-2*1024 : ℤ) = 11 ∧
    2*|19*647-12*1024| ≤ (19 : ℤ) ∧ 2*|29*71-2*1024| ≤ (29 : ℤ) ∧
    (1,7) ∈ bottomLattice 64 7 ∧ (1:ℤ)^2+7^2 = 50 ∧ (50:ℤ) < 19^2 ∧ (50:ℤ) < 29^2 := by
  exact ⟨by decide, by decide, rfl, rfl, rfl, rfl, by decide, by decide, ⟨0,rfl⟩,
    rfl, by decide, by decide⟩

/-! ## Deterministic readouts and the endpoint bounds -/

/-- The mass of each fiber of a deterministic map of finite sets. -/
noncomputable def pushforwardLaw {α β : Type*} [Fintype α] [DecidableEq β]
    (p : α → ℝ) (f : α → β) (v : β) : ℝ :=
  ∑ x, if f x = v then p x else 0

/-- Total variation of the output law from uniform on the entire output alphabet. -/
noncomputable def pushforwardTV {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → ℝ) (f : α → β) : ℝ :=
  (1/2) * ∑ v, |pushforwardLaw p f v - (Fintype.card β : ℝ)⁻¹|

/-- Pearson divergence of the output law from uniform. -/
noncomputable def pushforwardChiSq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → ℝ) (f : α → β) : ℝ :=
  Fintype.card β * ∑ v, (pushforwardLaw p f v - (Fintype.card β : ℝ)⁻¹)^2

private theorem fiber_test {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → ℝ) (f : α → β) (g : β → ℝ) :
    ∑ v, pushforwardLaw p f v * g v = ∑ x, p x * g (f x) := by
  simp only [pushforwardLaw, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem chi_collision {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty β]
    (p : α → ℝ) (hp : ∑ x, p x = 1) (f : α → β) :
    1 + pushforwardChiSq p f = Fintype.card β * ∑ v, (pushforwardLaw p f v)^2 := by
  have hm : ∑ v, pushforwardLaw p f v = 1 := by simpa [hp] using fiber_test p f (fun _ => 1)
  have hn : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [pushforwardChiSq, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    hm, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

private theorem tv_event {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty β]
    (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) (f : α → β) (S : Finset α) :
    ∑ x ∈ S, p x - S.card / (Fintype.card β : ℝ) ≤ pushforwardTV p f := by
  classical
  let T := S.image f
  let w (v : β) := pushforwardLaw p f v - (Fintype.card β : ℝ)⁻¹
  have hz : ∑ v, w v = 0 := by
    have h := fiber_test p f (fun _ => 1)
    simp [w, sum_sub_distrib, show ∑ v, pushforwardLaw p f v = 1 by simpa [hm] using h,
      Fintype.card_ne_zero]
  have mass : ∑ x ∈ S, p x ≤ ∑ v ∈ T, pushforwardLaw p f v := by
    have h := fiber_test p f (fun v => if v ∈ T then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter] at h
    rw [h, ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ hx⟩)
      (fun x _ _ => hp x)
  have a := sum_le_sum (s := T) fun v _ => le_abs_self (w v)
  have b := sum_le_sum (s := univ \ T) fun v _ => neg_le_abs (w v)
  rw [sum_neg_distrib] at b
  have split := sum_sdiff (subset_univ T) (f := w)
  rw [hz] at split
  change _ ≤ 1/2 * ∑ v, |w v|
  rw [← sum_sdiff (subset_univ T)]
  have hT : ∑ v ∈ T, w v = (∑ v ∈ T, pushforwardLaw p f v) - T.card / (Fintype.card β : ℝ) := by
    simp [w, sum_sub_distrib, div_eq_mul_inv]
  have hc : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_image_le
  linarith only [a,b,split,hT,mass,div_le_div_of_nonneg_right hc (Nat.cast_nonneg (Fintype.card β))]

open private peak_set from ShorResearch.SimultaneousAndSharpCeiling

private theorem all_peaks (m r : ℕ) (hr : 0 < r) :
    ∃ S ⊆ range (2^m), S.card ≤ r ∧ 13/18 ≤ ∑ x ∈ S, shorOrderLaw m r x := by
  by_cases h : 2^m ≤ r
  · exact ⟨_, Subset.rfl, by simpa using h, (law_mass m r) ▸ (by norm_num : (13:ℝ)/18 ≤ 1)⟩
  have hsmall : r ≤ 2^m := by omega
  induction m generalizing r with
  | zero => simp at h; omega
  | succ m ih =>
    rcases Nat.even_or_odd r with he | ho
    · obtain ⟨s,hs⟩ := he
      have hrs : r = 2*s := by omega
      obtain ⟨S,hS,hc,hp⟩ := ih s (by omega) (by rw [pow_succ] at h; omega)
        (by rw [pow_succ] at hsmall; omega)
      let U := S.image (· + 2^m)
      have hu : Disjoint S U := by
        refine disjoint_left.mpr fun x hx hxu => ?_
        obtain ⟨z,_,rfl⟩ := mem_image.mp hxu
        have := mem_range.mp (hS hx)
        omega
      have shift (z : ℕ) (hz : z ∈ S) (i : ℕ) (hi : i < 2) :
          shorOrderLaw (m+1) r (z+i*2^m) = 2⁻¹ * shorOrderLaw m s z := by
        simpa [Nat.add_comm 1 m, hrs] using shorOrderLaw_top_uniform 1 m s z i (mem_range.mp (hS hz)) hi
      refine ⟨S ∪ U, union_subset (hS.trans (range_mono (Nat.pow_le_pow_right (by decide) (by omega)))) ?_,
        (card_union_le ..).trans (by have : U.card ≤ S.card := card_image_le; omega), ?_⟩
      · intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        have := mem_range.mp (hS hz)
        rw [mem_range,pow_succ]
        omega
      · rw [sum_union hu, sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
        have h₀ := sum_congr rfl fun z hz => shift z hz 0 (by decide)
        have h₁ := sum_congr rfl fun z hz => shift z hz 1 (by decide)
        simp only [zero_mul, add_zero, one_mul, ← mul_sum] at h₀ h₁
        linarith
    · obtain ⟨S,hS,hc,hp⟩ := peak_set ho hsmall
      exact ⟨S,hS,hc.le,hp⟩

/-- Every deterministic map satisfies both endpoint bounds, including even orders. -/
theorem pushforward_endpoint_chiSq_and_tv_lower {m r B : ℕ} (hr : 0 < r) [NeZero B]
    (f : Fin (2^m) → Fin B) :
    let p := fun x : Fin (2^m) => shorOrderLaw m r x.val
    2*B/(3*(r:ℝ)) ≤ 1 + pushforwardChiSq p f ∧ 13/18 - r/(B:ℝ) ≤ pushforwardTV p f := by
  let p (x : Fin (2^m)) := shorOrderLaw m r x.val
  have pm : ∑ x, p x = 1 := by rw [Fin.sum_univ_eq_sum_range]; exact law_mass m r
  have pn (x) : 0 ≤ p x := law_nonneg ..
  constructor
  · rw [chi_collision p pm, Fintype.card_fin]
    have col := law_collision m r hr
    rw [← Fin.sum_univ_eq_sum_range] at col
    have bound (v : Fin B) : pushforwardLaw (fun x => p x ^ 2) f v ≤ (pushforwardLaw p f v)^2 := by
      change _ ≤ (∑ x, if f x = v then p x else 0)^2
      simp only [pushforwardLaw, ← sum_filter, sq, sum_mul, mul_sum]
      exact sum_le_sum fun x hx => single_le_sum (fun y _ => mul_nonneg (pn y) (pn x)) hx
    have he := fiber_test (fun x => p x ^ 2) f (fun _ => 1)
    simp only [mul_one] at he
    have h := (col.trans (he ▸ sum_le_sum (fun v _ => bound v)))
    convert mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) B) using 1
    ring
  · obtain ⟨S,hS,hc,hp⟩ := all_peaks m r hr
    let T := S.attach.map ⟨fun z => (⟨z.val, mem_range.mp (hS z.property)⟩ : Fin (2^m)),
      fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩
    have h := tv_event p pn pm f T
    have hs : ∑ x ∈ T, p x = ∑ x ∈ S, shorOrderLaw m r x := by
      rw [sum_map]
      exact sum_attach S (shorOrderLaw m r)
    rw [hs, show T.card = S.card by simp [T], Fintype.card_fin] at h
    exact (sub_le_sub hp (div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg B))).trans h

open private normSq_sum char_orthogonal residueChar residueChar_conj residueChar_nat
  from ShorResearch.WhiteBoxAlgebraBarriers

/-- The normalized finite Fejér kernel evaluated in grid-bin units.
The geometric-sum definition includes all removable values. -/
noncomputable def phaseKernel (G : ℕ) (u : ℝ) : ℝ := (‖dirichletSum G (u/G)‖ / G)^2

/-- At its center the finite-register phase kernel has mass one. -/
theorem phaseKernel_zero {G : ℕ} (hG : 0 < G) : phaseKernel G 0 = 1 := by
  simp [phaseKernel, dirichletSum, hG.ne']

/-- The physical order law is the uniform mixture over all phase labels. -/
theorem shorOrderLaw_eq_avg_phaseKernel (m r x : ℕ) (hr : 0 < r) :
    shorOrderLaw m r x = (1/(r:ℝ))*∑ j ∈ range r, phaseKernel (2^m) (x-j*(2:ℝ)^m/r) := by
  let G := 2^m
  let : NeZero r := ⟨hr.ne'⟩
  let w (i : ℕ) := Complex.exp (2*Real.pi*Complex.I*(((x*i:ℕ):ℂ))/(G:ℂ))
  let a (j i : ℕ) := residueChar r (-((j*i:ℕ):ZMod r))*w i
  have amp (j : ℕ) : dirichletSum G (((x:ℝ)-j*G/r)/G) = ∑ i ∈ range G, a j i := by
    refine sum_congr rfl fun i _ => ?_
    dsimp only [a,w]
    rw [AddChar.map_neg_eq_inv, residueChar_nat, WhiteBoxAlgebraBarriers.addChar,
      ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [show (G:ℂ) ≠ 0 by dsimp [G]; norm_num]
    ring
  have pair (j i k : ℕ) : a j i * starRingEnd ℂ (a j k) =
      residueChar r ((j:ZMod r)*((k:ZMod r)-i))*(w i*starRingEnd ℂ (w k)) := by
    rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
    simp only [a, map_mul, residueChar_conj, neg_neg, Nat.cast_mul]
    ring
  have energy : ∑ j ∈ range r, ((‖∑ i ∈ range G, a j i‖^2:ℝ):ℂ) =
      (r:ℂ)*∑ i ∈ range G, ∑ k ∈ range G, if (generator r)^i = (generator r)^k
        then w i * starRingEnd ℂ (w k) else 0 := by
    simp_rw [normSq_sum,pair]
    rw [sum_comm]
    simp_rw [sum_comm (s := range r) (t := range G), ← sum_mul, char_orthogonal]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    have hi : (generator r)^i = (generator r)^k ↔ (k:ZMod r) = i := by
      change i • (1 : ZMod r) = k • 1 ↔ _
      simp [eq_comm]
    by_cases h : (k:ZMod r) = i <;> simp [hi,h,sub_eq_zero]
  have wave (i k : ℕ) : w i * starRingEnd ℂ (w k) =
      Complex.exp (2*Real.pi*Complex.I*(((x:ℤ)*((i:ℤ)-k):ℤ):ℂ)/G) := by
    dsimp only [w]
    rw [← Complex.exp_conj,← Complex.exp_add]
    congr 1
    simp only [map_div₀,map_mul,map_natCast,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring
  have h := congrArg Complex.re energy
  simp only [Complex.re_sum,Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,wave] at h
  rw [show (2:ℝ)^m = (G:ℝ) by simp [G]]
  change _ = (1/(r:ℝ))*∑ j ∈ range r, phaseKernel G (x-j*(G:ℝ)/r)
  simp only [phaseKernel,amp,div_pow,← sum_div]
  unfold shorOrderLaw shorProb
  change _ / (G:ℝ)^2 = _
  simp only [Complex.re_sum]
  rw [h]
  field_simp
  rfl

open Matrix
open scoped Matrix

/-! ## Parity matrices and subgroup translation -/

/-- Positions of the nonzero entries of a binary row vector. -/
def paritySupport {m : ℕ} (v : Fin m → ZMod 2) : Finset ℕ :=
  (univ.filter (fun i => v i ≠ 0)).map Fin.valEmbedding

/-- A binary readout matrix applied to the bits of an integer, least significant bit first. -/
def linearReadout {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2)) (x : ℕ) : Fin k → ZMod 2 :=
  A *ᵥ (fun i => if x.testBit i then 1 else 0)

/-- Pearson divergence for a readout specified by its binary parity checks. -/
noncomputable def linearChiSq {k m : ℕ} (p : ℕ → ℝ) (A : Matrix (Fin k) (Fin m) (ZMod 2)) : ℝ :=
  pushforwardChiSq (fun x : Fin (2^m) => p x.val) (fun x => linearReadout A x.val)

/-- Cyclic Fourier energy of the nonzero row combinations of a full-row-rank parity matrix. -/
noncomputable def subspaceFourierMass {k m : ℕ} (A : Matrix (Fin k) (Fin m) (ZMod 2))
    (d : ZMod (2^m)) : ℝ :=
  ∑ v ∈ univ.erase (0 : Fin k → ZMod 2), ‖walshFourier m (paritySupport (v ᵥ* A)) d‖^2

private noncomputable def signChar : AddChar (ZMod 2) ℝ :=
  AddChar.zmodChar 2 (show (-1:ℝ)^2 = 1 by norm_num)

private theorem sign_one : signChar 1 = -1 := by
  rw [signChar,AddChar.zmodChar_apply]
  change (-1:ℝ)^1 = -1
  ring

private theorem sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signChar (∑ i ∈ s, f i) = ∏ i ∈ s, signChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

private theorem sign_word {m : ℕ} (v : Fin m → ZMod 2) (x : ℕ) :
    signChar (v ⬝ᵥ (fun i => if x.testBit i then 1 else 0)) =
      walshSign (paritySupport v) (readBits (paritySupport v) x) := by
  simp only [dotProduct,sign_sum,walshSign,paritySupport,prod_map,prod_filter]
  apply prod_congr rfl
  intro i _
  have mem : (i:ℕ) ∈ paritySupport v ↔ v i ≠ 0 := by simp [paritySupport, Fin.valEmbedding]
  change _ = if v i ≠ 0 then (if (i:ℕ) ∈ readBits (paritySupport v) x then -1 else 1) else 1
  simp only [readBits, mem_filter, mem]
  by_cases h : v i = 0
  · simp [h]
  · have h₁ : v i = 1 := by
      revert h
      generalize v i = z
      exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) z
    cases x.testBit i <;> simp [h₁,sign_one]

private theorem binary_orthogonal {k : ℕ} (x y : Fin k → ZMod 2) :
    (∑ v, signChar (v ⬝ᵥ x)*signChar (v ⬝ᵥ y)) = if x = y then (2:ℝ)^k else 0 := by
  simp only [dotProduct,sign_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => signChar (j*x i)*signChar (j*y i))]
  have coord (a b : ZMod 2) :
      (∑ i : ZMod 2, signChar (i*a)*signChar (i*b)) = if a = b then 2 else 0 := by
    change (∑ i : Fin 2, _) = _
    rw [Fin.sum_univ_two]
    change signChar (0*a)*signChar (0*b) + signChar (1*a)*signChar (1*b) = _
    simp only [zero_mul,one_mul,AddChar.map_zero_eq_one,one_mul]
    have bits (c : ZMod 2) : c = 0 ∨ c = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
    rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;> norm_num [sign_one]
  simp_rw [coord]
  split_ifs with h
  · simp [h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Binary Parseval on the output alphabet. For a full-row-rank matrix the nonzero
coefficient vectors enumerate the distinct nonzero members of its row space. -/
theorem linearChiSq_eq_sum_walshBias_sq {m k : ℕ} (p : ℕ → ℝ)
    (hp : ∑ x ∈ range (2^m), p x = 1) (A : Matrix (Fin k) (Fin m) (ZMod 2)) :
    linearChiSq p A = ∑ v ∈ univ.erase (0 : Fin k → ZMod 2), (walshBias m p (paritySupport (v ᵥ* A)))^2 := by
  let f (x : Fin (2^m)) := linearReadout A x
  let P := pushforwardLaw (fun x : Fin (2^m) => p x.val) f
  have bit (v : Fin k → ZMod 2) : ∑ y, P y * signChar (v ⬝ᵥ y) =
      walshBias m p (paritySupport (v ᵥ* A)) := by
    rw [fiber_test]
    simp only [f,linearReadout,dotProduct_mulVec,sign_word,walshBias]
    exact Fin.sum_univ_eq_sum_range (fun x => p x * walshSign _ (readBits (paritySupport (v ᵥ* A)) x)) _
  have pair (v : Fin k → ZMod 2) :
      (walshBias m p (paritySupport (v ᵥ* A)))^2 =
      ∑ x, ∑ y, P x*P y*(signChar (v ⬝ᵥ x)*signChar (v ⬝ᵥ y)) := by
    rw [← bit,sq,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have total : (∑ v, (walshBias m p (paritySupport (v ᵥ* A)))^2) =
      (2:ℝ)^k*∑ y, P y^2 := by
    simp_rw [pair]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp only [← mul_sum,binary_orthogonal,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
    ring
  have pm : ∑ x : Fin (2^m), p x.val = 1 := by rwa [Fin.sum_univ_eq_sum_range]
  have zero : walshBias m p (paritySupport (0 ᵥ* A)) = 1 := by
    simpa [paritySupport,walshBias,walshSign] using hp
  rw [← add_sum_erase _ _ (mem_univ 0),zero,one_pow] at total
  have col := chi_collision _ pm f
  change 1 + linearChiSq p A = _ at col
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat] at col
  linarith

open SimultaneousAndSharpCeiling
open private cyclic_parseval translated_mass window_order from ShorResearch.SimultaneousAndSharpCeiling
open private pair_coset word word_abs fourier_zero fourier_nat transform_energy coeff_nonneg
  cut_le_one cutCoeff divisor_column window_card from ShorResearch.SingleWalshReadout
open private sum_grid from ShorResearch.PreconditionedCeiling

/-- Translate a probability mass function cyclically on its dyadic register. -/
noncomputable def translatedLaw (m : ℕ) (p : ℕ → ℝ) (b : ZMod (2^m)) (x : ℕ) : ℝ :=
  p ((x : ZMod (2^m))+b).val

private theorem full_word_diagonal (m r : ℕ) (S : Finset ℕ) :
    (∑ b : ZMod (2^m), (walshBias m (translatedLaw m (shorOrderLaw m r) b) S)^2)/(2:ℝ)^m =
      ∑ d, (shorFourierCoeff m r d)^2 * ‖walshFourier m S d‖^2 := by
  let Q := 2^m
  let P (x : ZMod Q) := shorOrderLaw m r x.val
  let W (x : ZMod Q) := word S x.val
  let X (b : ZMod Q) := walshBias m (translatedLaw m (shorOrderLaw m r) b) S
  have expand (b : ZMod Q) : X b = ∑ x, P (x+b)*W x := by
    rw [grid_sum]
    exact sum_congr rfl fun x hx => by simp [W, ZMod.val_natCast_of_lt (mem_range.mp hx)]; rfl
  have symb (d : ZMod Q) : lawSymbol X d = (shorFourierCoeff m r d:ℂ) * ((Q:ℂ)*walshFourier m S d) := by
    change (∑ b, (X b : ℂ)*phase Q (d*b)) = _
    rw [← char_sum]
    have spec : (Q:ℂ)*walshFourier m S d = ∑ x, (W x:ℂ)*phase Q (-(d*x)) := by
      unfold walshFourier coeff
      field_simp [show (Q:ℂ) ≠ 0 by dsimp [Q]; norm_num]
      rfl
    rw [spec,mul_sum]
    simp_rw [expand,Complex.ofReal_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_mul,← Equiv.sum_comp (Equiv.addLeft x) (fun a : ZMod Q => (P a:ℂ)*phase Q (d*a)),sum_mul]
    apply sum_congr rfl
    intro b _
    have tone : phase Q (d*b) = phase Q (d*(x+b))*phase Q (-(d*x)) := by
      rw [← AddChar.map_add_eq_mul,mul_add,add_neg_cancel_comm]
    rw [tone,Complex.ofReal_mul]
    simp only [Equiv.coe_addLeft]
    ring
  have h := cyclic_parseval X
  simp_rw [symb,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,mul_pow,sq_abs] at h
  change (∑ b, X b^2)/(2:ℝ)^m = _
  rw [h]
  have hg : (Q:ℝ) = 2^m := by simp [Q]
  rw [← hg,div_eq_iff (by dsimp [Q]; positivity)]
  rw [mul_comm (∑ _, _),mul_sum,mul_sum]
  exact sum_congr rfl fun d _ => by field_simp [show (Q:ℝ) ≠ 0 by dsimp [Q]; positivity]

private theorem subgroup_word {m b r : ℕ} (hb : b ≤ m) (ho : Odd r) (hr : 2*2^b ≤ r)
    (S : Finset ℕ) :
    let X (a : ZMod (2^m)) := walshBias m (translatedLaw m (shorOrderLaw m r) a) S
    (2:ℝ)^b * ∑ j ∈ range (2^(m-b)), X (j*(2^b:ℕ)) ^ 2 = ∑ a, X a ^ 2 := by
  intro X
  let P (x : ZMod (2^m)) := shorOrderLaw m r x.val
  let J := range (2^(m-b))
  let z (j : ℕ) : ZMod (2^m) := j*(2^b:ℕ)
  have pair (x y : ZMod (2^m)) :
      (2:ℝ)^b * ∑ j ∈ J, P (x+z j)*P (y+z j) = ∑ a, P (x+a)*P (y+a) := by
    have h := pair_coset hb ho hr x (y-x)
    change (2:ℝ)^b * ∑ j ∈ J, P (x+z j)*P (x+z j+(y-x)) = ∑ a, P a * P (a+(y-x)) at h
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun a => P a * P (a+(y-x)))] at h
    simpa only [Equiv.coe_addLeft, show ∀ a, x+a+(y-x) = y+a by intro a; abel] using h
  have expand (a : ZMod (2^m)) : X a^2 = ∑ x ∈ range (2^m), ∑ y ∈ range (2^m),
      (P (x+a)*P (y+a))*(word S x*word S y) := by
    change (∑ x ∈ range (2^m), P (x+a)*word S x)^2 = _
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  change (2:ℝ)^b * ∑ j ∈ J, X (z j)^2 = ∑ a, X a^2
  simp_rw [expand]
  rw [sum_comm (s := J),sum_comm (s := univ),mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := J),sum_comm (s := univ),mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← sum_mul,← sum_mul,← mul_assoc,pair]

private theorem word_diagonal {n r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n) (S : Finset ℕ)
    (hs : S ⊆ range (2*n)) (hne : S.Nonempty) :
    let m := 2*n
    (∑ j ∈ range (4*2^n), (walshBias m (translatedLaw m (shorOrderLaw m r)
      (j*(2^(m-(n+2)):ℕ))) S)^2)/(4*(2:ℝ)^n) =
      ∑ d ∈ univ.erase 0, (shorFourierCoeff m r d)^2 * ‖walshFourier m S d‖^2 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  let n := 2+s
  let m := 2*n
  have hb : m-(n+2) = s := by dsimp [m,n]; omega
  have hs' : s ≤ m := by dsimp [m,n]; omega
  have hr' := (mem_Ioc.mp (mem_filter.mp hr).1).1
  rw [show 2+s-1=s+1 by omega,pow_succ,Nat.mul_comm] at hr'
  have h := subgroup_word hs' (window_order hr).2 hr'.le S
  have hK : 2^(m-s) = 4*2^n := by rw [show m-s=2+n by dsimp [m,n]; omega,pow_add]; rfl
  let X (a : ZMod (2^m)) := walshBias m (translatedLaw m (shorOrderLaw m r) a) S
  change (2:ℝ)^s * ∑ j ∈ range (2^(m-s)), X (j*(2^s:ℕ))^2 = ∑ a, X a^2 at h
  rw [hK] at h
  have all := full_word_diagonal m r S
  rw [← add_sum_erase _ (fun d => (shorFourierCoeff m r d)^2 * ‖walshFourier m S d‖^2) (mem_univ 0),fourier_zero hs hne,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_add] at all
  change (∑ a, X a^2)/(2:ℝ)^m = _ at all
  change (∑ j ∈ range (4*2^n), X (j*(2^(m-(n+2)):ℕ))^2)/(4*(2:ℝ)^n) = _
  rw [hb,← all,← h,show (2:ℝ)^m = 2^s*(4*2^n) by
    rw [show m=s+(2+n) by dsimp [m,n]; omega,pow_add,pow_add]; norm_num]
  field_simp

/-- Subgroup translation of size four times the order scale removes every cross term
for any independent family of binary parity checks. -/
theorem dithered_linearSubspace_chiSq_eq_diagonal {n k r : ℕ} (hn : 2 ≤ n) (hr : r ∈ oddOrders n)
    (A : Matrix (Fin k) (Fin (2*n)) (ZMod 2)) (hA : Function.Injective (fun v => v ᵥ* A)) :
    let m := 2*n
    (∑ j ∈ range (4*2^n), linearChiSq (translatedLaw m (shorOrderLaw m r)
      (j*(2^(m-(n+2)):ℕ))) A)/(4*(2:ℝ)^n) =
      ∑ d ∈ univ.erase 0, (shorFourierCoeff m r d)^2 * subspaceFourierMass A d := by
  let m := 2*n
  have pm (b : ZMod (2^m)) : ∑ x ∈ range (2^m), translatedLaw m (shorOrderLaw m r) b x = 1 :=
    translated_mass (fun x : ZMod (2^m) => shorOrderLaw m r x.val) ((sum_grid _ _).trans (law_mass ..)) b
  dsimp only
  have h (b : ZMod (2^(2*n))) := linearChiSq_eq_sum_walshBias_sq _ (pm b) A
  dsimp only [m] at h
  simp only [h,subspaceFourierMass,mul_sum]
  rw [sum_comm,sum_div,sum_comm (s := univ.erase (0 : ZMod (2^m)))]
  apply sum_congr rfl
  intro v hv
  apply word_diagonal hn hr
  · intro i hi
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    exact mem_range.mpr a.isLt
  · have h : v ᵥ* A ≠ 0 := fun he => (mem_erase.mp hv).1 (hA (by simpa using he))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨_,mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩

private theorem weighted_column {m : ℕ} (R : Finset ℕ) {d : ZMod (2^m)} (hd : d ≠ 0) :
    ∑ r ∈ R, (shorFourierCoeff m r d)^2 ≤ maxDivisorCount (2^m) := by
  have ht := d.val_lt
  have hp := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero d).mp hd)
  let D : ℝ := maxDivisorCount (2^m)
  let a := ((2^m-d.val:ℕ):ℝ)/(2:ℝ)^m
  let b := (d.val:ℝ)/(2:ℝ)^m
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have sumOne : a+b = 1 := by dsimp [a,b]; rw [Nat.cast_sub ht.le]; push_cast; field_simp; ring
  have ramp (r) : shorFourierCoeff m r d =
      (if r ∣ d.val then (1:ℝ) else 0)*a + (if r ∣ 2^m-d.val then 1 else 0)*b := by
    simp [a,b,shorFourierCoeff,ite_mul]
  have le (r) : (shorFourierCoeff m r d)^2 ≤ shorFourierCoeff m r d := by
    have h := cut_le_one m r d
    rw [cutCoeff,ite_eq_right hd] at h
    nlinarith only [mul_nonneg (coeff_nonneg m r d) (sub_nonneg.mpr h)]
  refine (sum_le_sum fun r _ => le r).trans ?_
  simp_rw [ramp,sum_add_distrib,← sum_mul]
  have h₁ := divisor_column R (mem_Ico.mpr ⟨hp,ht⟩)
  have h₂ := divisor_column R (d := 2^m-d.val) (Q := 2^m) (mem_Ico.mpr ⟨by omega,by omega⟩)
  exact (add_le_add (mul_le_mul_of_nonneg_right h₁ ha) (mul_le_mul_of_nonneg_right h₂ hb)).trans_eq
    (by change D*a+D*b=D; rw [← mul_add,sumOne,mul_one])

/-- The odd-window mean for a fixed rank-`k` binary readout has the sharp divisor-count
prefactor four and exactly `2^k-1` nonconstant Walsh words. -/
theorem dithered_linearSubspace_half_density_mean_chiSq {n k : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin k) (Fin (2*n)) (ZMod 2)) (hA : Function.Injective (fun v => v ᵥ* A)) :
    let m := 2*n
    (1/((oddOrders n).card:ℝ))*(∑ r ∈ oddOrders n, (∑ j ∈ range (4*2^n),
      linearChiSq (translatedLaw m (shorOrderLaw m r) (j*(2^(m-(n+2)):ℕ))) A)/(4*(2:ℝ)^n)) ≤
      (4*maxDivisorCount (2^m)/(2:ℝ)^n)*((2:ℝ)^k-1) := by
  let m := 2*n
  have wordEnergy (S : Finset ℕ) : ∑ d : ZMod (2^m), ‖walshFourier m S d‖^2 = 1 := by
    rw [grid_sum]
    simpa only [fourier_nat] using transform_energy (T := 2^m)
      (fun a => (word S a:ℂ)) (fun a => by rw [Complex.norm_real,Real.norm_eq_abs,word_abs])
  have mass (d) : 0 ≤ subspaceFourierMass A d := sum_nonneg fun _ _ => sq_nonneg _
  have total : (∑ d ∈ univ.erase 0, subspaceFourierMass A d) ≤ (2:ℝ)^k-1 := by
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun d _ _ => mass d)).trans_eq ?_
    simp only [subspaceFourierMass]
    rw [sum_comm]
    dsimp only [m] at wordEnergy
    simp only [wordEnergy,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_sub (show 1 ≤ 2^k by exact Nat.one_le_pow _ _ (by decide)),
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  dsimp only
  rw [sum_congr rfl fun r hr => dithered_linearSubspace_chiSq_eq_diagonal hn hr A hA,sum_comm]
  simp_rw [← sum_mul]
  have h := sum_le_sum (s := univ.erase (0:ZMod (2^m))) fun d hd =>
    mul_le_mul_of_nonneg_right (weighted_column (oddOrders n) (mem_erase.mp hd).1) (mass d)
  rw [← mul_sum] at h
  have bound := h.trans (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _))
  have hc : ((oddOrders n).card:ℝ)*4 = (2:ℝ)^n := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm,window_card,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    norm_num
  have pos : 0 < ((oddOrders n).card:ℝ) := by linarith only [hc,show (0:ℝ)<2^n by positivity]
  rw [← hc,one_div,← div_eq_inv_mul,div_mul_eq_mul_div,div_le_div_iff₀ pos (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right bound pos.le]

open private tv_set_lower sum_centered_sq from ShorResearch.SimultaneousAndSharpCeiling
open private single_peak fejer_lower from ShorResearch.UniformWalshAndHybridBasis
open private window_image from ShorResearch.SingleWalshReadout

/-! ## Positive peak excess at half density -/

-- Select an odd number of centered residuals. Their variance is (L²-1)/12.
private theorem peak_excess {m r a : ℕ} (ho : Odd r) (hr : r ≤ 2^m) (ha : 2*a+1 ≤ r)
    (F : Finset ℕ) :
    let L : ℝ := 2*a+1
    L/r*(1-r/(2:ℝ)^F.card) - L/r/400 - (19/72)*(L/r)^3 ≤ marginalTV m (shorOrderLaw m r) F := by
  let Q := 2^m
  let L := 2*a+1
  have rp : (0:ℝ) < r := by exact_mod_cast ho.pos
  have hq : 0 < Q := by dsimp [Q]; positivity
  let R := ZMod.unitOfCoprime r (ho.coprime_two_right.pow_right m)
  let Y (i : ℕ) : ZMod Q := (↑(R⁻¹) : ZMod Q) * (i-a)
  have key (i : ℕ) : (r : ZMod Q) * Y i + a = i := by
    change (R : ZMod Q) * ((↑(R⁻¹) : ZMod Q) * _) + _ = _
    rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  have bound {i : ℕ} (hi : i ∈ range L) : i < Q := ((mem_range.mp hi).trans_le ha).trans_le hr
  have hinj : Set.InjOn (fun i => (Y i).val) (range L) := by
    intro i hi j hj he
    have eq := (key i).symm.trans ((congrArg (fun z : ZMod Q => r*z+a)
      (ZMod.val_injective Q he)).trans (key j))
    simpa only [ZMod.val_natCast_of_lt (bound hi), ZMod.val_natCast_of_lt (bound hj)] using congrArg ZMod.val eq
  let S := (range L).image (fun i => (Y i).val)
  have hS : S ⊆ range Q := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Y i).val_lt
  have tv := tv_set_lower _ (law_nonneg m r) (law_mass m r) F S hS
  rw [show S.card=L by dsimp only [S]; rw [card_image_of_injOn hinj,card_range],sum_image hinj] at tv
  -- The tangent to the squared kernel estimate at 1/20 retains a uniform quartic gain.
  have point (i : ℕ) (hi : i ∈ range L) :
      399/400-(19/6)*(((i:ℝ)-a)/r)^2 ≤ r * shorOrderLaw m r (Y i).val := by
    let y := (Y i).val
    let j := (r*y+a)/Q
    have modEq : (r*y+a)%Q = i := by
      have e : ((r*y+a : ℕ) : ZMod Q) = i := by push_cast; simpa [y] using key i
      simpa only [ZMod.val_natCast] using (congrArg ZMod.val e).trans (ZMod.val_natCast_of_lt (bound hi))
    have natEq := Nat.mod_add_div (r*y+a) Q
    rw [modEq] at natEq
    have eq : (i:ℝ) + Q*j = r*y+a := by exact_mod_cast natEq
    let x := ((i:ℝ)-a)/r
    have hx : |x| ≤ 3/4 := by
      have h₁ : (i:ℝ) ≤ 2*a := by exact_mod_cast (show i ≤ 2*a by have := mem_range.mp hi; dsimp [L] at this; omega)
      have h₂ : 2*(a:ℝ)+1 ≤ r := by exact_mod_cast ha
      rw [abs_le]
      exact ⟨(le_div_iff₀ rp).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i]),
        (div_le_iff₀ rp).mpr (by linarith)⟩
    have arg : x/Q = (y:ℝ)/Q-(j:ℝ)/r := by dsimp [x]; field_simp; linarith
    have h := fejer_lower hq (le_refl |x|) hx
    rw [arg,sq_abs] at h
    exact (show 399/400-19/6*x^2 ≤ (1-5*x^2/3)^2 by nlinarith only [sq_nonneg (5*x^2/3-1/20)]).trans
      (h.trans (single_peak ho.pos j y))
  have h := sum_le_sum point
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,div_pow,← sum_div] at h
  have var := sum_centered_sq L a
  have hL : (L:ℝ) = 2*a+1 := by simp [L]
  have hv : ∑ i ∈ range L, ((i:ℝ)-a)^2 ≤ (L:ℝ)^3/12 := by
    rw [hL] at var ⊢
    nlinarith only [var,Nat.cast_nonneg (α := ℝ) a]
  have bnd := div_le_div_of_nonneg_right hv (sq_nonneg (r:ℝ))
  dsimp only
  rw [← hL]
  apply le_trans _ tv
  field_simp [rp.ne'] at h bnd ⊢
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^F.card by positivity),
    mul_le_mul_of_nonneg_right bnd (show 0 ≤ (2:ℝ)^F.card by positivity)]

private theorem rounded_excess {m r : ℕ} (ho : Odd r) (hr : r ≤ 2^m) (F : Finset ℕ)
    (hw : r ≤ 2^F.card) (w : ℝ) (hw₀ : 1 ≤ w*r) (hw₁ : w ≤ 1) :
    w*(1-r/(2:ℝ)^F.card)-w/400-(19/72)*w^3-2/r ≤ marginalTV m (shorOrderLaw m r) F := by
  let a := ⌊(w*r-1)/2⌋₊
  have rp : (0:ℝ) < r := by exact_mod_cast ho.pos
  have hlo := Nat.floor_le (show 0 ≤ (w*r-1)/2 by linarith)
  have hhi := Nat.lt_floor_add_one ((w*r-1)/2)
  change (a:ℝ) ≤ _ at hlo
  change _ < (a:ℝ)+1 at hhi
  have ha : 2*a+1 ≤ r := by
    exact_mod_cast (show 2*(a:ℝ)+1 ≤ r by linarith only [hlo,mul_le_mul_of_nonneg_right hw₁ rp.le])
  let u := (2*(a:ℝ)+1)/r
  have hu : u ≤ w := (div_le_iff₀ rp).mpr (by linarith only [hlo])
  have hu' : w - 2/r ≤ u := by dsimp [u]; rw [sub_div' rp.ne',div_le_div_iff_of_pos_right rp]; linarith only [hhi]
  let v := 1-r/(2:ℝ)^F.card
  have hv : 0 ≤ v := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hw))
  have hv' : v ≤ 1 := sub_le_self _ (by positivity)
  refine le_trans ?_ (peak_excess ho hr ha F)
  change w*v - w/400 - _ - _ ≤ u*v - u/400 - _
  have h₁ := mul_le_mul_of_nonneg_right hu' hv
  have h₂ := pow_le_pow_left₀ (by dsimp [u]; positivity : 0 ≤ u) hu 3
  have h₃ := mul_le_mul_of_nonneg_left hv' (show 0 ≤ 2/(r:ℝ) by positivity)
  linarith only [h₁,h₂,h₃,hu]

private theorem four_block_bound {n : ℕ} (hn : 12 ≤ n) (F : ℕ → Finset ℕ)
    (hF : ∀ r ∈ oddOrders n, (F r).card = n) :
    6629/64000-4/(2:ℝ)^n ≤ (1/((oddOrders n).card:ℝ))*∑ r ∈ oddOrders n, marginalTV (2*n) (shorOrderLaw (2*n) r) (F r) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  let n := 12+s
  let K := 2^(8+s)
  let M := 16*K
  let f (i : ℕ) := 8*K+2*i+1
  let X (i : ℕ) := marginalTV (2*n) (shorOrderLaw (2*n) (f i)) (F (f i))
  -- Each width is the fraction of centered residuals kept in one quarter of the order window.
  let w (j : ℕ) : ℝ := if j=0 then 3/4 else if j=1 then 3/5 else if j=2 then 1/2 else 1/4
  have Kp : 256 ≤ K := by dsimp [K]; rw [pow_add]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have Mscale : 2^n = M := by dsimp [n,M,K]; rw [pow_add,pow_add]; ring
  have win : oddOrders n = (range (4*K)).image f := by
    rw [show n = (10+s)+2 by dsimp [n]; omega,window_image,show 10+s=2+(8+s) by omega,pow_add]
    norm_num [K,f,← Nat.mul_assoc]
  have inj : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have Mr : (M:ℝ) = 16*K := by simp [M]
  have kp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have point (j : ℕ) (hj : j < 4) (i : ℕ) (hi : i ∈ range K) :
      w j*(1-(f (i+j*K):ℝ)/M) - w j/400 - 19/72*(w j)^3 - 4/(M:ℝ) ≤ X (i+j*K) := by
    let r := f (i+j*K)
    have idx : i+j*K < 4*K := by
      have := Nat.mul_le_mul_right K (show j+1 ≤ 4 by omega)
      rw [Nat.succ_mul] at this
      have := mem_range.mp hi
      omega
    have hr : r ∈ oddOrders n := by rw [win]; exact mem_image_of_mem _ (mem_range.mpr idx)
    have rb : r ≤ M := by dsimp [r,f,M]; omega
    have ra : 8*K ≤ r := by dsimp [r,f]; omega
    have ro : Odd r := (mem_filter.mp hr).2
    have q : r ≤ 2^(2*n) := (rb.trans_eq Mscale.symm).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have r₁ : (8:ℝ)*K ≤ r := by exact_mod_cast ra
    have wl : 1/4 ≤ w j := by dsimp [w]; split_ifs <;> norm_num
    have h := rounded_excess ro q (F r) (by rw [hF r hr,Mscale]; exact rb) (w j)
      (by linarith only [r₁,mul_le_mul_of_nonneg_right wl (Nat.cast_nonneg (α := ℝ) r),show (256:ℝ) ≤ K by exact_mod_cast Kp])
      (by dsimp [w]; split_ifs <;> norm_num)
    rw [hF r hr,show (2:ℝ)^n = M by exact_mod_cast Mscale] at h
    have err : 2/(r:ℝ) ≤ 4/(M:ℝ) := by rw [Mr,div_le_div_iff₀ (by exact_mod_cast ro.pos) (by positivity)]; linarith only [r₁]
    exact (sub_le_sub_left err _).trans h
  have ids : ∀ t : ℕ, 2*(∑ i ∈ range t, (i:ℝ)) = t*(t-1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ,Nat.cast_succ]; linarith
  have block (j : ℕ) (hj : j < 4) :
      (K:ℝ)*(w j*(1-(9+2*j)/16)-w j/400-19/72*(w j)^3)-1/4 ≤ ∑ i ∈ range K, X (i+j*K) := by
    refine le_trans ?_ (sum_le_sum (point j hj))
    simp only [sum_sub_distrib,← mul_sum,← sum_div,sum_const,card_range,nsmul_eq_mul,mul_one,f,
      Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,sum_add_distrib,Mr]
    field_simp
    nlinarith only [congrArg (fun x : ℝ => x*w j) (ids K)]
  have total := sum_le_sum (s := range 4) fun j hj => block j (mem_range.mp hj)
  change _ ≤ _ * ∑ r ∈ oddOrders n, marginalTV (2*n) (shorOrderLaw (2*n) r) (F r)
  rw [win,card_image_of_injective _ inj,card_range,sum_image inj.injOn,one_div ((4*K:ℕ):ℝ),← div_eq_inv_mul,
    le_div_iff₀ (by push_cast; positivity)]
  change _ ≤ ∑ i ∈ range (4*K), X i
  rw [sum_blocks,sum_comm]
  push_cast
  rw [show (2:ℝ)^n = 16*K by exact_mod_cast Mscale]
  have cancel : (6629/64000-4/(16*(K:ℝ)))*(4*K) = 6629/16000*K-1 := by field_simp; ring
  rw [cancel]
  norm_num [sum_range_succ,w] at total ⊢
  linarith only [total]

/-- Order-dependent half-density masks have mean TV at least one tenth for twelve
or more order bits, and at least the positive-peak constant with error at most four divided by the order scale. -/
theorem oddWindow_halfDensity_tv_positivePeakExcess {n : ℕ} (hn : 12 ≤ n) (F : ℕ → Finset ℕ)
    (hF : ∀ r ∈ oddOrders n, (F r).card = n) :
    max (1/10) (2*Real.sqrt 15/75-4/(2:ℝ)^n) ≤
      (1/((oddOrders n).card:ℝ))*∑ r ∈ oddOrders n, marginalTV (2*n) (shorOrderLaw (2*n) r) (F r) := by
  refine le_trans (max_le ?_ ?_) (four_block_bound hn F hF)
  · have hp : (4096:ℝ) ≤ 2^n := by
      exact (show (4096:ℝ) = 2^12 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hn)
    have he : 4/(2:ℝ)^n ≤ 4/4096 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
    linarith
  · have hs := Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)
    have small : Real.sqrt 15 ≤ 31/8 := by nlinarith
    linarith

open private dirichletSum_add_int sum_exp_int_div_eq from ShorResearch.ScatteredReadout

/-! ## Circular phase tails and above-half total variation -/

private theorem kernel_sine {G : ℕ} (hG : 0 < G) (u : ℝ) :
    ‖dirichletSum G (u/G)‖ * |Real.sin (Real.pi*(u/G))| = |Real.sin (Real.pi*u)| := by
  let t := Real.pi*(u/G)
  let z := Complex.exp (Complex.I * (↑(2*t) : ℂ))
  have term (j : ℕ) : Complex.exp (2*Real.pi*Complex.I*(j:ℝ)*((u/G:ℝ):ℂ)) = z^j := by
    rw [← Complex.exp_nat_mul]
    dsimp [z,t]
    push_cast
    ring_nf
  have hnorm (v : ℝ) : ‖Complex.exp (Complex.I*(↑(2*v):ℂ))-1‖ = 2*|Real.sin v| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one,show 2*v/2=v by ring,Real.norm_eq_abs,abs_mul]
    norm_num
  have power : z^G = Complex.exp (Complex.I*(↑(2*(Real.pi*u)):ℂ)) := by
    rw [← term]
    congr 1
    push_cast
    field_simp [(Nat.cast_ne_zero.mpr hG.ne' : (G:ℂ) ≠ 0)]
  have h := congrArg (fun v : ℂ => ‖v‖) (geom_sum_mul z G)
  change ‖(∑ i ∈ range G, z^i)*(z-1)‖ = ‖z^G-1‖ at h
  rw [norm_mul,power,hnorm t,hnorm (Real.pi*u)] at h
  unfold dirichletSum
  simp_rw [term]
  dsimp only [t] at h
  linarith

private theorem kernel_period {G : ℕ} (hG : 0 < G) (u : ℝ) (k : ℤ) :
    phaseKernel G (u+k*G) = phaseKernel G u := by
  simp only [phaseKernel,add_div,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hG.ne' : (G:ℝ) ≠ 0),
    dirichletSum_add_int]

private theorem integer_sine (z : ℤ) (c : ℝ) :
    |Real.sin (Real.pi*((z:ℝ)-c))| = |Real.sin (Real.pi*c)| := by
  rw [mul_sub,mul_comm Real.pi (z:ℝ),Real.sin_int_mul_pi_sub,abs_neg,abs_mul,abs_zpow]
  norm_num

private theorem kernel_envelope {G : ℕ} (hG : 0 < G) (z : ℤ) (c : ℝ)
    (hp : 0 < |(z:ℝ)-c|) (hb : |(z:ℝ)-c| ≤ G/2) :
    phaseKernel G (z-c) ≤ Real.sin (Real.pi*c)^2 / (4*((z:ℝ)-c)^2) := by
  let u := (z:ℝ)-c
  have g : (0:ℝ) < G := by exact_mod_cast hG
  have chord : 2*|u|/G ≤ |Real.sin (Real.pi*(u/G))| := by
    have hs := Real.mul_le_sin (x := Real.pi*(|u|/G)) (by positivity)
      (by have := (div_le_iff₀ g).mpr (show |u| ≤ (1/2)*G by linarith only [hb]); nlinarith [Real.pi_pos,
          mul_le_mul_of_nonneg_left this Real.pi_pos.le])
    have arg : Real.pi*(|u|/G) = |Real.pi*(u/G)| := by rw [abs_mul,abs_div,abs_of_pos g,abs_of_pos Real.pi_pos]
    have hsine : Real.sin |Real.pi*(u/G)| ≤ |Real.sin (Real.pi*(u/G))| := by
      cases le_total 0 (Real.pi*(u/G)) with
      | inl h => rw [abs_of_nonneg h]; exact le_abs_self _
      | inr h => rw [abs_of_nonpos h,Real.sin_neg]; exact neg_le_abs _
    rw [← arg] at hsine
    convert hs.trans hsine using 1
    field_simp
  have he := kernel_sine hG u
  rw [show u = (z:ℝ)-c from rfl,integer_sine] at he
  have h := (mul_le_mul_of_nonneg_left chord (norm_nonneg (dirichletSum G (u/G)))).trans_eq he
  have h' : (‖dirichletSum G (u/G)‖/G)*(2*|u|) ≤ |Real.sin (Real.pi*c)| := by
    convert h using 1
    ring
  have sq := pow_le_pow_left₀ (by positivity) h' 2
  change (‖dirichletSum G (u/G)‖/G)^2 ≤ _ / (4*u^2)
  have hp' : u ≠ 0 := abs_pos.mp hp
  rw [le_div_iff₀ (by positivity)]
  simpa only [mul_pow,sq_abs,show (2:ℝ)^2=4 by norm_num,mul_assoc] using sq

private theorem inverse_square_side (S : Finset ℤ) (c W : ℝ) (hW : 1/2 < W)
    (hS : ∀ z ∈ S, W ≤ (z:ℝ)-c) :
    ∑ z ∈ S, 1/((z:ℝ)-c)^2 ≤ 1/(W-1/2) := by
  induction S using Finset.induction_on_min generalizing W with
  | empty => simp only [sum_empty]; positivity
  | insert z S hmin ih =>
    let d := (z:ℝ)-c
    have hd : W ≤ d := hS _ (mem_insert_self ..)
    have hi := ih (d+1) (by linarith) (fun y hy => by
      have h : z+1 ≤ y := hmin y hy
      have hr : (z:ℝ)+1 ≤ y := by exact_mod_cast h
      dsimp only [d]; linarith)
    have ht : 1/d^2 + 1/(d+1-1/2) ≤ 1/(d-1/2) := by
      have hd₀ : 0 < d := by linarith
      have hm : 0 < d-1/2 := by linarith
      have hp : 0 < d+1-1/2 := by linarith
      rw [add_comm, ← le_sub_iff_add_le',div_sub_div _ _ hm.ne' hp.ne',div_le_div_iff₀ (sq_pos_of_pos hd₀) (mul_pos hm hp)]
      linarith only
    rw [sum_insert (fun hz => (hmin _ hz).false)]
    have last : 1/(d-1/2) ≤ 1/(W-1/2) := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith only [hi,ht,last]

private noncomputable def arcBins (G : ℕ) (c W : ℝ) : Finset (ZMod G) :=
  (Icc ⌈c-W⌉ ⌊c+W⌋).image (fun z : ℤ => (z:ZMod G))

/-- Union of the closed circular neighborhoods of the phase centers, in grid-bin units. -/
noncomputable def phasePeakSet (m r : ℕ) (W : ℝ) : Finset (ZMod (2^m)) :=
  (range r).biUnion (fun j => arcBins (2^m) ((j:ℝ)*(2:ℝ)^m/r) W)

private theorem arc_card (G : ℕ) (c W : ℝ) (hw : 0 ≤ W) :
    (arcBins G c W).card ≤ ⌊2*W⌋₊+1 := by
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  have h : ⌊c+W⌋-⌈c-W⌉ ≤ ⌊2*W⌋ := Int.le_floor.mpr (by
    push_cast; linarith [Int.floor_le (c+W),Int.le_ceil (c-W)])
  have h' : (⌊2*W⌋₊:ℤ) = ⌊2*W⌋ := Int.natCast_floor_eq_floor (by positivity)
  omega

private theorem kernel_tail {G : ℕ} [NeZero G] (c W : ℝ) (hw : 1/2 < W)
    (S : Finset (ZMod G)) (hout : ∀ x ∈ S, x ∉ arcBins G c W) :
    ∑ x ∈ S, phaseKernel G (x.val-c) ≤ Real.sin (Real.pi*c)^2 / (2*(W-1/2)) := by
  let k (x : ZMod G) := round (((x.val:ℝ)-c)/G)
  let z (x : ZMod G) : ℤ := (x.val:ℤ)-k x*G
  have castZ (x) : (z x : ZMod G) = x := by simp [z]
  have inj : Function.Injective z := fun x y h => (castZ x).symm.trans ((congrArg (fun a : ℤ => (a:ZMod G)) h).trans (castZ y))
  have g : (0:ℝ) < G := by exact_mod_cast NeZero.pos G
  have arg (x) : (z x:ℝ)-c+(k x:ℝ)*G = x.val-c := by simp [z]; ring
  have far (x) (hx : x ∈ S) : W < |(z x:ℝ)-c| := by
    by_contra! h
    obtain ⟨lo,hi⟩ := abs_le.mp h
    exact hout x hx (mem_image.mpr ⟨z x,mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith),
      Int.le_floor.mpr (by linarith)⟩,castZ x⟩)
  have near (x) : |(z x:ℝ)-c| ≤ G/2 := by
    have h := mul_le_mul_of_nonneg_right (abs_sub_round (((x.val:ℝ)-c)/G)) g.le
    change |((x.val:ℝ)-c)/G-(k x:ℝ)| * G ≤ (1/2)*(G:ℝ) at h
    have he : (((x.val:ℝ)-c)/G-(k x:ℝ))*G = (z x:ℝ)-c := by rw [sub_mul,div_mul_cancel₀ _ g.ne']; linarith [arg x]
    rw [show |((x.val:ℝ)-c)/G-(k x:ℝ)| * G = |((((x.val:ℝ)-c)/G-(k x:ℝ))*G)| by rw [abs_mul,abs_of_pos g],he] at h
    linarith
  let f (y : ℤ) := 1/((y:ℝ)-c)^2
  let U := S.image z
  let V := U.filter (fun y : ℤ => c ≤ (y:ℝ))
  have right := inverse_square_side V c W hw (by
    intro y hy
    obtain ⟨hy,hcy⟩ := mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    simpa only [abs_of_nonneg (sub_nonneg.mpr hcy)] using (far x hx).le)
  have left := inverse_square_side ((U \ V).image Neg.neg) (-c) W hw (by
    intro y hy
    obtain ⟨y,hyS,rfl⟩ := mem_image.mp hy
    obtain ⟨hU,hV⟩ := mem_sdiff.mp hyS
    have neg : (y:ℝ) < c := lt_of_not_ge (fun h => hV (mem_filter.mpr ⟨hU,h⟩))
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hU
    have h := (far x hx).le
    rw [abs_of_neg (sub_neg.mpr neg)] at h
    push_cast
    linarith)
  rw [sum_image (fun _ _ _ _ h => neg_injective h)] at left
  have sym (y : ℤ) : 1/(((-y:ℤ):ℝ)- -c)^2 = f y := by dsimp [f]; push_cast; ring
  simp only [sym] at left
  have total : ∑ y ∈ U, f y ≤ 2/(W-1/2) := by
    rw [← sum_sdiff (filter_subset (fun y : ℤ => c ≤ (y:ℝ)) U) (f := f)]
    change ∑ y ∈ U \ V, f y + ∑ y ∈ V, f y ≤ _
    change ∑ y ∈ V, f y ≤ _ at right
    exact (add_le_add left right).trans_eq (by ring)
  have point (x) (hx : x ∈ S) : phaseKernel G (x.val-c) ≤ (Real.sin (Real.pi*c)^2/4)*f (z x) := by
    rw [← arg x,kernel_period (NeZero.pos G)]
    convert kernel_envelope (NeZero.pos G) (z x) c (by linarith [far x hx]) (near x) using 1
    simp only [f,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  refine (sum_le_sum point).trans ?_
  rw [← mul_sum,← sum_image inj.injOn]
  convert mul_le_mul_of_nonneg_left total (show 0 ≤ Real.sin (Real.pi*c)^2/4 by positivity) using 1
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

private theorem phase_numerators (r G : ℕ) (hr : 0 < r) :
    ∑ j ∈ range r, Real.sin (Real.pi*((j:ℝ)*G/r))^2 ≤ r/2 := by
  have h := congrArg Complex.re (sum_exp_int_div_eq hr (G:ℤ))
  have term (j : ℕ) :
      (Complex.exp (2*Real.pi*Complex.I*((((G:ℤ)*(j:ℤ)):ℤ):ℂ)/r)).re =
      1-2*Real.sin (Real.pi*((j:ℝ)*G/r))^2 := by
    rw [show 2*(Real.pi:ℂ)*Complex.I*((((G:ℤ)*(j:ℤ)):ℤ):ℂ)/r =
      ((2*(Real.pi*((j:ℝ)*G/r)):ℝ):ℂ)*Complex.I by push_cast; ring,Complex.exp_ofReal_mul_I_re,Real.cos_two_mul_eq_one_sub]
  simp only [Complex.re_sum,term,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum] at h
  split_ifs at h <;> simp only [Complex.natCast_re,Complex.zero_re] at h <;> linarith

/-- Mass outside the closed circular peak neighborhoods and their finite-grid cardinality. -/
theorem phaseKernel_tail_le (m r : ℕ) (hr : 0 < r) (W : ℝ) (hw : 1/2 < W) :
    (∑ x ∈ univ \ phasePeakSet m r W, shorOrderLaw m r x.val) ≤ 1/(4*(W-1/2)) ∧
    (phasePeakSet m r W).card ≤ min (2^m) (r*(⌊2*W⌋₊+1)) := by
  let S := univ \ phasePeakSet m r W
  constructor
  · simp_rw [shorOrderLaw_eq_avg_phaseKernel m r _ hr,← mul_sum]
    rw [sum_comm]
    have h (j : ℕ) (hj : j ∈ range r) := kernel_tail ((j:ℝ)*(2:ℝ)^m/r) W hw S
      (fun x hx ha => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,hj,ha⟩))
    have ht := sum_le_sum h
    rw [← sum_div] at ht
    have hnum := phase_numerators r (2^m) hr
    push_cast at hnum
    have bnd := ht.trans (div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 2*(W-1/2)))
    refine (mul_le_mul_of_nonneg_left bnd (show 0 ≤ 1/(r:ℝ) by positivity)).trans_eq ?_
    field_simp [show (r:ℝ) ≠ 0 by exact_mod_cast hr.ne']
    ring
  · refine le_min ((card_le_univ _).trans_eq (ZMod.card _)) (card_biUnion_le.trans ?_)
    simpa using sum_le_sum (s := range r) fun j _ =>
      arc_card (2^m) ((j:ℝ)*(2:ℝ)^m/r) W (by linarith)

private theorem above_half_of_event {m r : ℕ} (hr : 0 < r) (B tv : ℝ) (hB : 0 < B)
    (event : ∀ S : Finset (ZMod (2^m)), ∑ y ∈ S, shorOrderLaw m r y.val - S.card/B ≤ tv) :
    1-tv ≤ Real.sqrt (2*r/B) + 2*r/B := by
  let u := Real.sqrt (2*r/B)
  let W := 1/2 + 1/(2*u)
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have up : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hw : 1/2 < W := by dsimp [W]; linarith [show 0 < 1/(2*u) by positivity]
  have hu : u^2 = 2*r/B := Real.sq_sqrt (by positivity)
  let S := phasePeakSet m r W
  obtain ⟨tail,hc⟩ := phaseKernel_tail_le m r hr W hw
  have mass : ∑ y : ZMod (2^m), shorOrderLaw m r y.val = 1 := (sum_grid _ _).trans (law_mass ..)
  have split := sum_sdiff (subset_univ S) (f := fun y => shorOrderLaw m r y.val)
  rw [mass] at split
  have card : (S.card:ℝ) ≤ r*(2*W+1) := by
    have c : S.card ≤ r*(⌊2*W⌋₊+1) := hc.trans (min_le_right ..)
    refine (show (S.card:ℝ) ≤ r*((⌊2*W⌋₊:ℝ)+1) by exact_mod_cast c).trans ?_
    gcongr
    exact Nat.floor_le (by linarith)
  have ht : 1/(4*(W-1/2)) = u/2 := by dsimp [W]; field_simp; ring
  have hb : (r:ℝ)*(2*W+1)/B = 2*r/B+u/2 := by
    dsimp only [W]
    field_simp at hu ⊢
    nlinarith only [hu]
  rw [ht] at tail
  change ∑ x ∈ univ \ S, shorOrderLaw m r x.val ≤ _ at tail
  have c := div_le_div_of_nonneg_right card hB.le
  rw [hb] at c
  change _ ≤ u + _
  linarith only [tail,c,split,event S]

/-- Universal above-half converse for any deterministic readout, with an arbitrary
positive number of bins and no restriction on the register-to-order ratio. -/
theorem pushforward_tv_above_half {m r B : ℕ} (hr : 0 < r) [NeZero B]
    (f : Fin (2^m) → Fin B) :
    1 - pushforwardTV (fun x : Fin (2^m) => shorOrderLaw m r x.val) f ≤
      Real.sqrt (2*r/(B:ℝ)) + 2*r/B := by
  refine above_half_of_event (m := m) hr B _ (Nat.cast_pos.mpr (NeZero.pos _)) ?_
  intro S
  let emb : ZMod (2^m) ↪ Fin (2^m) := ⟨fun x => ⟨x.val,x.val_lt⟩,fun _ _ h => ZMod.val_injective _ (congrArg Fin.val h)⟩
  have h := tv_event (fun x : Fin (2^m) => shorOrderLaw m r x.val) (fun _ => law_nonneg ..)
    ((Fin.sum_univ_eq_sum_range _ _).trans (law_mass m r)) f (S.map emb)
  rw [Fintype.card_fin,card_map,sum_map] at h
  exact h

/-- Above half density the overlap with uniform decays for every coordinate mask. -/
theorem marginalTV_above_half {m r : ℕ} (hr : 0 < r) (F : Finset ℕ) :
    1 - marginalTV m (shorOrderLaw m r) F ≤
      Real.sqrt (2*r/(2:ℝ)^F.card) + 2*r/(2:ℝ)^F.card := by
  refine above_half_of_event (m := m) hr _ _ (by positivity) ?_
  intro S
  have h := tv_set_lower _ (law_nonneg m r) (law_mass m r) F (S.image ZMod.val)
    (fun _ hy => by obtain ⟨x,_,rfl⟩ := mem_image.mp hy; exact mem_range.mpr x.val_lt)
  simpa only [sum_image (ZMod.val_injective _).injOn,card_image_of_injective _ (ZMod.val_injective _)] using h

/-- For orders at most half the number of bins the endpoint constants are uniform. -/
theorem pushforward_half_order_lower {m r B : ℕ} (hr : 0 < r) [NeZero B] (h : 2*r ≤ B)
    (f : Fin (2^m) → Fin B) :
    let p := fun x : Fin (2^m) => shorOrderLaw m r x.val
    1/3 ≤ pushforwardChiSq p f ∧ 2/9 ≤ pushforwardTV p f := by
  obtain ⟨a,b⟩ := pushforward_endpoint_chiSq_and_tv_lower hr f
  have hh : 2*(r:ℝ) ≤ B := by exact_mod_cast h
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have bp : (0:ℝ) < B := by exact_mod_cast NeZero.pos B
  have ha : (4:ℝ)/3 ≤ 2*B/(3*(r:ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hh])
  have hb : (r:ℝ)/B ≤ 1/2 := (div_le_iff₀ bp).mpr (by linarith only [hh])
  exact ⟨by linarith only [ha,a],by linarith only [hb,b]⟩

open private readout_pi_lt_four from ShorResearch.ReadoutLowerBounds

private theorem middle_sine {v : ℝ} (hl : 1/4 ≤ v) (hh : v ≤ 3/4) :
    1/2 ≤ |Real.sin (Real.pi*v)| := by
  have chord (t : ℝ) (ht : 1/4 ≤ t) (ht' : t ≤ 1/2) : 1/2 ≤ Real.sin (Real.pi*t) := by
    have h := Real.mul_le_sin (x := Real.pi*t) (by positivity)
      (by linarith only [mul_le_mul_of_nonneg_left ht' Real.pi_pos.le])
    rw [show 2/Real.pi*(Real.pi*t) = 2*t by field_simp] at h
    linarith
  refine le_trans ?_ (le_abs_self _)
  rcases le_or_gt v (1/2) with h | h
  · exact chord v hl h
  · rw [← Real.sin_pi_sub,← mul_one_sub]
    exact chord _ (by linarith) (by linarith)

private theorem bin_heavy {b r j x : ℕ} (hr : 0 < r) (u R : ℝ)
    (hu : u = (x:ℝ) - j*(2:ℝ)^b/r) (hR : |u| ≤ R)
    (hs : 1/2 ≤ |Real.sin (Real.pi*(j*(2:ℝ)^b/r))|) (hRad : 64*R^2 = (2:ℝ)^b/r) :
    1/(2:ℝ)^b ≤ shorOrderLaw b r x := by
  let B := 2^b
  let D := ‖dirichletSum B (u/B)‖
  have bp : (0:ℝ) < B := by dsimp [B]; positivity
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have Bcast : (B:ℝ) = 2^b := by simp [B]
  have he := kernel_sine (G := B) (by dsimp [B]; positivity) u
  have hsin : |Real.sin (Real.pi*u)| = |Real.sin (Real.pi*(j*(2:ℝ)^b/r))| := by
    rw [hu]; exact integer_sine x _
  rw [← hsin,← he] at hs
  have hch : |Real.sin (Real.pi*(u/B))| ≤ 4*R/B := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul,abs_div,abs_of_pos Real.pi_pos,abs_of_pos bp,← mul_div_assoc]
    gcongr
    exact readout_pi_lt_four.le
  have h : 1/2 ≤ (D/B)*(4*R) := by
    convert hs.trans (mul_le_mul_of_nonneg_left hch (norm_nonneg _)) using 1
    ring
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h 2
  have harg : u/B = (x:ℝ)/B-(j:ℝ)/r := by rw [hu,← Bcast]; field_simp
  have hit := single_peak (Q := B) hr j x
  rw [← harg] at hit
  change (D/(B:ℝ))^2 ≤ (r:ℝ)*shorOrderLaw b r x at hit
  rw [mul_pow] at sq
  have h₁ : 1 ≤ (D/(B:ℝ))^2*(64*R^2) := by linarith only [sq]
  rw [hRad,← Bcast,← mul_div_assoc,le_div_iff₀ rp] at h₁
  rw [← Bcast,div_le_iff₀ bp]
  have h₂ := mul_le_mul_of_nonneg_right hit bp.le
  exact le_of_mul_le_mul_left (a := (r:ℝ)) (by nlinarith only [h₁,h₂]) rp

private theorem identity_overlap {b r : ℕ} :
    1 - pushforwardTV (fun x : Fin (2^b) => shorOrderLaw b r x.val) id =
      ∑ x ∈ range (2^b), min (shorOrderLaw b r x) (1/(2:ℝ)^b) := by
  let p := shorOrderLaw b r
  have pair (x : ℕ) : 2*min (p x) (1/(2:ℝ)^b) =
      p x + 1/(2:ℝ)^b - |p x-1/(2:ℝ)^b| := by
    by_cases h : p x ≤ 1/(2:ℝ)^b
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right (le_of_not_ge h),abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  have h := sum_congr (s₁ := range (2^b)) rfl fun x _ => pair x
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_one_div_cancel (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))] at h
  unfold pushforwardTV
  simp only [pushforwardLaw,id_eq,sum_ite_eq',mem_univ,ite_true,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun x => |p x - ((2:ℝ)^b)⁻¹|)]
  simp only [one_div] at h ⊢
  have hm : ∑ x ∈ range (2^b), p x = 1 := law_mass b r
  change _ = ∑ x ∈ range (2^b), min (p x) _
  linarith

/-- On a dyadic bottom register the overlap with uniform is at least one twenty-fourth
of the square root of the order-to-grid ratio for odd orders and grid ratio at least 64. -/
theorem lowBits_tv_above_half_sharp {b r : ℕ} (ho : Odd r) (hr : 3 ≤ r) (hB : 64*r ≤ 2^b) :
    (1/24:ℝ)*Real.sqrt (r/(2:ℝ)^b) ≤
      1-pushforwardTV (fun x : Fin (2^b) => shorOrderLaw b r x.val) id := by
  let B := 2^b
  let D := (B:ℝ)/r
  let R := Real.sqrt D / 8
  let L := ⌈R⌉₊
  let T := Icc ((r+3)/4) (3*r/4)
  let : NeZero r := ⟨ho.pos.ne'⟩
  let U := ZMod.unitOfCoprime B (ho.coprime_two_left.pow_left b)
  let j (t : ℕ) := ((↑(U⁻¹):ZMod r)*(t:ZMod r)).val
  let c (t : ℕ) := (j t:ℝ)*D
  let X (p : ℕ × ℕ) := ⌊c p.1⌋₊ + p.2
  let S := (T ×ˢ range L).image X
  have rp : (0:ℝ) < r := by exact_mod_cast ho.pos
  have bp : (0:ℝ) < B := by dsimp [B]; positivity
  have bc : (B:ℝ) = 2^b := by simp [B]
  have hd : 64 ≤ D := (le_div_iff₀ rp).mpr (by exact_mod_cast hB)
  have hd₀ : 0 ≤ D := by linarith only [hd]
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hd₀
  have hR : 1 ≤ R := by dsimp [R]; nlinarith only [hd,hs,Real.sqrt_nonneg D]
  have sep : 2*R < D := by dsimp [R]; linarith only [hd,hs,sq_nonneg (Real.sqrt D-1)]
  have hR₂ : 64*R^2 = (2:ℝ)^b/r := by dsimp [R]; rw [← bc]; change _ = D; nlinarith only [hs]
  have jr (t) : j t < r := ZMod.val_lt _
  have key (t) : (B:ZMod r)*(j t:ℕ) = t := by
    change (U:ZMod r)*(((↑(U⁻¹):ZMod r)*(t:ZMod r)).val:ℕ) = t
    rw [ZMod.natCast_zmod_val,← mul_assoc,Units.mul_inv,one_mul]
  have tlt {t : ℕ} (ht : t ∈ T) : t < r := by obtain ⟨_,h⟩ := mem_Icc.mp ht; omega
  have c₀ (t) : 0 ≤ c t := mul_nonneg (Nat.cast_nonneg _) hd₀
  have near {p} (hp : p ∈ T ×ˢ range L) : |(X p:ℝ)-c p.1| ≤ R := by
    have hl := (Nat.lt_ceil.mp (mem_range.mp (mem_product.mp hp).2))
    have lo := Nat.lt_floor_add_one (c p.1)
    have hi := Nat.floor_le (c₀ p.1)
    rw [abs_le]
    dsimp only [X]
    push_cast
    constructor <;> linarith only [lo,hi,hl,hR,Nat.cast_nonneg (α := ℝ) p.2]
  have small : S ⊆ range B := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hj : (j p.1:ℝ)+1 ≤ r := by exact_mod_cast jr p.1
    have h := mul_le_mul_of_nonneg_right hj hd₀
    have rd : (r:ℝ)*D = B := by dsimp [D]; field_simp
    have ub := (abs_le.mp (near hp)).2
    change (X p:ℝ)-(j p.1:ℝ)*D ≤ R at ub
    exact mem_range.mpr (by exact_mod_cast (show (X p:ℝ) < B by nlinarith only [ub,h,rd,sep,hR]))
  have inj : Set.InjOn X (↑(T ×ˢ range L) : Set (ℕ × ℕ)) := by
    intro p hp q hq eq
    have h₁ := abs_le.mp (near hp)
    have h₂ := abs_le.mp (near hq)
    rw [eq] at h₁
    have ord (a b : ℕ) (h : a < b) : (a:ℝ)*D+D ≤ (b:ℝ)*D := by
      have h' : (a:ℝ)+1 ≤ b := by exact_mod_cast h
      linarith only [mul_le_mul_of_nonneg_right h' hd₀]
    have je : j p.1 = j q.1 := by
      dsimp only [c] at h₁ h₂
      rcases lt_trichotomy (j p.1) (j q.1) with h | h | h
      · linarith only [ord _ _ h,h₁.1,h₁.2,h₂.1,h₂.2,sep]
      · exact h
      · linarith only [ord _ _ h,h₁.1,h₁.2,h₂.1,h₂.2,sep]
    have te : p.1 = q.1 := by
      have he := (key p.1).symm.trans ((congrArg (fun n : ℕ => (B:ZMod r)*n) je).trans (key q.1))
      simpa only [ZMod.val_natCast_of_lt (tlt (mem_product.mp hp).1),
        ZMod.val_natCast_of_lt (tlt (mem_product.mp hq).1)] using congrArg ZMod.val he
    exact Prod.ext te (by change ⌊c p.1⌋₊+p.2 = ⌊c q.1⌋₊+q.2 at eq; rw [te] at eq; omega)
  have heavy {x} (hx : x ∈ S) : 1/(2:ℝ)^b ≤ shorOrderLaw b r x := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    let t := p.1
    have ht : t ∈ T := (mem_product.mp hp).1
    have rem : (B*j t)%r = t := by
      have he : ((B*j t:ℕ):ZMod r) = t := by push_cast; exact key t
      simpa only [ZMod.val_natCast,ZMod.val_natCast_of_lt (tlt ht)] using congrArg ZMod.val he
    let q := B*j t/r
    have split := Nat.mod_add_div (B*j t) r
    rw [rem] at split
    have e : (t:ℝ)+r*q = B*j t := by exact_mod_cast split
    have ct : c t = (j t:ℝ)*(2:ℝ)^b/r := by dsimp [c,D]; rw [bc]; ring
    have cf : c t = (t:ℝ)/r+q := by rw [ct,← bc]; field_simp; linarith only [e]
    have ht₁ := mem_Icc.mp ht
    have lo : r ≤ 4*t := by omega
    have hi : 4*t ≤ 3*r := by omega
    have mid := middle_sine (v := (t:ℝ)/r)
      ((le_div_iff₀ rp).mpr (by linarith only [show (r:ℝ) ≤ 4*t by exact_mod_cast lo]))
      ((div_le_iff₀ rp).mpr (by linarith only [show 4*(t:ℝ) ≤ 3*r by exact_mod_cast hi]))
    apply bin_heavy (j := j t) ho.pos ((X p:ℝ)-c t) R (by rw [ct]) (near hp) _ hR₂
    rw [← ct,cf,mul_add,mul_comm Real.pi (q:ℝ),Real.sin_add_nat_mul_pi,abs_mul,abs_pow]
    simpa using mid
  have Tcard : r ≤ 3*T.card := by
    obtain ⟨a,ha⟩ := ho
    dsimp [T]
    rw [Nat.card_Icc]
    omega
  have enough : (r:ℝ)/3*R ≤ S.card := by
    rw [show S.card=T.card*L by dsimp [S]; rw [card_image_of_injOn inj,card_product,card_range],Nat.cast_mul]
    exact mul_le_mul ((div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : r ≤ T.card*3)))
      (Nat.le_ceil R) (by linarith) (Nat.cast_nonneg _)
  rw [identity_overlap]
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun x => min (shorOrderLaw b r x) (1/(2:ℝ)^b))
    small (fun x _ _ => le_min (law_nonneg ..) (by positivity))
  have vals := sum_congr (s₁ := S) rfl fun x hx => min_eq_right (heavy hx)
  rw [vals,sum_const,nsmul_eq_mul] at hsum
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right enough (show 0 ≤ 1/(2:ℝ)^b by positivity)).trans hsum)
  rw [← bc,show (r:ℝ)/B = D⁻¹ by dsimp [D]; rw [inv_div],Real.sqrt_inv]
  have hp : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by linarith)
  dsimp only [R]
  field_simp
  have he : D*r = (B:ℝ) := div_mul_cancel₀ _ rp.ne'
  linarith only [congrArg (fun a : ℝ => a*r) hs,he]

/-- Away from the removable poles, the geometric-sum kernel is the squared sine quotient. -/
theorem phaseKernel_eq_sine_quotient {G : ℕ} (hG : 0 < G) (u : ℝ)
    (hs : Real.sin (Real.pi*(u/G)) ≠ 0) :
    phaseKernel G u = Real.sin (Real.pi*u)^2 / ((G:ℝ)^2*Real.sin (Real.pi*(u/G))^2) := by
  have h := congrArg (fun t : ℝ => t^2) (kernel_sine hG u)
  simp only [mul_pow,sq_abs] at h
  unfold phaseKernel
  rw [div_pow,div_eq_div_iff (by positivity) (mul_ne_zero (by positivity) (pow_ne_zero _ hs))]
  linear_combination (G:ℝ)^2*h

/-- For primitive lattice coordinates, the only nonzero vectors at most as short as
the planted vector are that vector and its negative. -/
theorem bottomLattice_shortest_eq_or_neg {B y r h s t : ℤ} (hc : Int.gcd r h = 1)
    (hs : (s,t) ∈ bottomLattice B y) (hn : (s,t) ≠ (0,0)) :
    let e := r*y-B*h
    r^2+e^2 < B → s^2+t^2 ≤ r^2+e^2 → (s,t) = (r,e) ∨ (s,t) = (-r,-e) := by
  intro e hB hlen
  have det : r*t = s*e := by
    by_contra hne
    exact hlen.not_gt (bottomLattice_primitive_shortest (r := r) (e := e) ⟨h,rfl⟩ hs hB hne)
  obtain ⟨k,hk⟩ := hs
  change t = s*y-B*k at hk
  have bp : 0 < B := lt_of_le_of_lt (add_nonneg (sq_nonneg r) (sq_nonneg e)) hB
  have eq : r*k = s*h := by
    apply mul_left_cancel₀ bp.ne'
    dsimp [e] at det
    rw [hk] at det
    linarith only [det]
  have bez := Int.gcd_eq_gcd_ab r h
  rw [hc] at bez
  let c := s*r.gcdA h + k*r.gcdB h
  have h₁ : s = c*r := by
    dsimp [c]
    linear_combination s*bez + r.gcdB h * (eq.symm)
  have h₂ : k = c*h := by
    dsimp [c]
    linear_combination k*bez + r.gcdA h * eq
  have ht : t = c*e := by
    calc
      _ = s*y-B*k := hk
      _ = (c*r)*y-B*(c*h) := by conv_lhs => rw [h₁,h₂]
      _ = _ := by dsimp only [e]; ring
  have nz : c ≠ 0 := by intro hz; exact hn (Prod.ext (by simpa [hz] using h₁) (by simpa [hz] using ht))
  have len : 0 < r^2+e^2 := by
    by_contra! hle
    obtain ⟨hr,he⟩ := sq_add_sq_eq_zero.mp (hle.antisymm (add_nonneg (sq_nonneg r) (sq_nonneg e)))
    exact hn (Prod.ext (by simpa [hr] using h₁) (by simpa [he] using ht))
  have bound : c^2 ≤ 1 := by
    apply le_of_mul_le_mul_right (a := r^2+e^2) _ len
    calc
      _ = s^2+t^2 := by
        conv_rhs => rw [h₁,ht]
        ring
      _ ≤ _ := by simpa using hlen
  have unit := sq_eq_one_iff.mp (bound.antisymm ((one_le_sq_iff_one_le_abs c).mpr (Int.one_le_abs nz)))
  rcases unit with h | h
  · exact Or.inl (Prod.ext (by simpa [h] using h₁) (by simpa [h] using ht))
  · exact Or.inr (Prod.ext (by simpa [h] using h₁) (by simpa [h] using ht))

end ShorResearch.AboveHalfAndLinearReadout

#print axioms ShorResearch.AboveHalfAndLinearReadout.shorFourierCoeff_scale_twoPow
#print axioms ShorResearch.AboveHalfAndLinearReadout.shorOrderLaw_top_uniform
#print axioms ShorResearch.AboveHalfAndLinearReadout.lowBits_orderLaw_eq
#print axioms ShorResearch.AboveHalfAndLinearReadout.oddOrderLaw_lowBits
#print axioms ShorResearch.AboveHalfAndLinearReadout.bottomLattice_primitive_shortest
#print axioms ShorResearch.AboveHalfAndLinearReadout.bottomBit_collision_counterexample_1024
#print axioms ShorResearch.AboveHalfAndLinearReadout.pushforward_endpoint_chiSq_and_tv_lower
#print axioms ShorResearch.AboveHalfAndLinearReadout.phaseKernel_zero
#print axioms ShorResearch.AboveHalfAndLinearReadout.shorOrderLaw_eq_avg_phaseKernel
#print axioms ShorResearch.AboveHalfAndLinearReadout.linearChiSq_eq_sum_walshBias_sq
#print axioms ShorResearch.AboveHalfAndLinearReadout.dithered_linearSubspace_chiSq_eq_diagonal
#print axioms ShorResearch.AboveHalfAndLinearReadout.dithered_linearSubspace_half_density_mean_chiSq
#print axioms ShorResearch.AboveHalfAndLinearReadout.oddWindow_halfDensity_tv_positivePeakExcess
#print axioms ShorResearch.AboveHalfAndLinearReadout.phaseKernel_tail_le
#print axioms ShorResearch.AboveHalfAndLinearReadout.pushforward_tv_above_half
#print axioms ShorResearch.AboveHalfAndLinearReadout.marginalTV_above_half
#print axioms ShorResearch.AboveHalfAndLinearReadout.pushforward_half_order_lower
#print axioms ShorResearch.AboveHalfAndLinearReadout.lowBits_tv_above_half_sharp
#print axioms ShorResearch.AboveHalfAndLinearReadout.phaseKernel_eq_sine_quotient
#print axioms ShorResearch.AboveHalfAndLinearReadout.bottomLattice_shortest_eq_or_neg
