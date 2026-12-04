import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import ShorResearch.ResolventPolarization

namespace ShorResearch.FrobeniusTrinomial

open AddMonoidAlgebra Finset

/-!
Formalization of the Frobenius trinomial and antiderivative order encodings
from `first_coefficient_order.py`, `additive_orbit.py`, `rough_factored_bases.py`,
and `arc_coefficients.py`.

We work directly in the cyclic quotient algebra `K[X] / (X^N - 1)`, represented
as `AddMonoidAlgebra K (ZMod N)`. When `K` has characteristic `p` and `Q = p^m`
fixes `K`, raising to the `Q`-th power permutes monomial exponents by
multiplication by `Q` in `ZMod N`. Restricting to the orbit of `1` connects
`Y - t • Y^Q = X` and `(I - tF)^2 Z = X` directly to `TwistedCycleInverse`
and `ResolventPolarization`.
-/

/-- The cyclic polynomial ring `K[X] / (X^N - 1)`. -/
abbrev CyclicPoly (K : Type*) [Semiring K] (N : ℕ) := AddMonoidAlgebra K (ZMod N)

/-- The generator `X` in `K[X] / (X^N - 1)`. -/
noncomputable def cyclicX (K : Type*) [Semiring K] (N : ℕ) : CyclicPoly K N :=
  AddMonoidAlgebra.single (1 : ZMod N) (1 : K)

theorem cyclicX_pow (K : Type*) [Semiring K] (N k : ℕ) :
    cyclicX K N ^ k = AddMonoidAlgebra.single (k : ZMod N) (1 : K) := by
  simp [cyclicX, AddMonoidAlgebra.single_pow]

theorem cyclicX_pow_N (K : Type*) [Semiring K] (N : ℕ) :
    cyclicX K N ^ N = 1 := by
  rw [cyclicX_pow, ZMod.natCast_self]
  rfl

private theorem cyclicPoly_charP (K : Type*) [CommSemiring K] (N p : ℕ) [CharP K p] :
    CharP (CyclicPoly K N) p := by
  have hinj : Function.Injective (AddMonoidAlgebra.singleZeroRingHom (R := K) (M := ZMod N)) := by
    intro a b h
    have h0 := congrArg (fun f : CyclicPoly K N => f.coeff 0) h
    simpa [AddMonoidAlgebra.singleZeroRingHom] using h0
  exact charP_of_injective_ringHom hinj p

private theorem cyclicPoly_sum_single {K : Type*} [Semiring K] {N : ℕ} [NeZero N]
    (Y : CyclicPoly K N) :
    Y = ∑ a : ZMod N, AddMonoidAlgebra.single a (Y.coeff a) := by
  ext b
  simp [AddMonoidAlgebra.coeff_sum]

/-- Over a field `K` of characteristic `p` fixed by `c ↦ c ^ (p ^ m)`, the
`(p ^ m)`-th power in `K[X] / (X^N - 1)` shifts coefficients along the
multiplicative orbit of `g = p ^ m` in `(ZMod N)ˣ`. -/
theorem frobenius_pow_coeff {K : Type*} [Field K] {N p m : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p]
    (hQ : ∀ c : K, c ^ (p ^ m) = c)
    (g : (ZMod N)ˣ) (hg : (g : ZMod N) = ((p ^ m : ℕ) : ZMod N))
    (Y : CyclicPoly K N) (b : ZMod N) :
    (Y ^ (p ^ m)).coeff b = Y.coeff ((g⁻¹ : (ZMod N)ˣ) * b) := by
  let _ : CharP (CyclicPoly K N) p := cyclicPoly_charP K N p
  have _ : ExpChar (CyclicPoly K N) p := ExpChar.prime Fact.out
  have hpow : Y ^ (p ^ m) =
      ∑ a : ZMod N, AddMonoidAlgebra.single ((g : ZMod N) * a) (Y.coeff a) := by
    conv_lhs => rw [cyclicPoly_sum_single Y]
    change iterateFrobenius (CyclicPoly K N) p m
        (∑ a : ZMod N, AddMonoidAlgebra.single a (Y.coeff a)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [iterateFrobenius_def, AddMonoidAlgebra.single_pow, hQ, nsmul_eq_mul, ← hg]
  rw [hpow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm (a : ZMod N) :
      (AddMonoidAlgebra.single ((g : ZMod N) * a) (Y.coeff a)).coeff b =
        if a = (g⁻¹ : (ZMod N)ˣ) * b then Y.coeff a else 0 := by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : (g : ZMod N) * a = b
    · have ha : a = (g⁻¹ : (ZMod N)ˣ) * b := by
        rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
      simp [ha]
    · have ha : a ≠ (g⁻¹ : (ZMod N)ˣ) * b := by
        intro heq
        apply h
        rw [heq, ← mul_assoc, Units.mul_inv, one_mul]
      simp [h, ha]
  simp_rw [hterm]
  simp

/-- Restrict a cyclic polynomial to the orbit `1, g, g², ..., gⁿ` of `1`. -/
def orbitRestrict {K : Type*} [Semiring K] {N : ℕ} (g : (ZMod N)ˣ) (n : ℕ)
    (Y : CyclicPoly K N) : Fin (n + 1) → K :=
  fun i => Y.coeff ((g : ZMod N) ^ i.val)

theorem orbitRestrict_trinomial {K : Type*} [Field K] {N p m n : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (hQ : ∀ c : K, c ^ (p ^ m) = c)
    (g : (ZMod N)ˣ) (hg : (g : ZMod N) = ((p ^ m : ℕ) : ZMod N))
    (hr : orderOf g = n + 1) (t : K) (Y : CyclicPoly K N) :
    orbitRestrict g n (Y - t • Y ^ (p ^ m)) =
      TwistedCycle.difference t (orbitRestrict g n Y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [orbitRestrict, TwistedCycle.difference, Fin.cases_zero, Fin.val_zero,
      Fin.val_last, pow_zero, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [frobenius_pow_coeff hQ g hg Y 1, mul_one]
    have hinv : (g⁻¹ : (ZMod N)ˣ) = g ^ n := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', ← hr, pow_orderOf_eq_one]
    rw [hinv, Units.val_pow_eq_pow_val]
  · simp only [orbitRestrict, TwistedCycle.difference, Fin.cases_succ, Fin.val_succ,
      Fin.val_castSucc, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [frobenius_pow_coeff hQ g hg Y ((g : ZMod N) ^ (j.val + 1))]
    have hstep : (g⁻¹ : (ZMod N)ˣ) * (g : ZMod N) ^ (j.val + 1) = (g : ZMod N) ^ j.val := by
      rw [pow_succ', ← mul_assoc, Units.inv_mul, one_mul]
    rw [hstep]

theorem orbitRestrict_cyclicX {K : Type*} [Field K] {N n : ℕ}
    (g : (ZMod N)ˣ) (hr : orderOf g = n + 1) :
    orbitRestrict g n (cyclicX K N) = TwistedCycle.delta n := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [orbitRestrict, cyclicX, TwistedCycle.delta]
  · simp only [orbitRestrict, cyclicX, TwistedCycle.delta, Fin.cases_succ,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hne : (1 : ZMod N) ≠ (g : ZMod N) ^ (j.val + 1) := by
      intro heq
      have hpow : g ^ (j.val + 1) = 1 := Units.ext (by simpa using heq.symm)
      have hdvd : orderOf g ∣ j.val + 1 := orderOf_dvd_of_pow_eq_one hpow
      have hpos : 0 < j.val + 1 := Nat.succ_pos j.val
      have hle := Nat.le_of_dvd hpos hdvd
      have hlt := j.isLt
      omega
    simp [Fin.val_succ, hne]

/-- The Frobenius trinomial operator `Y ↦ Y - t • Y ^ Q` is injective on all
of `K[X] / (X^N - 1)` whenever `t ^ orderOf g ≠ 1`. -/
theorem trinomial_injective {K : Type*} [Field K] {N p m : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (hQ : ∀ c : K, c ^ (p ^ m) = c)
    (g : (ZMod N)ˣ) (hg : (g : ZMod N) = ((p ^ m : ℕ) : ZMod N))
    {t : K} (ht : t ^ orderOf g ≠ 1) :
    Function.Injective (fun Y : CyclicPoly K N => Y - t • Y ^ (p ^ m)) := by
  intro Y₁ Y₂ heq
  let D := Y₁ - Y₂
  have hD : ∀ b : ZMod N, D.coeff b = t * D.coeff ((g⁻¹ : (ZMod N)ˣ) * b) := by
    intro b
    have h := congrArg (fun f : CyclicPoly K N => f.coeff b) heq
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      frobenius_pow_coeff hQ g hg] at h
    dsimp only [D]
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    linear_combination h
  have hiter : ∀ k : ℕ, ∀ b : ZMod N,
      D.coeff b = t ^ k * D.coeff (((g⁻¹ : (ZMod N)ˣ) ^ k : (ZMod N)ˣ) * b) := by
    intro k
    induction k with
    | zero => intro b; simp
    | succ k ih =>
      intro b
      rw [ih b, hD, pow_succ, mul_assoc]
      congr 2
      rw [pow_succ', Units.val_mul, mul_assoc]
  ext b
  have hcyc := hiter (orderOf g) b
  have hinv_ord : (g⁻¹ : (ZMod N)ˣ) ^ orderOf g = 1 := by
    rw [inv_pow, pow_orderOf_eq_one, inv_one]
  rw [hinv_ord, Units.val_one, one_mul] at hcyc
  have hzero : (1 - t ^ orderOf g) * D.coeff b = 0 := by linear_combination hcyc
  have hDb : D.coeff b = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ht.symm)
  exact sub_eq_zero.mp (by simpa [D] using hDb)

/-- Explicit solution of `Y - t • Y ^ Q = X` supported on the orbit of `1`. -/
noncomputable def trinomialSolution {K : Type*} [Field K] {N : ℕ}
    (g : (ZMod N)ˣ) (t : K) : CyclicPoly K N :=
  ∑ i ∈ Finset.range (orderOf g),
    AddMonoidAlgebra.single ((g : ZMod N) ^ i) (t ^ i / (1 - t ^ orderOf g))

theorem trinomialSolution_eq {K : Type*} [Field K] {N p m : ℕ}
    [Fact p.Prime] [CharP K p] (hQ : ∀ c : K, c ^ (p ^ m) = c)
    (g : (ZMod N)ˣ) (hg : (g : ZMod N) = ((p ^ m : ℕ) : ZMod N))
    {t : K} (ht : t ^ orderOf g ≠ 1) :
    trinomialSolution g t - t • trinomialSolution g t ^ (p ^ m) = cyclicX K N := by
  have hord_pos : 0 < orderOf g := orderOf_pos g
  let _ : CharP (CyclicPoly K N) p := cyclicPoly_charP K N p
  have _ : ExpChar (CyclicPoly K N) p := ExpChar.prime Fact.out
  have hpow : trinomialSolution g t ^ (p ^ m) =
      ∑ i ∈ Finset.range (orderOf g),
        AddMonoidAlgebra.single ((g : ZMod N) ^ (i + 1)) (t ^ i / (1 - t ^ orderOf g)) := by
    unfold trinomialSolution
    change iterateFrobenius (CyclicPoly K N) p m _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [iterateFrobenius_def, AddMonoidAlgebra.single_pow, hQ, nsmul_eq_mul, ← hg, pow_succ']
  have hsmul : t • trinomialSolution g t ^ (p ^ m) =
      ∑ i ∈ Finset.range (orderOf g),
        AddMonoidAlgebra.single ((g : ZMod N) ^ (i + 1)) (t ^ (i + 1) / (1 - t ^ orderOf g)) := by
    rw [hpow, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, ← mul_div_assoc, ← pow_succ']
  rw [hsmul]
  unfold trinomialSolution
  obtain ⟨n, hn⟩ : ∃ n, orderOf g = n + 1 := ⟨orderOf g - 1, by omega⟩
  rw [hn, Finset.sum_range_succ', Finset.sum_range_succ]
  have hwrap : (g : ZMod N) ^ (n + 1) = 1 := by
    rw [← hn, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  rw [pow_zero, pow_zero, hwrap, ← hn]
  have hcancel :
      (∑ k ∈ Finset.range n,
          AddMonoidAlgebra.single ((g : ZMod N) ^ (k + 1))
            (t ^ (k + 1) / (1 - t ^ orderOf g)) +
        AddMonoidAlgebra.single (1 : ZMod N) (1 / (1 - t ^ orderOf g))) -
      (∑ x ∈ Finset.range n,
          AddMonoidAlgebra.single ((g : ZMod N) ^ (x + 1))
            (t ^ (x + 1) / (1 - t ^ orderOf g)) +
        AddMonoidAlgebra.single (1 : ZMod N) (t ^ orderOf g / (1 - t ^ orderOf g))) =
      AddMonoidAlgebra.single (1 : ZMod N) (1 / (1 - t ^ orderOf g)) -
      AddMonoidAlgebra.single (1 : ZMod N) (t ^ orderOf g / (1 - t ^ orderOf g)) := by
    abel
  rw [hcancel]
  ext b
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, cyclicX,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · rw [← sub_div, div_self (sub_ne_zero.mpr ht.symm)]
  · simp

/-- Main first-coefficient theorem (`first_coefficient_order.py` / `README.md`):
for `Y - t • Y ^ Q = X` in `K[X] / (X^N - 1)` with `t ^ r ≠ 1` (`r = ord_N(Q)`),
there is a unique solution `Y`, and its coefficient of `X` is `1 / (1 - t ^ r)`. -/
theorem trinomial_first_coeff {K : Type*} [Field K] {N p m : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (hQ : ∀ c : K, c ^ (p ^ m) = c)
    (g : (ZMod N)ˣ) (hg : (g : ZMod N) = ((p ^ m : ℕ) : ZMod N))
    {t : K} (ht : t ^ orderOf g ≠ 1) :
    (∃! Y : CyclicPoly K N, Y - t • Y ^ (p ^ m) = cyclicX K N) ∧
      ∀ Y : CyclicPoly K N, Y - t • Y ^ (p ^ m) = cyclicX K N →
        Y.coeff 1 = 1 / (1 - t ^ orderOf g) := by
  have hex : ∃! Y : CyclicPoly K N, Y - t • Y ^ (p ^ m) = cyclicX K N :=
    ⟨trinomialSolution g t, trinomialSolution_eq hQ g hg ht,
      fun Y hY => trinomial_injective hQ g hg ht (hY.trans (trinomialSolution_eq hQ g hg ht).symm)⟩
  refine ⟨hex, ?_⟩
  intro Y hY
  have hr_pos := orderOf_pos g
  obtain ⟨n, hr⟩ : ∃ n, orderOf g = n + 1 := ⟨orderOf g - 1, by omega⟩
  have hdiff : TwistedCycle.difference t (orbitRestrict g n Y) = TwistedCycle.delta n := by
    rw [← orbitRestrict_trinomial hQ g hg hr t Y, hY, orbitRestrict_cyclicX g hr]
  have ht' : t ^ (n + 1) ≠ 1 := by rwa [← hr]
  have h0 := (TwistedCycle.first_inverse_delta t n ht').2 (orbitRestrict g n Y) hdiff
  simpa [orbitRestrict, hr] using h0

/-- Squared trinomial return coefficient (`rough_factored_bases.py`):
if `Z` solves `(I - tF)² Z = X` in `K[X] / (X^N - 1)` with `t ^ r ≠ 1`,
then `Z.coeff 1 = (1 + (r - 1) * t ^ r) / (1 - t ^ r)²`. -/
theorem trinomial_square_first_coeff {K : Type*} [Field K] {N p m : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (hQ : ∀ c : K, c ^ (p ^ m) = c)
    (g : (ZMod N)ˣ) (hg : (g : ZMod N) = ((p ^ m : ℕ) : ZMod N))
    {t : K} (ht : t ^ orderOf g ≠ 1)
    (Z : CyclicPoly K N)
    (hZ : (Z - t • Z ^ (p ^ m)) - t • (Z - t • Z ^ (p ^ m)) ^ (p ^ m) = cyclicX K N) :
    Z.coeff 1 = (1 + ((orderOf g : K) - 1) * t ^ orderOf g) / (1 - t ^ orderOf g) ^ 2 := by
  have hr_pos := orderOf_pos g
  obtain ⟨n, hr⟩ : ∃ n, orderOf g = n + 1 := ⟨orderOf g - 1, by omega⟩
  have hdiff :
      TwistedCycle.difference t (TwistedCycle.difference t (orbitRestrict g n Z)) =
        TwistedCycle.delta n := by
    rw [← orbitRestrict_trinomial hQ g hg hr t Z,
      ← orbitRestrict_trinomial hQ g hg hr t (Z - t • Z ^ (p ^ m)),
      hZ, orbitRestrict_cyclicX g hr]
  have ht' : t ^ (n + 1) ≠ 1 := by rwa [← hr]
  have h0 := (TwistedCycle.twice_inverse_delta t n ht').2 (orbitRestrict g n Z) hdiff
  simpa [orbitRestrict, hr, Nat.cast_add, Nat.cast_one] using h0

/-- End-to-end squared trinomial polarization theorem (`rough_factored_bases.py`):
with `t ^ (p + 1) = 1`, `Z.coeff 1` and its Frobenius conjugate `(Z.coeff 1) ^ p`
recover `ord_N(Q)` in `K`. -/
theorem recover_order_from_trinomial_square {K : Type*} [Field K] {N p m : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (hQ : ∀ c : K, c ^ (p ^ m) = c)
    (g : (ZMod N)ˣ) (hg : (g : ZMod N) = ((p ^ m : ℕ) : ZMod N))
    {t : K} (hnorm : t ^ (p + 1) = 1) (ht0 : t ^ orderOf g ≠ 0) (ht1 : t ^ orderOf g ≠ 1)
    (h₂ : (2 : K) ≠ 0) (Z : CyclicPoly K N)
    (hZ : (Z - t • Z ^ (p ^ m)) - t • (Z - t • Z ^ (p ^ m)) ^ (p ^ m) = cyclicX K N) :
    let v := Z.coeff 1
    let u := (v - v ^ p + 1) / 2
    (v - u) / (u ^ 2 - u) = (orderOf g : K) := by
  have _ : ExpChar K p := ExpChar.prime Fact.out
  have hr_pos := orderOf_pos g
  obtain ⟨n, hr⟩ : ∃ n, orderOf g = n + 1 := ⟨orderOf g - 1, by omega⟩
  have hdiff :
      TwistedCycle.difference t (TwistedCycle.difference t (orbitRestrict g n Z)) =
        TwistedCycle.delta n := by
    rw [← orbitRestrict_trinomial hQ g hg hr t Z,
      ← orbitRestrict_trinomial hQ g hg hr t (Z - t • Z ^ (p ^ m)),
      hZ, orbitRestrict_cyclicX g hr]
  have ht0' : t ^ (n + 1) ≠ 0 := by rwa [← hr]
  have ht1' : t ^ (n + 1) ≠ 1 := by rwa [← hr]
  simpa [orbitRestrict, hr] using
    Polarization.recover_order_from_twice_inverse p n hnorm ht0' ht1' h₂
      (orbitRestrict g n Z) hdiff

/-! ### CRT & Valuation Recovery Identities (`first_coefficient_order.py`) -/

/-- Inverting the first coefficient recovers `t ^ r`, and dividing the twisted
query at `t * w` by the base query at `t` isolates `w ^ r`. -/
theorem twist_ratio_recovers_root_pow {K : Type*} [Field K] {t w : K} {r : ℕ}
    (ht0 : t ^ r ≠ 0) :
    let u0 := 1 / (1 - t ^ r)
    let u1 := 1 / (1 - (t * w) ^ r)
    (1 - u1⁻¹) / (1 - u0⁻¹) = w ^ r := by
  dsimp only
  have h1 : 1 - (1 / (1 - t ^ r))⁻¹ = t ^ r := by
    rw [one_div, inv_inv]; ring
  have h2 : 1 - (1 / (1 - (t * w) ^ r))⁻¹ = (t * w) ^ r := by
    rw [one_div, inv_inv]; ring
  rw [h1, h2, mul_pow, mul_div_cancel_left₀ _ ht0]

/-- Scaling `orderOf (g ^ m)` by `gcd(orderOf g, m)` recovers `orderOf g`. -/
theorem gcd_mul_orderOf_pow {G : Type*} [Group G] (g : G) {m : ℕ} (hm : m ≠ 0) :
    (orderOf g).gcd m * orderOf (g ^ m) = orderOf g := by
  rw [orderOf_pow' g hm]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

/-- For a prime `ℓ` and `m = (ℓ - 1) * ℓ ^ j`, `ℓ` divides `orderOf (g ^ m)`
precisely when the `ℓ`-adic valuation of `orderOf g` strictly exceeds `j`. -/
theorem prime_dvd_orderOf_pow_iff {G : Type*} [Group G] (g : G) (hg : 0 < orderOf g)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (j : ℕ) :
    ℓ ∣ orderOf (g ^ ((ℓ - 1) * ℓ ^ j)) ↔ j < (orderOf g).factorization ℓ := by
  set r := orderOf g
  set m := (ℓ - 1) * ℓ ^ j
  have hm_ne : m ≠ 0 := Nat.mul_ne_zero (by have := hℓ.two_le; omega) (pow_ne_zero j hℓ.ne_zero)
  have hr_ne : r ≠ 0 := hg.ne'
  have hval_m : m.factorization ℓ = j := by
    dsimp [m]
    rw [Nat.factorization_mul (by have := hℓ.two_le; omega) (pow_ne_zero j hℓ.ne_zero),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hℓ.factorization_self, mul_one]
    have hzero : (ℓ - 1).factorization ℓ = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hsub : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel (by have := hℓ.two_le; omega)
      have h1 : ℓ ∣ 1 := (Nat.dvd_add_right hd).mp (hsub ▸ dvd_rfl)
      exact hℓ.not_dvd_one h1
    omega
  have hval_gcd : (r.gcd m).factorization ℓ = min (r.factorization ℓ) j := by
    rw [Nat.factorization_gcd hr_ne hm_ne, Finsupp.inf_apply, hval_m]
  have hrm_ne : orderOf (g ^ m) ≠ 0 := by
    rw [orderOf_pow' g hm_ne]
    exact (Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left r m))
      (Nat.gcd_pos_of_pos_left m hg)).ne'
  have hval_rm : (orderOf (g ^ m)).factorization ℓ =
      r.factorization ℓ - min (r.factorization ℓ) j := by
    rw [orderOf_pow' g hm_ne, Nat.factorization_div (Nat.gcd_dvd_left r m),
      Finsupp.tsub_apply, hval_gcd]
  rw [hℓ.dvd_iff_one_le_factorization hrm_ne, hval_rm]
  omega

/-! ### Frobenius Antiderivatives & Cycle Averages (`arc_coefficients.py`) -/

private theorem frobenius_fixed_orbit {K : Type*} [Field K] {N p m : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (hQ : ∀ c : K, c ^ (p ^ m) = c)
    (g : (ZMod N)ˣ) (hg : (g : ZMod N) = ((p ^ m : ℕ) : ZMod N))
    {D : CyclicPoly K N} (hD : D ^ (p ^ m) = D) (k : ℕ) :
    D.coeff ((g : ZMod N) ^ k) = D.coeff 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := congrArg (fun f : CyclicPoly K N => f.coeff ((g : ZMod N) ^ (k + 1))) hD
    rw [frobenius_pow_coeff hQ g hg] at hstep
    have hmul : (g⁻¹ : (ZMod N)ˣ) * (g : ZMod N) ^ (k + 1) = (g : ZMod N) ^ k := by
      rw [pow_succ', ← mul_assoc, Units.inv_mul, one_mul]
    rw [hmul, ih] at hstep
    exact hstep.symm

/-- For any solution `Y` of the Frobenius antiderivative equation
`Y - Y ^ Q = X - X ^ (g ^ e)` in `K[X] / (X^N - 1)` (any characteristic,
including characteristic `2`), the difference `Y.coeff 1 - Y.coeff (g ^ (e / 2))`
is independent of the chosen solution and flips from `0` to `1` strictly above
`orderOf g` on `[1, 2 * orderOf g)`. -/
theorem frobenius_antiderivative_diff {K : Type*} [Field K] {N p m e : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (hQ : ∀ c : K, c ^ (p ^ m) = c)
    (g : (ZMod N)ˣ) (hg : (g : ZMod N) = ((p ^ m : ℕ) : ZMod N))
    (he1 : 1 ≤ e) (he2 : e < 2 * orderOf g)
    (Y : CyclicPoly K N)
    (hY : Y - Y ^ (p ^ m) =
      AddMonoidAlgebra.single (1 : ZMod N) (1 : K) -
        AddMonoidAlgebra.single ((g : ZMod N) ^ e) (1 : K)) :
    Y.coeff 1 - Y.coeff ((g : ZMod N) ^ (e / 2)) = if orderOf g < e then 1 else 0 := by
  let S : CyclicPoly K N :=
    ∑ j ∈ Finset.range e, AddMonoidAlgebra.single ((g : ZMod N) ^ j) (1 : K)
  let _ : CharP (CyclicPoly K N) p := cyclicPoly_charP K N p
  have _ : ExpChar (CyclicPoly K N) p := ExpChar.prime Fact.out
  have hS_eq : S - S ^ (p ^ m) =
      AddMonoidAlgebra.single (1 : ZMod N) (1 : K) -
        AddMonoidAlgebra.single ((g : ZMod N) ^ e) (1 : K) := by
    have hSpow : S ^ (p ^ m) =
        ∑ j ∈ Finset.range e, AddMonoidAlgebra.single ((g : ZMod N) ^ (j + 1)) (1 : K) := by
      dsimp only [S]
      change iterateFrobenius (CyclicPoly K N) p m _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [iterateFrobenius_def, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, ← hg, pow_succ']
    rw [hSpow]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    dsimp only [S]
    rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero]
    abel
  have hD_fix : (Y - S) ^ (p ^ m) = Y - S := by
    have hsub : (Y - S) - (Y - S) ^ (p ^ m) = 0 := by
      have hpow_sub : (Y - S) ^ (p ^ m) = Y ^ (p ^ m) - S ^ (p ^ m) := by
        change iterateFrobenius (CyclicPoly K N) p m (Y - S) = _
        rw [map_sub, iterateFrobenius_def, iterateFrobenius_def]
      rw [hpow_sub]
      have hdiff : (Y - Y ^ (p ^ m)) - (S - S ^ (p ^ m)) = 0 := by rw [hY, hS_eq, sub_self]
      calc
        (Y - S) - (Y ^ (p ^ m) - S ^ (p ^ m)) = (Y - Y ^ (p ^ m)) - (S - S ^ (p ^ m)) := by abel
        _ = 0 := hdiff
    exact (sub_eq_zero.mp hsub).symm
  have hD_eq := frobenius_fixed_orbit hQ g hg hD_fix (e / 2)
  have hY_sub : Y.coeff 1 - Y.coeff ((g : ZMod N) ^ (e / 2)) =
      S.coeff 1 - S.coeff ((g : ZMod N) ^ (e / 2)) := by
    have h1 : (Y - S).coeff ((g : ZMod N) ^ (e / 2)) = (Y - S).coeff 1 := hD_eq
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h1
    linear_combination -h1
  rw [hY_sub]
  set r := orderOf g
  have hr_pos : 0 < r := orderOf_pos g
  have hpow_eq (a j : ℕ) (ha : a < r) (hj : j < 2 * r) :
      ((g : ZMod N) ^ j = (g : ZMod N) ^ a) ↔ (j = a ∨ j = a + r) := by
    constructor
    · intro h
      have hgu : g ^ j = g ^ a := Units.ext (by simpa using h)
      have hmod : j ≡ a [MOD r] := by
        simpa [r] using pow_eq_pow_iff_modEq.mp hgu
      have hmod' : j % r = a := by
        change j % r = a % r at hmod
        rwa [Nat.mod_eq_of_lt ha] at hmod
      have hq : j / r < 2 := (Nat.div_lt_iff_lt_mul hr_pos).2 (by omega)
      have hdiv := Nat.div_add_mod j r
      interval_cases (j / r)
      · left; omega
      · right; omega
    · rintro (rfl | rfl)
      · rfl
      · have hgr : (g : ZMod N) ^ r = 1 := by
          rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
        rw [pow_add, hgr, mul_one]
  have hS_at (a : ℕ) (ha : a < r) :
      S.coeff ((g : ZMod N) ^ a) =
        (if a < e then (1 : K) else 0) + (if a + r < e then (1 : K) else 0) := by
    dsimp only [S]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hrew : ∀ j ∈ Finset.range e,
        (AddMonoidAlgebra.single ((g : ZMod N) ^ j) (1 : K)).coeff ((g : ZMod N) ^ a) =
          (if j = a then (1 : K) else 0) + (if j = a + r then (1 : K) else 0) := by
      intro j hj
      have hj' : j < 2 * r := (Finset.mem_range.mp hj).trans he2
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hiff := hpow_eq a j ha hj'
      have hne : a ≠ a + r := by omega
      by_cases h1 : j = a
      · have htrue : (g : ZMod N) ^ j = (g : ZMod N) ^ a := hiff.mpr (Or.inl h1)
        have hnot2 : j ≠ a + r := by omega
        rw [ite_eq_left htrue, ite_eq_left h1, ite_eq_right hnot2, add_zero]
      · by_cases h2 : j = a + r
        · have htrue : (g : ZMod N) ^ j = (g : ZMod N) ^ a := hiff.mpr (Or.inr h2)
          rw [ite_eq_left htrue, ite_eq_right h1, ite_eq_left h2, zero_add]
        · have hfalse : (g : ZMod N) ^ j ≠ (g : ZMod N) ^ a := fun h => by
            rcases hiff.mp h with h' | h'
            · exact h1 h'
            · exact h2 h'
          rw [ite_eq_right hfalse, ite_eq_right h1, ite_eq_right h2, add_zero]
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
    simp [Finset.mem_range]
  have hS1 : S.coeff 1 = (1 : K) + if r < e then 1 else 0 := by
    have he0 : 0 < e := by omega
    simpa [pow_zero, he0] using hS_at 0 hr_pos
  have hShalf : S.coeff ((g : ZMod N) ^ (e / 2)) = 1 := by
    have hlt1 : e / 2 < r := by omega
    have hlt2 : e / 2 < e := by omega
    have hnot : ¬ e / 2 + r < e := by omega
    rw [hS_at (e / 2) hlt1, ite_eq_left hlt2, ite_eq_right hnot, add_zero]
  rw [hS1, hShalf]
  split_ifs <;> ring

/-- Cyclewise-average normalization (`arc_coefficients.py`): if `Y` is fixed by
Frobenius (`Y ^ Q = Y`) and `X - Y = Z - Z ^ Q` for some `Z`, then
`(orderOf g : K) * Y.coeff 1 = 1`. When `orderOf g < p`, inverting `Y.coeff 1`
recovers `orderOf g` directly. -/
theorem frobenius_cycle_average_coeff {K : Type*} [Field K] {N p m : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (hQ : ∀ c : K, c ^ (p ^ m) = c)
    (g : (ZMod N)ˣ) (hg : (g : ZMod N) = ((p ^ m : ℕ) : ZMod N))
    (Y Z : CyclicPoly K N) (hfix : Y ^ (p ^ m) = Y)
    (hdiff : cyclicX K N - Y = Z - Z ^ (p ^ m)) :
    (orderOf g : K) * Y.coeff 1 = 1 := by
  set r := orderOf g
  have hr_pos : 0 < r := orderOf_pos g
  have hsum_rhs : ∑ j ∈ Finset.range r, (Z - Z ^ (p ^ m)).coeff ((g : ZMod N) ^ j) = 0 := by
    have hstep (j : ℕ) :
        (Z ^ (p ^ m)).coeff ((g : ZMod N) ^ (j + 1)) = Z.coeff ((g : ZMod N) ^ j) := by
      rw [frobenius_pow_coeff hQ g hg, pow_succ', ← mul_assoc, Units.inv_mul, one_mul]
    have hstep0 : (Z ^ (p ^ m)).coeff 1 = Z.coeff ((g : ZMod N) ^ (r - 1)) := by
      rw [frobenius_pow_coeff hQ g hg, mul_one]
      have h1 : (g⁻¹ : (ZMod N)ˣ) = g ^ (r - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hr_pos, pow_orderOf_eq_one]
      rw [h1, Units.val_pow_eq_pow_val]
    obtain ⟨n, hn⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, Finset.sum_sub_distrib]
    have hshift :
        (∑ j ∈ Finset.range r, (Z ^ (p ^ m)).coeff ((g : ZMod N) ^ j)) =
          ∑ j ∈ Finset.range r, Z.coeff ((g : ZMod N) ^ j) := by
      rw [hn, Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, hstep0, hn,
        Nat.add_sub_cancel]
      simp_rw [hstep]
    rw [hshift, sub_self]
  have hsum_lhs :
      ∑ j ∈ Finset.range r, (cyclicX K N - Y).coeff ((g : ZMod N) ^ j) =
        1 - (r : K) * Y.coeff 1 := by
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, Finset.sum_sub_distrib]
    have hX : ∑ j ∈ Finset.range r, (cyclicX K N).coeff ((g : ZMod N) ^ j) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [cyclicX]
      · intro j hj hj0
        simp only [cyclicX, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        have hne : (1 : ZMod N) ≠ (g : ZMod N) ^ j := by
          intro heq
          have hpow : g ^ j = 1 := Units.ext (by simpa using heq.symm)
          have hdvd := orderOf_dvd_of_pow_eq_one hpow
          have hlt := Finset.mem_range.mp hj
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdvd
          omega
        simp [hne]
      · intro h0; exact absurd (Finset.mem_range.mpr hr_pos) h0
    have hY : ∑ j ∈ Finset.range r, Y.coeff ((g : ZMod N) ^ j) = (r : K) * Y.coeff 1 := by
      have hconst : ∀ j ∈ Finset.range r, Y.coeff ((g : ZMod N) ^ j) = Y.coeff 1 :=
        fun j _ => frobenius_fixed_orbit hQ g hg hfix j
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hX, hY]
  rw [← hdiff, hsum_lhs] at hsum_rhs
  linear_combination -hsum_rhs

#print axioms frobenius_pow_coeff
#print axioms trinomial_injective
#print axioms trinomial_first_coeff
#print axioms trinomial_square_first_coeff
#print axioms recover_order_from_trinomial_square
#print axioms twist_ratio_recovers_root_pow
#print axioms gcd_mul_orderOf_pow
#print axioms prime_dvd_orderOf_pow_iff
#print axioms frobenius_antiderivative_diff
#print axioms frobenius_cycle_average_coeff

end ShorResearch.FrobeniusTrinomial
