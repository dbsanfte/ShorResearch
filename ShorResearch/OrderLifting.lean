import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic
import ShorResearch.IntervalProjection

namespace ShorResearch.OrderLifting

open Finset

/-!
Formalization of the local-to-global order reconstruction and odd-prime lifting
formula from `README.md` and `interval_projection.py`:

1. CRT order decomposition: `orderOf (a : ZMod (m * n)) = lcm (ord_m a) (ord_n a)`
   for coprime `m, n`, and global `lcm` over prime-power components.
2. Saturated prime-power blocks (`equal_prime_block`) and characterization of
   the first positive local-order hit from `IntervalProjection`.
3. Odd-prime lifting formula (via Mathlib's LTE `padicValNat.pow_sub_pow`):
   for an odd divisor `D > 1` whose prime factors all share local period `s`
   for `a`, the combined period modulo `D` is `s * D / gcd(D, a^s - 1)`.
-/

/-! ### 1. CRT Order Decomposition -/

private theorem zmod_natCast_pow_eq_one_iff (a n k : ℕ) :
    ((a : ZMod n) ^ k = 1) ↔ a ^ k ≡ 1 [MOD n] := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]

private theorem zmod_natCast_pow_eq_one_iff_dvd {a n k : ℕ} (ha : 1 ≤ a) :
    ((a : ZMod n) ^ k = 1) ↔ n ∣ a ^ k - 1 := by
  rw [zmod_natCast_pow_eq_one_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_pow k a ha)]

theorem orderOf_zmod_pos {a n : ℕ} (hn : 0 < n) (hcop : a.Coprime n) :
    0 < orderOf (a : ZMod n) := by
  have _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a n).mpr hcop
  refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf u, orderOf_pos u, ?_⟩)
  rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]

/-- Multiplicative order modulo a product of coprime moduli is the lcm of the
component orders. -/
theorem orderOf_zmod_mul_of_coprime (a : ℕ) {m n : ℕ} (hcop : m.Coprime n) :
    orderOf (a : ZMod (m * n)) =
      Nat.lcm (orderOf (a : ZMod m)) (orderOf (a : ZMod n)) := by
  have hdvd (k : ℕ) :
      orderOf (a : ZMod (m * n)) ∣ k ↔
        Nat.lcm (orderOf (a : ZMod m)) (orderOf (a : ZMod n)) ∣ k := by
    rw [Nat.lcm_dvd_iff, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one,
      orderOf_dvd_iff_pow_eq_one, zmod_natCast_pow_eq_one_iff, zmod_natCast_pow_eq_one_iff,
      zmod_natCast_pow_eq_one_iff, Nat.modEq_and_modEq_iff_modEq_mul hcop]
  exact Nat.dvd_antisymm ((hdvd _).mpr dvd_rfl) ((hdvd _).mp dvd_rfl)

/-- Splitting a modulus `N` into a saturated coprime block `D` and cofactor
`N / D` combines their periods by `lcm`. -/
theorem orderOf_zmod_block_split (a : ℕ) {N D : ℕ} (hD : D ∣ N) (hcop : D.Coprime (N / D)) :
    orderOf (a : ZMod N) =
      Nat.lcm (orderOf (a : ZMod D)) (orderOf (a : ZMod (N / D))) := by
  have hmul : D * (N / D) = N := Nat.mul_div_cancel' hD
  conv_lhs => rw [← hmul]
  exact orderOf_zmod_mul_of_coprime a hcop

/-- Global order modulo any positive `N` equals the `lcm` of the orders modulo
its prime-power components `p ^ N.factorization p`. -/
theorem orderOf_zmod_eq_lcm_primePowers (a : ℕ) {N : ℕ} (hN : 0 < N) :
    orderOf (a : ZMod N) =
      N.primeFactors.lcm (fun p => orderOf (a : ZMod (p ^ N.factorization p))) := by
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      orderOf (a : ZMod (∏ p ∈ S, p ^ N.factorization p)) =
        S.lcm (fun p => orderOf (a : ZMod (p ^ N.factorization p))) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      simp only [Finset.lcm_empty]
      rw [orderOf_eq_one_iff, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Finset.prod_empty]
      exact Nat.modEq_one
    | @insert q S hq ih =>
      intro hprimes
      have hq_prime : q.Prime := hprimes q (Finset.mem_insert_self q S)
      have hS_primes : ∀ p ∈ S, p.Prime :=
        fun p hp => hprimes p (Finset.mem_insert_of_mem hp)
      have hcop : (q ^ N.factorization q).Coprime (∏ p ∈ S, p ^ N.factorization p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hp_prime : p.Prime := hS_primes p hp
        have hne : q ≠ p := fun h => hq (h ▸ hp)
        exact ((hq_prime.coprime_iff_not_dvd.mpr
          (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hd))).pow_left _).pow_right _
      rw [Finset.prod_insert hq, Finset.lcm_insert, orderOf_zmod_mul_of_coprime a hcop,
        ih hS_primes]
      rfl
  have hprod_eq : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N :=
    Nat.prod_factorization_pow_eq_self hN.ne'
  have hS := hprod N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [hprod_eq] at hS
  exact hS

/-! ### 2. Saturated Prime-Power Blocks & First Local-Order Hit -/

/-- Saturating `gcd(N, diff)` by raising to any exponent `b` exceeding every
prime-power valuation in `N` (e.g. `b = N.bit_length`) extracts the exact
product of full prime powers of `N` whose primes divide `diff`
(`equal_prime_block` in `interval_projection.py`). -/
theorem saturated_block_eq_prod {N diff b : ℕ} (hN : 0 < N)
    (hb : ∀ p ∈ N.primeFactors, N.factorization p ≤ b) :
    N.gcd (N.gcd diff ^ b) =
      ∏ p ∈ N.primeFactors.filter (fun p => p ∣ diff), p ^ N.factorization p := by
  set D := ∏ p ∈ N.primeFactors.filter (fun p => p ∣ diff), p ^ N.factorization p
  have hD_pos : 0 < D := Finset.prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _)
  have hG_pos : 0 < N.gcd (N.gcd diff ^ b) := Nat.gcd_pos_of_pos_left _ hN
  apply Nat.eq_of_factorization_eq hG_pos.ne' hD_pos.ne'
  intro p
  have hgcd_pos : 0 < N.gcd diff := Nat.gcd_pos_of_pos_left diff hN
  have hD_fac : D.factorization p =
      if p ∈ N.primeFactors.filter (fun q => q ∣ diff) then N.factorization p else 0 := by
    dsimp only [D]
    rw [Nat.factorization_prod (fun q hq =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero),
      Finsupp.finsetSum_apply]
    have hterm (q : ℕ) (hq : q ∈ N.primeFactors.filter (fun r => r ∣ diff)) :
        (q ^ N.factorization q).factorization p = if q = p then N.factorization p else 0 := by
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqp.factorization]
      by_cases h : q = p
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [Nat.factorization_gcd hN.ne' (pow_ne_zero b hgcd_pos.ne'), Finsupp.inf_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hD_fac]
  by_cases hp : p ∈ N.primeFactors
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpb : N.factorization p ≤ b := hb p hp
    have hpdvdN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    by_cases hpd : p ∣ diff
    · have hmem : p ∈ N.primeFactors.filter (fun q => q ∣ diff) :=
        Finset.mem_filter.mpr ⟨hp, hpd⟩
      have hge1 : 1 ≤ (N.gcd diff).factorization p :=
        hpp.factorization_pos_of_dvd hgcd_pos.ne' (Nat.dvd_gcd hpdvdN hpd)
      have hle : N.factorization p ≤ b * (N.gcd diff).factorization p := by
        calc
          N.factorization p ≤ b := hpb
          _ = b * 1 := (mul_one b).symm
          _ ≤ b * (N.gcd diff).factorization p := Nat.mul_le_mul_left b hge1
      simp [hmem, inf_eq_left.mpr hle]
    · have hnot : p ∉ N.primeFactors.filter (fun q => q ∣ diff) := by simp [hpd]
      have hndvd : ¬ p ∣ N.gcd diff := fun h => hpd (h.trans (Nat.gcd_dvd_right N diff))
      have hz : (N.gcd diff).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      simp [hnot, hz]
  · have hnot : p ∉ N.primeFactors.filter (fun q => q ∣ diff) := fun h => hp (Finset.mem_filter.mp h).1
    have hz : N.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
    simp [hnot, hz]

/-- Any prime-power subproduct of `N` divides `N` and is coprime to `N / D`. -/
theorem primePower_subprod_dvd_and_coprime {N : ℕ} (hN : 0 < N)
    {S : Finset ℕ} (hS : S ⊆ N.primeFactors) :
    let D := ∏ p ∈ S, p ^ N.factorization p
    D ∣ N ∧ D.Coprime (N / D) := by
  classical
  intro D
  let E := ∏ p ∈ N.primeFactors \ S, p ^ N.factorization p
  have hDE : D * E = N := by
    have hsplit := Finset.prod_sdiff hS (f := fun p => p ^ N.factorization p)
    have hprod_eq : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N :=
      Nat.prod_factorization_pow_eq_self hN.ne'
    simpa [D, E, hprod_eq, mul_comm] using hsplit
  have hD_pos : 0 < D := Finset.prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _)
  have hD_dvd : D ∣ N := ⟨E, hDE.symm⟩
  have hdiv : N / D = E := Nat.div_eq_of_eq_mul_right hD_pos hDE.symm
  refine ⟨hD_dvd, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  have hq_mem := Finset.mem_sdiff.mp hq
  have hpp := Nat.prime_of_mem_primeFactors (hS hp)
  have hqp := Nat.prime_of_mem_primeFactors hq_mem.1
  have hne : p ≠ q := fun h => hq_mem.2 (h ▸ hp)
  exact ((hpp.coprime_iff_not_dvd.mpr
    (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd))).pow_left _).pow_right _

/-- Characterization of the first positive local-order hit (`interval_projection.py`):
if `s > 0` is the least exponent with a prime divisor `p ∣ N` satisfying
`a^s ≡ 1 (mod p)`, then the primes dividing `a^s - 1` are precisely those with
local order `s`, and their saturated prime-power block `D` splits `N` cleanly. -/
theorem first_local_order_char {N a s : ℕ} (hN : 1 < N) (ha : a.Coprime N)
    (hs : 0 < s)
    (hhit : ∃ p ∈ N.primeFactors, (a : ZMod p) ^ s = 1)
    (hmin : ∀ t, 0 < t → t < s → ∀ p ∈ N.primeFactors, (a : ZMod p) ^ t ≠ 1) :
    (∀ p ∈ N.primeFactors, s ≤ orderOf (a : ZMod p)) ∧
    (∀ p ∈ N.primeFactors, p ∣ a ^ s - 1 ↔ orderOf (a : ZMod p) = s) ∧
    let D := ∏ p ∈ N.primeFactors.filter (fun p => p ∣ a ^ s - 1), p ^ N.factorization p
    1 < D ∧ D ∣ N ∧ D.Coprime (N / D) ∧ ∀ p ∈ D.primeFactors, orderOf (a : ZMod p) = s := by
  have ha1 : 1 ≤ a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    subst ha0
    simp [Nat.coprime_zero_left] at ha
    omega
  have hle : ∀ p ∈ N.primeFactors, s ≤ orderOf (a : ZMod p) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hcop_p : a.Coprime p := ha.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)
    have hord_pos : 0 < orderOf (a : ZMod p) := orderOf_zmod_pos hpp.pos hcop_p
    by_contra! hlt
    exact hmin (orderOf (a : ZMod p)) hord_pos hlt p hp (pow_orderOf_eq_one _)
  have hiff : ∀ p ∈ N.primeFactors, p ∣ a ^ s - 1 ↔ orderOf (a : ZMod p) = s := by
    intro p hp
    rw [← zmod_natCast_pow_eq_one_iff_dvd ha1, ← orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro hdvd
      exact le_antisymm (Nat.le_of_dvd hs hdvd) (hle p hp)
    · intro heq
      rw [heq]
  refine ⟨hle, hiff, ?_⟩
  intro D
  have hsplit := primePower_subprod_dvd_and_coprime (by omega : 0 < N)
    (Finset.filter_subset (fun p => p ∣ a ^ s - 1) N.primeFactors)
  have hD_pos : 0 < D := Finset.prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _)
  obtain ⟨p₀, hp₀, hp₀_pow⟩ := hhit
  have hp₀_dvd : p₀ ∣ a ^ s - 1 := (zmod_natCast_pow_eq_one_iff_dvd ha1).mp hp₀_pow
  have hp₀_mem : p₀ ∈ N.primeFactors.filter (fun p => p ∣ a ^ s - 1) :=
    Finset.mem_filter.mpr ⟨hp₀, hp₀_dvd⟩
  have hD_gt1 : 1 < D := by
    have hp₀_prime := Nat.prime_of_mem_primeFactors hp₀
    have he_pos : 1 ≤ N.factorization p₀ :=
      hp₀_prime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp₀)
    have hp₀_pow_gt1 : 1 < p₀ ^ N.factorization p₀ :=
      one_lt_pow₀ hp₀_prime.one_lt (by omega)
    have hp₀_dvd_D : p₀ ^ N.factorization p₀ ∣ D := Finset.dvd_prod_of_mem _ hp₀_mem
    exact lt_of_lt_of_le hp₀_pow_gt1 (Nat.le_of_dvd hD_pos hp₀_dvd_D)
  refine ⟨hD_gt1, hsplit.1, hsplit.2, ?_⟩
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp_dvd_D : p ∣ D := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hp_dvd_qpow⟩ := hpp.prime.exists_mem_finset_dvd hp_dvd_D
  have hq_mem := Finset.mem_filter.mp hq
  have hqp := Nat.prime_of_mem_primeFactors hq_mem.1
  have hp_eq_q : p = q :=
    (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hp_dvd_qpow)
  subst hp_eq_q
  exact (hiff p hq_mem.1).mp hq_mem.2

/-! ### 3. Odd-Prime Lifting Formula & Combined Local-Order Block Period -/

/-- Odd-prime lifting formula for a single prime power `p^e` (`e ≥ 1`):
if `p` is an odd prime, `a` is coprime to `p`, and `s = ord_p(a)`, then
`ord_{p^e}(a) = s * (p^e / gcd(p^e, a^s - 1))`. -/
theorem orderOf_zmod_odd_prime_pow {p e a : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : 1 ≤ e) (hcop : a.Coprime p) :
    let s := orderOf (a : ZMod p)
    orderOf (a : ZMod (p ^ e)) = s * (p ^ e / (p ^ e).gcd (a ^ s - 1)) := by
  intro s
  have _ : Fact p.Prime := ⟨hp⟩
  have hs_pos : 0 < s := orderOf_zmod_pos hp.pos hcop
  have ha1 : 1 ≤ a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    subst ha0
    simp [Nat.coprime_zero_left] at hcop
    have := hp.two_le
    omega
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    have hs1 : s = 1 := by simp [s]
    have hpe : orderOf (1 : ZMod (p ^ e)) = 1 := by simp
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    simp [hs1, Nat.div_self hpe_pos]
  · have ha_gt1 : 1 < a := by omega
    have hxs_gt1 : 1 < a ^ s := one_lt_pow₀ ha_gt1 hs_pos.ne'
    have hxs_sub_ne : a ^ s - 1 ≠ 0 := by omega
    have hp_dvd_sub : p ∣ a ^ s - 1 :=
      (zmod_natCast_pow_eq_one_iff_dvd ha1).mp (pow_orderOf_eq_one (a : ZMod p))
    have hp_ndvd_xs : ¬ p ∣ a ^ s := fun hd =>
      hp.not_dvd_one (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (hp.dvd_of_dvd_pow hd))
    set k := padicValNat p (a ^ s - 1)
    have hk_eq : k = (a ^ s - 1).factorization p := by
      simp [k, Nat.factorization_def _ hp]
    -- Compute gcd(p^e, a^s - 1) = p ^ min(e, k)
    have hgcd_eq : (p ^ e).gcd (a ^ s - 1) = p ^ min e k := by
      have hgcd_pos : 0 < (p ^ e).gcd (a ^ s - 1) :=
        Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos e)
      apply Nat.eq_of_factorization_eq hgcd_pos.ne' (pow_ne_zero _ hp.ne_zero)
      intro q
      rw [Nat.factorization_gcd (pow_ne_zero e hp.ne_zero) hxs_sub_ne, Finsupp.inf_apply,
        Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, hp.factorization]
      by_cases hq : q = p
      · subst hq; simp [hk_eq]
      · simp [hq]
    have hdiv_eq : p ^ e / (p ^ e).gcd (a ^ s - 1) = p ^ (e - min e k) := by
      rw [hgcd_eq, Nat.pow_div (min_le_left e k) hp.pos]
    rw [hdiv_eq]
    -- Show `orderOf (a : ZMod (p ^ e)) ∣ m ↔ s * p ^ (e - min e k) ∣ m` for every `m`
    have hdvd_iff (m : ℕ) :
        orderOf (a : ZMod (p ^ e)) ∣ m ↔ s * p ^ (e - min e k) ∣ m := by
      rw [orderOf_dvd_iff_pow_eq_one, zmod_natCast_pow_eq_one_iff_dvd ha1]
      constructor
      · intro hpe_dvd
        have hp_dvd : p ∣ a ^ m - 1 := (dvd_pow_self p (by omega : e ≠ 0)).trans hpe_dvd
        have hs_dvd : s ∣ m :=
          orderOf_dvd_iff_pow_eq_one.mpr ((zmod_natCast_pow_eq_one_iff_dvd ha1).mpr hp_dvd)
        obtain ⟨q, rfl⟩ := hs_dvd
        by_cases hq0 : q = 0
        · subst hq0; simp
        · have hlte : padicValNat p ((a ^ s) ^ q - 1) = k + padicValNat p q := by
            simpa [k] using padicValNat.pow_sub_pow (p := p) hodd hxs_gt1 hp_dvd_sub hp_ndvd_xs hq0
          have hpow_ne : (a ^ s) ^ q - 1 ≠ 0 := by
            have := one_lt_pow₀ hxs_gt1 hq0
            omega
          have he_le : e ≤ padicValNat p ((a ^ s) ^ q - 1) := by
            rw [pow_mul] at hpe_dvd
            have h := (hp.pow_dvd_iff_le_factorization hpow_ne).mp hpe_dvd
            simpa [Nat.factorization_def _ hp] using h
          have hq_val : e - min e k ≤ q.factorization p := by
            have hq_def : padicValNat p q = q.factorization p := by
              simp [Nat.factorization_def _ hp]
            omega
          have hpow_dvd_q : p ^ (e - min e k) ∣ q :=
            (hp.pow_dvd_iff_le_factorization hq0).mpr hq_val
          exact Nat.mul_dvd_mul_left s hpow_dvd_q
      · rintro ⟨q, rfl⟩
        by_cases hq0 : q = 0
        · subst hq0; simp
        · set t := p ^ (e - min e k) * q
          have ht_ne : t ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq0
          have hlte : padicValNat p ((a ^ s) ^ t - 1) = k + padicValNat p t := by
            simpa [k] using padicValNat.pow_sub_pow (p := p) hodd hxs_gt1 hp_dvd_sub hp_ndvd_xs ht_ne
          have hpow_ne : (a ^ s) ^ t - 1 ≠ 0 := by
            have := one_lt_pow₀ hxs_gt1 ht_ne
            omega
          have ht_val : e - min e k ≤ padicValNat p t := by
            have h1 : p ^ (e - min e k) ∣ t := dvd_mul_right _ _
            have h2 := (hp.pow_dvd_iff_le_factorization ht_ne).mp h1
            simpa [Nat.factorization_def _ hp] using h2
          have he_le : e ≤ ((a ^ s) ^ t - 1).factorization p := by
            rw [Nat.factorization_def _ hp, hlte]
            omega
          have hres := (hp.pow_dvd_iff_le_factorization hpow_ne).mpr he_le
          rwa [← pow_mul, ← mul_assoc] at hres
    exact Nat.dvd_antisymm ((hdvd_iff _).mpr dvd_rfl) ((hdvd_iff _).mp dvd_rfl)

private theorem finset_lcm_mul_left {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (s : ℕ) (f : ι → ℕ) :
    S.lcm (fun i => s * f i) = s * S.lcm f := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a S ha hS ih =>
    rw [Finset.cons_eq_insert, Finset.lcm_insert, Finset.lcm_insert, ih]
    exact Nat.lcm_mul_left s (f a) (S.lcm f)

private theorem finset_lcm_eq_prod_of_pairwise_coprime {ι : Type*} (S : Finset ι)
    (f : ι → ℕ) (hcop : (S : Set ι).Pairwise fun i j => (f i).Coprime (f j)) :
    S.lcm f = ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    have hcop_S : (S : Set ι).Pairwise fun i j => (f i).Coprime (f j) :=
      hcop.mono (by simp)
    rw [Finset.lcm_insert, Finset.prod_insert ha, ih hcop_S]
    have hcop_a : (f a).Coprime (∏ i ∈ S, f i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      exact hcop (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hi) hne
    exact hcop_a.lcm_eq_mul

private theorem gcd_mul_of_coprime {a b c : ℕ} (hcop : a.Coprime b) :
    (a * b).gcd c = a.gcd c * b.gcd c := by
  apply Nat.dvd_antisymm
  · have h1 : (a * b).gcd c ∣ a * b.gcd c := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left c a))
    have h2 : (a * b).gcd c ∣ c * b.gcd c :=
      (Nat.gcd_dvd_right _ _).trans (dvd_mul_right c _)
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd h1 h2
  · apply Nat.dvd_gcd
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_left b c)
    · have hcop' : (a.gcd c).Coprime (b.gcd c) :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_left a c)).coprime_dvd_right (Nat.gcd_dvd_left b c)
      exact hcop'.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a c) (Nat.gcd_dvd_right b c)

/-- Combined odd-prime lifting formula (`README.md`):
for an odd modulus `D > 1`, `a` coprime to `D`, and a common local order `s`
shared by every prime `p ∣ D`, the exact period of `a` modulo `D` is
`s * D / gcd(D, a^s - 1)`. -/
theorem orderOf_zmod_equal_local_order {D a s : ℕ} (hD : 1 < D) (hodd : Odd D)
    (hcop : a.Coprime D) (hlocal : ∀ p ∈ D.primeFactors, orderOf (a : ZMod p) = s) :
    orderOf (a : ZMod D) = s * D / D.gcd (a ^ s - 1) := by
  have hD_pos : 0 < D := by omega
  have hS_ne : D.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hD
  rw [orderOf_zmod_eq_lcm_primePowers a hD_pos]
  let q : ℕ → ℕ := fun p => p ^ D.factorization p / (p ^ D.factorization p).gcd (a ^ s - 1)
  have hrew : D.primeFactors.lcm (fun p => orderOf (a : ZMod (p ^ D.factorization p))) =
      D.primeFactors.lcm (fun p => s * q p) := by
    apply Finset.lcm_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ D := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
    have he : 1 ≤ D.factorization p := hpp.factorization_pos_of_dvd hD_pos.ne' hp_dvd
    have hcop_p : a.Coprime p := hcop.coprime_dvd_right hp_dvd
    have hlift := orderOf_zmod_odd_prime_pow hpp hp_odd he hcop_p
    simpa [q, hlocal p hp] using hlift
  rw [hrew, finset_lcm_mul_left D.primeFactors hS_ne s q]
  have hq_cop : (D.primeFactors : Set ℕ).Pairwise fun p₁ p₂ => (q p₁).Coprime (q p₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have h1 := Nat.prime_of_mem_primeFactors hp₁
    have h2 := Nat.prime_of_mem_primeFactors hp₂
    have hd1 : q p₁ ∣ p₁ ^ D.factorization p₁ :=
      Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hd2 : q p₂ ∣ p₂ ^ D.factorization p₂ :=
      Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hbase : (p₁ ^ D.factorization p₁).Coprime (p₂ ^ D.factorization p₂) :=
      ((h1.coprime_iff_not_dvd.mpr
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq h1 h2).mp hd))).pow_left _).pow_right _
    exact (hbase.coprime_dvd_left hd1).coprime_dvd_right hd2
  rw [finset_lcm_eq_prod_of_pairwise_coprime D.primeFactors q hq_cop]
  -- Show `(∏ p, q p) * D.gcd (a ^ s - 1) = D`
  have hgcd_prod :
      (∏ p ∈ D.primeFactors, (p ^ D.factorization p).gcd (a ^ s - 1)) = D.gcd (a ^ s - 1) := by
    have hprod_eq : (∏ p ∈ D.primeFactors, p ^ D.factorization p) = D :=
      Nat.prod_factorization_pow_eq_self hD_pos.ne'
    have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        (∏ p ∈ S, (p ^ D.factorization p).gcd (a ^ s - 1)) =
          (∏ p ∈ S, p ^ D.factorization p).gcd (a ^ s - 1) := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert p S hp ih =>
        intro hprimes
        have hpp := hprimes p (Finset.mem_insert_self p S)
        have hSp : ∀ r ∈ S, r.Prime := fun r hr => hprimes r (Finset.mem_insert_of_mem hr)
        have hcop_pS : (p ^ D.factorization p).Coprime (∏ r ∈ S, r ^ D.factorization r) := by
          apply Nat.Coprime.prod_right
          intro r hr
          have hrp := hSp r hr
          have hne : p ≠ r := fun h => hp (h ▸ hr)
          exact ((hpp.coprime_iff_not_dvd.mpr
            (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpp hrp).mp hd))).pow_left _).pow_right _
        rw [Finset.prod_insert hp, Finset.prod_insert hp, ih hSp,
          gcd_mul_of_coprime hcop_pS]
    simpa [hprod_eq] using hgen D.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hmul_back : (∏ p ∈ D.primeFactors, q p) * D.gcd (a ^ s - 1) = D := by
    rw [← hgcd_prod, ← Finset.prod_mul_distrib]
    have hterm (p : ℕ) (_ : p ∈ D.primeFactors) :
        q p * (p ^ D.factorization p).gcd (a ^ s - 1) = p ^ D.factorization p :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    rw [Finset.prod_congr rfl hterm]
    exact Nat.prod_factorization_pow_eq_self hD_pos.ne'
  have hgcd_pos : 0 < D.gcd (a ^ s - 1) := Nat.gcd_pos_of_pos_left _ hD_pos
  have hprod_div : (∏ p ∈ D.primeFactors, q p) = D / D.gcd (a ^ s - 1) :=
    Nat.eq_div_of_mul_eq_left hgcd_pos.ne' hmul_back
  rw [hprod_div, Nat.mul_div_assoc s (Nat.gcd_dvd_left D (a ^ s - 1))]

#print axioms orderOf_zmod_mul_of_coprime
#print axioms orderOf_zmod_block_split
#print axioms orderOf_zmod_eq_lcm_primePowers
#print axioms saturated_block_eq_prod
#print axioms first_local_order_char
#print axioms orderOf_zmod_odd_prime_pow
#print axioms orderOf_zmod_equal_local_order

end ShorResearch.OrderLifting
