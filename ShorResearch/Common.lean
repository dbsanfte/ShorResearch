import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

namespace ShorResearch

/-!
Shared elementary number-theoretic and algebraic helpers used across
`ShorResearch` modules.
-/

/-- For all `n, k : ℕ`, `n` divides `n.choose k * k`. -/
theorem dvd_choose_mul (n k : ℕ) : n ∣ n.choose k * k := by
  cases k with
  | zero => simp
  | succ j =>
    cases n with
    | zero => simp
    | succ i =>
      exact ⟨i.choose j, (Nat.add_one_mul_choose_eq i j).symm⟩

/-- Any divisor `d` of `n` divides `n.choose k * k`. -/
theorem dvd_choose_mul_of_dvd {d n : ℕ} (hd : d ∣ n) (k : ℕ) :
    d ∣ n.choose k * k :=
  hd.trans (dvd_choose_mul n k)

/-- If `d ∣ n` and `k` is coprime to `d`, then `d ∣ n.choose k`. -/
theorem dvd_choose_of_coprime {d n k : ℕ} (hd : d ∣ n) (hcop : k.Coprime d) :
    d ∣ n.choose k :=
  hcop.symm.dvd_of_dvd_mul_right (dvd_choose_mul_of_dvd hd k)

/-- Every interior binomial coefficient below `N.minFac` is divisible by `N`. -/
theorem dvd_choose_below_minFac {N k : ℕ} (hk : k ≠ 0) (hl : k < N.minFac) :
    N ∣ N.choose k := by
  cases N with
  | zero =>
    cases k with
    | zero => contradiction
    | succ j => simp
  | succ n =>
    exact dvd_choose_of_coprime dvd_rfl (Nat.coprime_of_lt_minFac hk hl).symm

/-- The common divisors of two nonzero naturals are the divisors of their gcd. -/
theorem common_order_divisors {r s : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) :
    r.divisors ∩ s.divisors = (r.gcd s).divisors := by
  ext d
  simp [Nat.mem_divisors, hr, hs, Nat.dvd_gcd_iff, Nat.gcd_ne_zero_left hr]

/-- Filtering `d.divisors` by divisibility of `a` gives `(a.gcd d).divisors`. -/
theorem divisors_filter_dvd {d a : ℕ} (hd : d ≠ 0) (ha : a ≠ 0) :
    d.divisors.filter (fun g => g ∣ a) = (a.gcd d).divisors := by
  ext g
  have hg : a.gcd d ≠ 0 := (Nat.gcd_pos_of_pos_left d (Nat.pos_of_ne_zero ha)).ne'
  simp [Nat.mem_divisors, hd, hg, Nat.dvd_gcd_iff, and_comm]

/-- If `m ∣ n`, then `x ^ m - 1 ∣ x ^ n - 1` in any commutative ring. -/
theorem pow_sub_one_dvd_pow_sub_one {R : Type*} [CommRing R] (x : R)
    {m n : ℕ} (h : m ∣ n) : x ^ m - 1 ∣ x ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  simpa only [pow_mul] using sub_one_dvd_pow_sub_one (x ^ m) k

/-- Factor `x ^ n - x = (x ^ (n - 1) - 1) * x` for `n > 0`. -/
theorem pow_sub_self_eq {R : Type*} [CommRing R] (x : R)
    {n : ℕ} (hn : 0 < n) : x ^ n - x = (x ^ (n - 1) - 1) * x := by
  rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hn]

/-- If `p - 1 ∣ n - 1` with `p, n > 0`, then `x ^ p - x ∣ x ^ n - x`. -/
theorem pow_sub_self_dvd {R : Type*} [CommRing R] (x : R)
    {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (h : p - 1 ∣ n - 1) :
    x ^ p - x ∣ x ^ n - x := by
  rw [pow_sub_self_eq x hp, pow_sub_self_eq x hn]
  exact mul_dvd_mul_right (pow_sub_one_dvd_pow_sub_one x h) x

/-- Repeated powers of an element fixed by the `p`-th power map repeat with
period `p - 1` starting from exponent `1`. -/
theorem pow_periodic_step {R : Type*} [Monoid R] (z : R)
    {p : ℕ} (hp : 0 < p) (hz : z ^ p = z) (k : ℕ) :
    z ^ ((p - 1) * k + 1) = z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show (p - 1) * k + (p - 1) + 1 =
        ((p - 1) * k + 1) + (p - 1) by omega, pow_add, ih]
    simpa only [← pow_succ', Nat.sub_add_cancel hp] using hz

/-- If `x ^ m = 1` and `m ∣ p - 1` with `0 < p`, then `x ^ p = x`. -/
theorem pow_eq_self_of_pow_eq_one {R : Type*} [Monoid R] (x : R)
    {m p : ℕ} (hp : 0 < p) (hm : m ∣ p - 1) (hx : x ^ m = 1) :
    x ^ p = x := by
  obtain ⟨k, hk⟩ := hm
  calc
    x ^ p = x ^ (m * k + 1) := congrArg (x ^ ·) (by omega)
    _ = x := by rw [pow_succ, pow_mul, hx, one_pow, one_mul]

/-- In characteristic `p`, elements fixed by Frobenius are closed under addition. -/
theorem add_pow_eq_self_of_charP {R : Type*} [CommSemiring R] {p : ℕ}
    [Fact p.Prime] [CharP R p] {x y : R} (hx : x ^ p = x) (hy : y ^ p = y) :
    (x + y) ^ p = x + y := by
  rw [add_pow_char, hx, hy]

#print axioms dvd_choose_mul
#print axioms dvd_choose_below_minFac
#print axioms common_order_divisors
#print axioms pow_periodic_step
#print axioms pow_eq_self_of_pow_eq_one

end ShorResearch
