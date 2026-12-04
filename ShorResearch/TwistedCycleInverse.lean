import Mathlib.Tactic

namespace ShorResearch.TwistedCycle

variable {K : Type*} [Field K]

/-- On coordinates numbered 0,...,n, subtract t times the predecessor.
At coordinate zero the predecessor is the last coordinate. -/
def difference (t : K) {n : ℕ} (f : Fin (n+1) → K) : Fin (n+1) → K :=
  Fin.cases (f 0 - t*f (Fin.last n)) (fun i ↦ f i.succ - t*f i.castSucc)

/-- The unit impulse concentrated at coordinate `0` on `Fin (n + 1)`. -/
def delta (n : ℕ) : Fin (n+1) → K := Fin.cases 1 (fun _ ↦ 0)

/-- The first twisted cyclic inverse column solving `difference t f = delta n`. -/
def first (t : K) (n : ℕ) (i : Fin (n+1)) : K :=
  t^i.val/(1-t^(n+1))

/-- The squared twisted cyclic inverse column solving `difference t (difference t f) = delta n`. -/
def second (t : K) (n : ℕ) (i : Fin (n+1)) : K :=
  t^i.val*((i.val:K)+1+((n:K)-(i.val:K))*t^(n+1))/(1-t^(n+1))^2

theorem difference_first (t : K) (n : ℕ) (ht : t^(n+1) ≠ 1) :
    difference t (first t n) = delta n := by
  have hd : 1-t^(n+1) ≠ 0 := sub_ne_zero.mpr ht.symm
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [difference, delta, Fin.cases_zero, first, Fin.val_zero, pow_zero,
      Fin.val_last]
    field_simp
    ring
  · simp only [difference, delta, Fin.cases_succ, first, Fin.val_succ, Fin.val_castSucc]
    rw [pow_succ t j.val]
    ring

theorem difference_second (t : K) (n : ℕ) (ht : t^(n+1) ≠ 1) :
    difference t (second t n) = first t n := by
  have hd : 1-t^(n+1) ≠ 0 := sub_ne_zero.mpr ht.symm
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [difference, Fin.cases_zero, first, second, Fin.val_zero, pow_zero,
      Fin.val_last, Nat.cast_zero, zero_add, sub_zero, one_mul, sub_self, zero_mul, add_zero]
    field_simp
    ring
  · simp only [difference, Fin.cases_succ, first, second, Fin.val_succ, Fin.val_castSucc,
      Nat.cast_add, Nat.cast_one]
    rw [pow_succ t j.val]
    field_simp
    ring

/-- A zero right-hand-side difference propagates geometrically and must
also satisfy the closing equation at the wraparound coordinate. -/
theorem difference_injective (t : K) (n : ℕ) (ht : t^(n+1) ≠ 1) :
    Function.Injective (difference t (n:=n)) := by
  intro f g h
  have geom (i : Fin (n+1)) : f i - g i = t^i.val*(f 0-g 0) := by
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hs := congrFun h j.succ
      simp only [difference, Fin.cases_succ] at hs
      calc
        _ = t * (f j.castSucc-g j.castSucc) := by linear_combination hs
        _ = t^(j.succ.val)*(f 0-g 0) := by rw [ih]; simp [pow_succ]; ring
  have hc := congrFun h 0
  simp only [difference, Fin.cases_zero] at hc
  have closing : f 0 - g 0 = t*(f (Fin.last n)-g (Fin.last n)) := by
    linear_combination hc
  rw [geom (Fin.last n), Fin.val_last] at closing
  have prodZero : (1-t^(n+1))*(f 0-g 0) = 0 := by
    rw [pow_succ]
    linear_combination closing
  have hz := (mul_eq_zero.mp prodZero).resolve_left (sub_ne_zero.mpr ht.symm)
  funext i
  exact sub_eq_zero.mp (by simpa only [hz, mul_zero] using geom i)

/-- The cyclic difference has a unique inverse delta column.
Any solution has coordinate `1 / (1 - t ^ (n + 1))` at the source. -/
theorem first_inverse_delta (t : K) (n : ℕ) (ht : t^(n+1) ≠ 1) :
    (∃! f : Fin (n+1) → K, difference t f = delta n) ∧
      ∀ f : Fin (n+1) → K, difference t f = delta n →
        f 0 = 1 / (1 - t^(n+1)) := by
  have solves : difference t (first t n) = delta n := difference_first t n ht
  have unique (f : Fin (n+1) → K) (hf : difference t f = delta n) :
      f = first t n :=
    difference_injective t n ht (hf.trans solves.symm)
  refine ⟨⟨first t n, solves, unique⟩, ?_⟩
  intro f hf
  rw [unique f hf]
  simp [first]

/-- The twice-applied cyclic difference has a unique inverse delta column.
Any solution has the stated coefficient at the source coordinate. -/
theorem twice_inverse_delta (t : K) (n : ℕ) (ht : t^(n+1) ≠ 1) :
    (∃! f : Fin (n+1) → K, difference t (difference t f) = delta n) ∧
      ∀ f : Fin (n+1) → K, difference t (difference t f) = delta n →
        f 0 = (1+(n:K)*t^(n+1))/(1-t^(n+1))^2 := by
  have solves : difference t (difference t (second t n)) = delta n := by
    rw [difference_second t n ht, difference_first t n ht]
  have unique (f : Fin (n+1) → K) (hf : difference t (difference t f) = delta n) :
      f = second t n :=
    difference_injective t n ht (difference_injective t n ht (hf.trans solves.symm))
  refine ⟨⟨second t n, solves, unique⟩, ?_⟩
  intro f hf
  rw [unique f hf]
  simp [second]

#print axioms first_inverse_delta
#print axioms twice_inverse_delta

end ShorResearch.TwistedCycle
