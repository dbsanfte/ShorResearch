import Mathlib.Tactic
import Mathlib.Data.Finset.Card

/-!
# H82 support bounds and resource counts for single-atom erasure circuits

The support bounds relate logical distance to the number and spread of faults.
The arithmetic certificates evaluate the widths, atom budgets, and error estimates
for the RSA-2048 layouts in H82.
-/

namespace ShorResearch.SingleAtomErasureSub10kRsaCircuits

variable {Q : Type*} [DecidableEq Q]

/-- The union of the qubit supports of a family of faults. -/
def covered {t : ℕ} (F : Fin t → Finset Q) : Finset Q :=
  Finset.univ.biUnion F

/-- At most `h * t` qubits are covered by `t` faults of support size at most `h`. -/
theorem cover_bound {t h : ℕ} (F : Fin t → Finset Q)
    (hf : ∀ i, (F i).card ≤ h) : (covered F).card ≤ h * t := by
  calc
    (covered F).card ≤ ∑ i, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin t, h := Finset.sum_le_sum (fun i _ => hf i)
    _ = h * t := by simp [Nat.mul_comm]

/-- Hooks covering a logical support of size at least `d` must satisfy `d ≤ h * t`. -/
theorem hooks {t h d : ℕ} (F : Fin t → Finset Q) (L : Finset Q)
    (hd : d ≤ L.card) (hs : L ⊆ covered F) (hf : ∀ i, (F i).card ≤ h) :
    d ≤ h * t :=
  hd.trans ((Finset.card_le_card hs).trans (cover_bound F hf))

/-- Two compatible fault histories share the erasure support and each contribute
up to `u` unflagged Pauli hooks to the support of their difference. -/
theorem mixed {d e u he hp : ℕ} (E : Fin e → Finset Q)
    (P P' : Fin u → Finset Q) (L : Finset Q) (hd : d ≤ L.card)
    (hs : L ⊆ (covered E ∪ covered P) ∪ covered P')
    (hE : ∀ i, (E i).card ≤ he) (hP : ∀ i, (P i).card ≤ hp)
    (hP' : ∀ i, (P' i).card ≤ hp) : d ≤ he * e + 2 * hp * u := by
  calc
    d ≤ ((covered E ∪ covered P) ∪ covered P').card := hd.trans (Finset.card_le_card hs)
    _ ≤ (covered E ∪ covered P).card + (covered P').card := Finset.card_union_le _ _
    _ ≤ (covered E).card + (covered P).card + (covered P').card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ he * e + hp * u + hp * u :=
      Nat.add_le_add (Nat.add_le_add (cover_bound E hE) (cover_bound P hP)) (cover_bound P' hP')
    _ = he * e + 2 * hp * u := by ring

/-- Peak workspace width across the four arithmetic loops of Table 4. -/
def hot (l f : ℕ) : ℕ :=
  max (max (f + 3 * (l + 11)) (f + 2 * (l + 11)))
    (max (f + 4 * l + 11) (3 * f + 2 * l + 11))

/-- The reference loop peak and the three candidate total logical widths. -/
theorem table_widths :
    hot 21 33 = 152 ∧ 1145 + hot 12 10 = 1224 ∧
    1128 + hot 15 18 = 1224 ∧ 1094 + hot 20 26 = 1223 := by decide

/-- The 79- and 96-qubit workspace budgets each limit prime width to 15 bits
under the respective lower bounds on `f`. -/
theorem prime_width_obstructions (l f : ℕ) :
    (0 < f → hot l f ≤ 79 → l ≤ 15) ∧
    (16 ≤ f → hot l f ≤ 96 → l ≤ 15) := by
  simp only [hot, max_le_iff]
  omega

/-- Installed atom counts and exact headroom for the two layouts, with totals
for parallel flags, a compact factory, and three ready-spare banks. -/
theorem ledger (spares flags : ℕ) :
    5913 + 367 + 2565 + 894 = (9739 : ℕ) ∧
    4350 + 1575 + 367 + 2565 + 894 = (9751 : ℕ) ∧
    (9751 + spares + flags < 10000 ↔ spares + flags ≤ 248) ∧
    (9739 + spares + flags < 10000 ↔ spares + flags ≤ 260) ∧
    9751 + 1575 = (11326 : ℕ) ∧ 9751 + 2 * 1575 = (12901 : ℕ) ∧
    9751 - 2565 + 1932 = (9118 : ℕ) ∧ 9751 + 84 = (9835 : ℕ) ∧
    9751 + 223 = (9974 : ℕ) ∧ 9751 + 263 = (10014 : ℕ) := by
  omega

/-- Conditional cube-code output error with independent input phase errors
of probability `x` and perfect Clifford operations. -/
def cube (x : ℚ) : ℚ :=
  (28 * x ^ 2 * (1 - x) ^ 6 + 56 * x ^ 4 * (1 - x) ^ 4 + 28 * x ^ 6 * (1 - x) ^ 2) /
    ((1 + (1 - 2 * x) ^ 8) / 2)

/-- Factory footprints at distances 7, 9, and 11, and cube-code error bounds
at input error probabilities `1 / 10^7` and `1 / 10^6`. -/
theorem factories :
    12 * (2 * 7 ^ 2 - 1) = (1164 : ℕ) ∧ 12 * (2 * 9 ^ 2 - 1) = (1932 : ℕ) ∧
    12 * (2 * 11 ^ 2 - 1) = (2892 : ℕ) ∧
    (28 : ℚ) / 10 ^ 14 < cube (1 / 10 ^ 7) ∧ cube (1 / 10 ^ 7) < 1 / 10 ^ 12 ∧
    (1 : ℚ) / 10 ^ 12 < cube (1 / 10 ^ 6) := by
  norm_num [cube]

/-- The lower bound from the two-fault greedy-decoder witness exceeds `10⁻¹⁵`. -/
theorem witness_margin :
    (1 : ℚ) / 10 ^ 15 <
      10 * (1 / 100000 : ℚ) * (98 / 100000) * (9 / 10) ^ 120 * (1 - 25859 / 50000) := by
  norm_num

/-- First attempts in a verified-cat cycle use 343350 CNOTs. The ancilla bank fits
143 eleven-atom gadgets at once, requiring twelve batches per basis. -/
theorem cat_resources :
    3150 * (9 + 5 * 9 * 2 + 10) = (343350 : ℕ) ∧
    143 * 11 ≤ (1575 : ℕ) ∧ 11 * 143 < (1575 : ℕ) ∧ 1575 ≤ (12 * 143 : ℕ) := by decide

/-- At the assumed memory and magic error rates, the union charge for one
`s = 30` shot is below one thousandth. -/
theorem s30_union_charge_certificate :
    (228164684436 / 10 ^ 15 + 442179621 / 10 ^ 12 : ℚ) = 670344305436 / 10 ^ 15 ∧
    (670344305436 / 10 ^ 15 : ℚ) < 1 / 1000 := by
  norm_num

end ShorResearch.SingleAtomErasureSub10kRsaCircuits
