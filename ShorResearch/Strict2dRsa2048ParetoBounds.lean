import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Strict-2D RSA-2048 Pareto bounds

H78 charges whole cold blocks, individual hot patches, and compute patches for the
workspace and factories. Its one-week certificate uses the stated error fits,
independent shots, and a 99% clean-decoder success rate.
-/

namespace ShorResearch.Strict2dRsa2048ParetoBounds

/-- Number of physical sites charged to a patch at code distance `d`. -/
def patch (d : ℕ) : ℕ := 2 * (d + 1) ^ 2

/-- Duration multiplier at which the fixed and time-dependent hazards exhaust budget `a`. -/
noncomputable def durationLimit (a fixed rate : ℝ) : ℝ :=
  (-Real.log (1 - a) - fixed) / rate

/-- Combined width of the two cold input registers, of sizes `b + ⌈b/s⌉` and
`⌈b/s⌉` for positive `s`. -/
def coldInputWidth (b s : ℕ) : ℕ := b + 2 * ((b + s - 1) / s)

/-- Changing the tradeoff parameter from 8 to 16 saves one whole distance-11 block. -/
theorem ekera_six_block_fit :
    coldInputWidth 1024 8 = 1280 ∧ coldInputWidth 1024 16 = 1152 ∧
    (coldInputWidth 1024 8 + 193) / 194 = 7 ∧
    (coldInputWidth 1024 16 + 193) / 194 = 6 ∧
    6 * 194 < coldInputWidth 1024 8 ∧ coldInputWidth 1024 16 ≤ 6 * 194 ∧
    7 * 289 * patch 11 = 582624 ∧ 6 * 289 * patch 11 = 499392 ∧
    (582624 - 499392 : ℕ) = 83232 := by
  decide

/-- Six fixed blocks first suffice at 15. Five cannot hold even the base register. -/
theorem ekera_six_block_first_crossing :
    (6 * 194 : ℕ) = 1164 ∧ coldInputWidth 1024 14 = 1172 ∧
    6 * 194 < coldInputWidth 1024 14 ∧ coldInputWidth 1024 15 = 1162 ∧
    coldInputWidth 1024 15 ≤ 6 * 194 ∧
    IsLeast {s : ℕ | 0 < s ∧ coldInputWidth 1024 s ≤ 6 * 194} 15 ∧
    (5 * 194 : ℕ) = 970 ∧ (970 : ℕ) < 1024 ∧
    ∀ s, 5 * 194 < coldInputWidth 1024 s := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨by decide, ?_⟩,
    by decide, by decide, ?_⟩
  · rintro s ⟨hs, hfit⟩
    by_contra! hlt
    have hwidth : 74 ≤ (1024 + s - 1) / s := (Nat.le_div_iff_mul_le hs).2 (by omega)
    unfold coldInputWidth at hfit
    omega
  · intro s
    unfold coldInputWidth
    omega

/-- A positive hazard rate gives an inclusive duration limit. A step of two in
distance is needed exactly when the lower limit is exceeded and the upper one holds. -/
theorem spacetime_distance_turnaround {a fixed θ τ : ℝ} (rate : ℕ → ℝ)
    (d : ℕ) (idle comp : ℕ → ℝ) (model : ∀ j, rate j = idle j + θ * comp j)
    (_hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (_hτ : 1 < τ) (ha : a < 1)
    (hd : 0 < idle d + θ * comp d) (hn : 0 < idle (d + 2) + θ * comp (d + 2)) :
    (1 - Real.exp (-(fixed + τ * rate d)) ≤ a ↔ τ ≤ durationLimit a fixed (rate d)) ∧
    ((a < 1 - Real.exp (-(fixed + τ * rate d)) ∧
      1 - Real.exp (-(fixed + τ * rate (d + 2))) ≤ a) ↔
      durationLimit a fixed (rate d) < τ ∧ τ ≤ durationLimit a fixed (rate (d + 2))) := by
  have threshold {r : ℝ} (hr : 0 < r) :
      1 - Real.exp (-(fixed + τ * r)) ≤ a ↔ τ ≤ durationLimit a fixed r := by
    rw [sub_le_comm, ← Real.log_le_log_iff (sub_pos.mpr ha) (Real.exp_pos _), Real.log_exp,
      durationLimit, le_div_iff₀ hr]
    constructor <;> intro h <;> linarith
  have here := threshold (r := rate d) (by rwa [model])
  have nextStep := threshold (r := rate (d + 2)) (by rwa [model])
  exact ⟨here, and_congr (lt_iff_lt_of_le_iff_le here) nextStep⟩

/-- If the initial distance fails and the next passes, the latter is least on the ladder. -/
theorem first_admissible_step (d : ℕ) (ok : ℕ → Prop)
    (fails : ¬ ok d) (passes : ok (d + 2)) :
    IsLeast {j | (∃ n : ℕ, j = d + 2 * n) ∧ ok j} (d + 2) := by
  constructor
  · exact ⟨⟨1, by omega⟩, passes⟩
  · rintro j ⟨⟨n, rfl⟩, hj⟩
    cases n with
    | zero => exact (fails (by simpa using hj)).elim
    | succ n => omega

/-- A positive number of spills saves area when a cold slot costs less than a hot patch. -/
theorem spill_hot_to_cold_saving (d k : ℕ) (hk : 0 < k) (c : ℚ)
    (hc : c < 2 * ((d : ℚ) + 1) ^ 2) :
    2 * ((d : ℚ) + 1) ^ 2 * k - c * k = (2 * ((d : ℚ) + 1) ^ 2 - c) * k ∧
    0 < (2 * ((d : ℚ) + 1) ^ 2 - c) * k :=
  ⟨by ring, mul_pos (sub_pos.mpr hc) (by exact_mod_cast hk)⟩

/-- Twelve spills fill the spare slots exactly. A thirteenth requires another cold
block, which costs 65,656 sites more than all thirteen hot patches saved. -/
theorem spill_fixed_block_twelve_vs_thirteen :
    coldInputWidth 1024 16 = 1152 ∧
    coldInputWidth 1024 16 + 12 = 1164 ∧ coldInputWidth 1024 16 + 12 = 6 * 194 ∧
    (coldInputWidth 1024 16 + 12 + 193) / 194 = 6 ∧ 12 * patch 25 = 16224 ∧
    coldInputWidth 1024 16 + 13 = 1165 ∧ 6 * 194 < coldInputWidth 1024 16 + 13 ∧
    (coldInputWidth 1024 16 + 13 + 193) / 194 = 7 ∧
    patch 25 = 1352 ∧ 289 * patch 11 = 83232 ∧
    289 * patch 11 - 13 * patch 25 = 65656 := by
  decide

/-- Floor for whole fixed blocks, 152 hot patches, 54 workspace patches and at least
one twelve-patch factory, under the stated distance and capacity assumptions. -/
theorem six_block_area_floor {e blocks dc dh dx F : ℕ}
    (he : 970 < e) (cover : e ≤ blocks * 194)
    (hc : 11 ≤ dc) (hh : 22 ≤ dh) (hx : 22 ≤ dx) (hf : 1 ≤ F) :
    730036 ≤ blocks * 289 * patch dc + 152 * patch dh + (54 + 12 * F) * patch dx := by
  have hb : 6 ≤ blocks := by omega
  have mono {a b : ℕ} (h : a ≤ b) : patch a ≤ patch b := by
    unfold patch
    gcongr
  calc
    730036 = 6 * 289 * patch 11 + 152 * patch 22 + (54 + 12 * 1) * patch 22 := by decide
    _ ≤ _ := by gcongr <;> first | assumption | exact mono (by assumption)

/-- Cold, hot and compute area totals for the fixed, rectangular and square families,
with the alternative hot budgets, ten-year sensitivity cases and comparison thresholds. -/
theorem area_certificates :
    ([(582624, 160816, 145152), (499392, 160816, 95220), (499392, 160816, 76032),
      (499392, 160816, 69828), (512746, 175104, 145152), (468000, 160816, 95220),
      (440064, 160816, 95220), (434304, 160816, 95220), (423072, 160816, 95220),
      (508032, 175104, 145152), (462722, 160816, 95220), (422208, 160816, 107916),
      (422208, 160816, 95220), (422208, 160816, 89856)] : List (ℕ × ℕ × ℕ)).map
      (fun (cold, hot, compute) => cold + hot + compute) =
      [888592, 755428, 736240, 730036, 833002, 724036, 696100, 690340, 679108,
       828288, 718758, 690940, 678244, 672880] ∧
    4 * 21 ^ 2 * patch 11 + (131 + 126) * patch 25 = 855496 ∧
    (25 ^ 2 + 29 ^ 2) * patch 11 + 152 * patch 22 + 78 * patch 23 = 672880 ∧
    (25 ^ 2 + 29 ^ 2) * patch 11 + 152 * patch 22 + 78 * patch 22 = 665548 ∧
    (434016 + 160816 + 82524 : ℕ) = 677356 ∧
    (3 * 195 + 4 * 221) * patch 11 + (152 + 90) * patch 22 = 679108 ∧
    6 * 289 * patch 11 + (131 + 126) * patch 25 = 846856 ∧
    7 * 289 * patch 11 + (131 + 126) * patch 25 = 930088 ∧
    (650000 : ℕ) < 665548 ∧ (665548 : ℕ) < 672880 ∧ (672880 : ℕ) < 677356 ∧
    (677356 : ℕ) < 679108 ∧ (679108 : ℕ) < 730036 ∧ (730036 : ℕ) < 750000 ∧
    (750000 : ℕ) < 897864 ∧ (897864 : ℕ) < 930088 := by
  decide

/-- Four 20 × 20 square yokes on the 152-hot budget. The failure bound charges a
12.07-hour shot. At most three failures leave nine clean shots from twelve independent
draws. The runtime bound charges 1,000 classical seconds per pool and a 99% decoder. -/
theorem four_square_week :
    4 * (20 ^ 2 - 4 * 20 + 2 : ℕ) = 1288 ∧ coldInputWidth 1024 8 ≤ 1288 ∧
    4 * 21 ^ 2 * patch 11 + (152 + 126) * patch 25 = 883888 ∧
    (43452000000 : ℚ) * ((152 + 126) / (40 * (7 / 2 : ℚ) ^ 25) +
      4 * 5544 ^ 3 * 400 ^ 2 / (50000 * 150 ^ 11)) + 1 / 80 +
      706521740 * 28 / (10 : ℚ) ^ 14 < 13 / 100 ∧
    (94 / 100 : ℚ) < (87 / 100 : ℚ) ^ 12 + 12 * (13 / 100) * (87 / 100) ^ 11 +
      66 * (13 / 100) ^ 2 * (87 / 100) ^ 10 + 220 * (13 / 100) ^ 3 * (87 / 100) ^ 9 ∧
    (12 * (1207 / 100 : ℚ) / 24 + 1000 / 86400) / ((99 / 100) * (94 / 100)) < 13 / 2 := by
  norm_num [patch, coldInputWidth]

end ShorResearch.Strict2dRsa2048ParetoBounds
