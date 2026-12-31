/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246m_pnt`, Prove2Me theorem 25eea60d-44d0-5db6-8a4d-158ebdcc98cb
  https://prove2.me/theorems/25eea60d-44d0-5db6-8a4d-158ebdcc98cb
Submission ef674dae-5160-46fa-98b1-6f8b430ff86f by vincentmele,
  submitted 2026-12-29 17:46 UTC, accepted 2026-12-29 17:48 UTC.
Statement by vincentmele, published 2026-12-29 17:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_pnt`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_bombieri_vinogradov

open Filter Topology

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_pnt (A : ℕ) :
    ∃ C W₀ : ℝ, ∀ w : ℝ, W₀ ≤ w →
      |(Nat.primeCounting ⌊w⌋₊ : ℝ) - ∫ t in (2 : ℝ)..w, 1 / Real.log t| ≤
        C * w / Real.log w ^ A := by
  obtain ⟨B, C₁, hB, hBV⟩ := ABCarmichael.bombieri_vinogradov ((A : ℝ) + 1) (by positivity)
  have hev : ∀ᶠ w : ℝ in atTop, 2 ≤ w ∧ Real.exp 1 ≤ w ∧ Real.log w ^ B ≤ w ^ ((1 : ℝ) / 2) := by
    have := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 2)).bound (c := 1) one_pos
    refine (eventually_ge_atTop 2).and ((eventually_ge_atTop (Real.exp 1)).and ?_)
    filter_upwards [this, eventually_gt_atTop 1] with Y hY hY1
    have h1 : 0 < Real.log Y := Real.log_pos hY1
    rw [Real.norm_of_nonneg (by positivity), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hY
    exact hY
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.1 hev
  refine ⟨max C₁ 0, W₀, fun w hw => ?_⟩
  obtain ⟨hw2, hwe, h2⟩ := hW₀ w hw
  have hwpos : 0 < w := by linarith
  have hL1 : 1 ≤ Real.log w := by rw [Real.le_log_iff_exp_le hwpos]; exact hwe
  have hLpos : 0 < Real.log w := by linarith
  have hLB : 0 < Real.log w ^ B := Real.rpow_pos_of_pos hLpos B
  have hrpow : Real.log w ^ (-B) = (Real.log w ^ B)⁻¹ := Real.rpow_neg hLpos.le B
  have hMge : 1 ≤ ⌊w ^ ((1 : ℝ) / 2) * Real.log w ^ (-B)⌋₊ := by
    rw [Nat.one_le_floor_iff, hrpow, ← div_eq_mul_inv, le_div_iff₀ hLB]; linarith
  have hBVY := hBV w hw2 (fun _ => w) (fun _ => 1) (fun _ => ⟨hw2, le_rfl⟩)
    (fun q => Nat.coprime_one_left q)
  set T : ℕ → ℝ := fun q =>
    |(((Finset.range (⌊w⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) -
      (∫ t in (2 : ℝ)..w, 1 / Real.log t) / (Nat.totient q : ℝ)| with hT
  have h1le : T 1 ≤ C₁ * w / Real.log w ^ ((A : ℝ) + 1) := by
    refine le_trans ?_ hBVY
    exact Finset.single_le_sum (f := T) (fun q _ => abs_nonneg _) (Finset.mem_Icc.2 ⟨le_rfl, hMge⟩)
  have hT1 : T 1 = |(Nat.primeCounting ⌊w⌋₊ : ℝ) - ∫ t in (2 : ℝ)..w, 1 / Real.log t| := by
    simp only [hT, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
      Nat.modEq_one, and_true]
    simp
  rw [← hT1]
  refine h1le.trans ?_
  have hLA : Real.log w ^ ((A : ℝ) + 1) = Real.log w ^ A * Real.log w := by
    rw [Real.rpow_add hLpos, Real.rpow_natCast, Real.rpow_one]
  rw [hLA]
  have hLA' : 0 < Real.log w ^ A := by positivity
  have : C₁ ≤ max C₁ 0 := le_max_left _ _
  rw [div_le_div_iff₀ (by positivity) hLA']
  have h3 : C₁ * w * Real.log w ^ A ≤ max C₁ 0 * w * (Real.log w ^ A * Real.log w) := by
    have h4 : 0 ≤ max C₁ 0 := le_max_right _ _
    calc C₁ * w * Real.log w ^ A ≤ max C₁ 0 * w * Real.log w ^ A := by gcongr
      _ ≤ max C₁ 0 * w * (Real.log w ^ A * Real.log w) := by
          have : Real.log w ^ A ≤ Real.log w ^ A * Real.log w :=
            le_mul_of_one_le_right hLA'.le hL1
          gcongr
  exact h3
