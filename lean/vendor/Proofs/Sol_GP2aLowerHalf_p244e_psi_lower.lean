/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244e_psi_lower`, Prove2Me theorem 82964e10-673d-591d-bd32-fce0295176ab
  https://prove2.me/theorems/82964e10-673d-591d-bd32-fce0295176ab
Submission 48b767c3-8e0f-4218-a1bd-f34c1007af07 by vincentmele,
  submitted 2026-12-27 13:07 UTC, accepted 2026-12-27 13:09 UTC.
Statement by vincentmele, published 2026-12-27 12:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244e_psi_lower`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

/-- Hypothesis M gives `ψ(Y; d, 1) ≥ Y/(2d)` for `d ≤ Y^θ`, `θ < 1`, `Y` large -/
private theorem p244e_psi_lower_aux (hM : HypothesisM) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ Y₁ : ℝ, 2 ≤ Y₁ ∧ ∀ Y : ℝ, Y₁ ≤ Y → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y ^ θ →
      Y / (2 * d) ≤ psiAP Y d 1 := by
  have hq : 0 < (1 - θ) / 4 := by linarith
  obtain ⟨C, hC⟩ := hM ((1 - θ) / 4) hq
  refine ⟨max 2 ((2 * |C| + 2) ^ (4 / (1 - θ))), le_max_left _ _, ?_⟩
  intro Y hY d hd hdY
  have hθne : 1 - θ ≠ 0 := by intro h; linarith
  have hY2 : 2 ≤ Y := (le_max_left _ _).trans hY
  have hY1 : 1 < Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hCY : 2 * |C| + 2 ≤ Y ^ ((1 - θ) / 4) := by
    have h1 : (2 * |C| + 2) ^ (4 / (1 - θ)) ≤ Y := (le_max_right _ _).trans hY
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ (1 - θ) / 4 by linarith)
    rwa [← Real.rpow_mul (by positivity), show 4 / (1 - θ) * ((1 - θ) / 4) = 1 by field_simp,
      Real.rpow_one] at h2
  have hdY' : (d : ℝ) < Y := by
    have : Y ^ θ < Y ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hY1 hθ₁
    rw [Real.rpow_one] at this
    linarith
  have hb := hC Y d 1 hd hdY' (Nat.coprime_one_left d)
  have hφ : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hφ0 : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.2 hd
  have h1 : Y / d ≤ Y / (Nat.totient d : ℝ) := div_le_div_of_nonneg_left hY0.le hφ0 hφ
  set r : ℝ := Real.sqrt (Y / d) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrr : r * r = Y / d := Real.mul_self_sqrt (by positivity)
  -- r ≥ Y^((1-θ)/2)
  have hr1 : Y ^ ((1 - θ) / 2) ≤ r := by
    rw [hr]
    apply Real.le_sqrt_of_sq_le
    have e : (Y ^ ((1 - θ) / 2)) ^ 2 = Y ^ (1 - θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; congr 1; push_cast; ring
    rw [e]
    rw [le_div_iff₀ hd0]
    calc Y ^ (1 - θ) * d ≤ Y ^ (1 - θ) * Y ^ θ := by gcongr
      _ = Y := by rw [← Real.rpow_add hY0]; simp
  have hsplit : Y ^ ((1 - θ) / 2) = Y ^ ((1 - θ) / 4) * Y ^ ((1 - θ) / 4) := by
    rw [← Real.rpow_add hY0]; congr 1; ring
  have hYpos : 0 < Y ^ ((1 - θ) / 4) := Real.rpow_pos_of_pos hY0 _
  -- C * r * Y^ε ≤ r^2 / 2
  have h2 : C * r * Y ^ ((1 - θ) / 4) ≤ r * r / 2 := by
    have : 2 * C * Y ^ ((1 - θ) / 4) ≤ r := by
      have hC1 : 2 * C ≤ Y ^ ((1 - θ) / 4) := by
        have := le_abs_self C; linarith
      calc 2 * C * Y ^ ((1 - θ) / 4) ≤ Y ^ ((1 - θ) / 4) * Y ^ ((1 - θ) / 4) :=
            mul_le_mul_of_nonneg_right hC1 hYpos.le
        _ = Y ^ ((1 - θ) / 2) := hsplit.symm
        _ ≤ r := hr1
    nlinarith
  have h3 := (abs_le.1 hb).1
  have h4 : Y / (2 * d) = r * r / 2 / 1 := by rw [hrr]; field_simp
  rw [h4]
  have : C * Real.sqrt (Y / d) * Y ^ ((1 - θ) / 4) = C * r * Y ^ ((1 - θ) / 4) := by rw [hr]
  linarith

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244e_psi_lower (hM : HypothesisM) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ Y₁ : ℝ, 2 ≤ Y₁ ∧ ∀ Y : ℝ, Y₁ ≤ Y → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y ^ θ →
      Y / (2 * d) ≤ psiAP Y d 1 :=
  p244e_psi_lower_aux hM θ hθ₀ hθ₁
