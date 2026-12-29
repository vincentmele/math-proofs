/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.count_at_one_scale`, Prove2Me theorem 4ec79cee-89f6-5a08-b390-be76e4acef25
  https://prove2.me/theorems/4ec79cee-89f6-5a08-b390-be76e4acef25
Submission 20763f88-db9e-4d61-acc8-b9aba408fdd3 by vincentmele,
  submitted 2026-12-27 02:21 UTC, accepted 2026-12-27 02:23 UTC.
Statement by vincentmele, published 2026-12-26 21:15 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:23 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_count_at_one_scale`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_GP2aLowerHalf_core_count
import Theorems.Thm_GP2aLowerHalf_large_scales_admissible

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_count_at_one_scale (hGRH : ABCarmichael.GRHStatement) (B : ℝ) (hB : 2 < B) (hVS : VS B)
    (τ : ℝ) (hτ : 0 < τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Ystar : ℝ, ∀ Y : ℝ, Ystar ≤ Y → ∀ R : ℕ,
      Real.log Y ^ (B - 1 + τ) ≤ (R : ℝ) → (R : ℝ) ≤ Real.log Y ^ (1 / τ) →
        Y ^ ((1 - 1 / B - ε) * R) ≤ ((ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y R).ncard : ℝ) := by
  obtain ⟨C₁, X₀, hC₁, hcore⟩ := core_count hGRH
  set ε' : ℝ := min ε (1 / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  obtain ⟨Ys, hYs⟩ := large_scales_admissible C₁ X₀ hC₁ B τ ε' hB hτ hε'0 hε'1 hVS
  refine ⟨max Ys 1, fun Y hY R hR1 hR2 => ?_⟩
  have hYs' : Ys ≤ Y := le_trans (le_max_left _ _) hY
  have hY1 : 1 ≤ Y := le_trans (le_max_right _ _) hY
  have h := hcore B τ ε' Y hB hτ hε'0 hε'1 (hYs Y hYs') R hR1 hR2
  refine le_trans ?_ h
  apply Real.rpow_le_rpow_of_exponent_le hY1
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith
