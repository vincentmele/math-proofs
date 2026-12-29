/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244d_numt`, Prove2Me theorem 3ad99f2c-6483-5713-b02d-e47300bda06f
  https://prove2.me/theorems/3ad99f2c-6483-5713-b02d-e47300bda06f
Submission 4e1f32c4-4336-4c58-9905-2119f57a1f2e by vincentmele,
  submitted 2026-12-27 01:46 UTC, accepted 2026-12-27 01:48 UTC.
Statement by vincentmele, published 2026-12-27 01:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244d_numt`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib


theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244d_numt (κ m n' : ℕ) (η D : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hn' : 1 ≤ n')
    (hm2 : (m : ℝ) ^ 2 ≤ 5 * η ^ 2 * n') (hD : 0 ≤ D)
    (h : 40 * Real.exp 2 * ((κ : ℝ) + 1) * Real.sqrt m * D * (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) ≤ 1) :
    40 * ((κ : ℝ) + 1) * D * Real.sqrt m *
      ((3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
        Real.exp (4 / 3 * ((m : ℝ) / n') * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n'))) ≤ 1 := by
  have hn : (0 : ℝ) < n' := by exact_mod_cast hn'
  have hη2 : η ^ 2 ≤ 1 / 16 := by nlinarith
  have h1 : 4 / 3 * ((m : ℝ) / n') * m ≤ 1 := by
    have : 4 / 3 * ((m : ℝ) / n') * m = 4 / 3 * ((m : ℝ) ^ 2 / n') := by ring
    rw [this]
    have h2 : (m : ℝ) ^ 2 / n' ≤ 5 * η ^ 2 := by rw [div_le_iff₀ hn]; exact hm2
    nlinarith
  have h2 : (m : ℝ) ^ 2 / (5 * η ^ 2 * n') ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hm2
  have hexp : Real.exp (4 / 3 * ((m : ℝ) / n') * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n')) ≤ Real.exp 2 :=
    Real.exp_le_exp.2 (by linarith)
  have hz : 0 ≤ (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) := zpow_nonneg (by linarith) _
  have hc : 0 ≤ 40 * ((κ : ℝ) + 1) * D * Real.sqrt m := by positivity
  calc 40 * ((κ : ℝ) + 1) * D * Real.sqrt m *
        ((3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
          Real.exp (4 / 3 * ((m : ℝ) / n') * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n')))
      ≤ 40 * ((κ : ℝ) + 1) * D * Real.sqrt m *
        ((3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) * Real.exp 2) := by gcongr
    _ = 40 * Real.exp 2 * ((κ : ℝ) + 1) * Real.sqrt m * D * (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) := by ring
    _ ≤ 1 := h
