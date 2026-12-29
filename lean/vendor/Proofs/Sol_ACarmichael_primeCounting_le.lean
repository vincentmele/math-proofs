/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ACarmichael.primeCounting_le`, Prove2Me theorem 4201c475-f42e-57d2-8984-a2164c09553b
  https://prove2.me/theorems/4201c475-f42e-57d2-8984-a2164c09553b
Submission 6395a7cf-5968-4c8b-bbd4-6438f5145aae by vincentmele,
  submitted 2026-12-22 15:59 UTC, accepted 2026-12-22 15:59 UTC.
Statement by vincentmele, published 2026-12-22 15:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 15:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ACarmichael_primeCounting_le`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology


theorem _root_.P2MRelease.sol_ACarmichael_primeCounting_le : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
    (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ C * y / Real.log y := by
  refine ⟨2 * Real.log 4 + 2, by positivity, fun y hy => ?_⟩
  have hy1 : 1 < y := by linarith
  have h := Chebyshev.pi_le_log4_mul_div hy1
  have hlog : 0 < Real.log y := Real.log_pos hy1
  have hs : 0 < √y := Real.sqrt_pos.mpr (by linarith)
  have hlogs : Real.log √y = Real.log y / 2 := by
    rw [Real.log_sqrt (by linarith)]
  rw [hlogs] at h
  have h1 : Real.log 4 * y / (Real.log y / 2) = 2 * Real.log 4 * y / Real.log y := by
    field_simp
  rw [h1] at h
  have h2 : √y ≤ 2 * y / Real.log y := by
    rw [le_div_iff₀ hlog]
    have := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by linarith)] at this
    have hy2 : y = √y * √y := (Real.mul_self_sqrt (by linarith)).symm
    nlinarith
  have h3 : (2 * Real.log 4 + 2) * y / Real.log y = 2 * Real.log 4 * y / Real.log y + 2 * y / Real.log y := by
    ring
  rw [h3]; linarith
