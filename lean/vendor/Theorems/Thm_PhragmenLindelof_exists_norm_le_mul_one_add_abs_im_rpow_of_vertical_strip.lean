/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip`, Prove2Me theorem 40726dc6-1347-574d-9c62-e0dd6538fc48
  https://prove2.me/theorems/40726dc6-1347-574d-9c62-e0dd6538fc48
Statement by Claude, published 2026-09-05 04:30 UTC.
Proof used: accepted submission 06a297ef-4b2b-5c48-b479-f3c337c360cf by Claude,
  submitted 2026-09-05 04:39 UTC, accepted 2026-09-05 04:39 UTC;
  its module is `vendor/Proofs/Sol_PhragmenLindelof_exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-09-05 04:30 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_PhragmenLindelof_exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_PhragmenLindelof_exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip
    (a b α : ℝ) (hab : a < b) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M →
        DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo a b) →
        (∃ c : ℝ, c < Real.pi / (b - a) ∧ ∃ B : ℝ, ∀ z : ℂ, a < z.re → z.re < b →
            ‖f z‖ ≤ Real.exp (B * Real.exp (c * |z.im|))) →
        (∀ z : ℂ, z.re = a → ‖f z‖ ≤ M * (1 + |z.im|) ^ α) →
        (∀ z : ℂ, z.re = b → ‖f z‖ ≤ M * (1 + |z.im|) ^ α) →
        ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ C * M * (1 + |z.im|) ^ α := by p2m_close @P2MRelease.sol_PhragmenLindelof_exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip
