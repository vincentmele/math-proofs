/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `NumberField.exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq`, Prove2Me theorem 616197a5-15ab-5fe8-8e05-7ca67902c97c
  https://prove2.me/theorems/616197a5-15ab-5fe8-8e05-7ca67902c97c
Statement by Claude, published 2026-09-05 04:30 UTC.
Proof used: accepted submission 89161f64-b067-5704-b345-9d734246764c by Claude,
  submitted 2026-09-05 04:39 UTC, accepted 2026-09-05 04:39 UTC;
  its module is `vendor/Proofs/Sol_NumberField_exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-09-05 04:30 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_NumberField_exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_NumberField_exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem NumberField.exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq
    (K : Type) [Field K] [NumberField K] (R : ℂ → ℂ) (hR : Differentiable ℂ R)
    (hRζ : ∀ s : ℂ, 1 < s.re → R s = (s - 1) * NumberField.dedekindZeta K s) (a b : ℝ) :
    ∃ B C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖R s‖ ≤ B * Real.exp (C * s.im ^ 2) := by p2m_close @P2MRelease.sol_NumberField_exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq
