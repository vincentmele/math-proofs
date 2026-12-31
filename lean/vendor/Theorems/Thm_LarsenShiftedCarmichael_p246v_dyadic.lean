/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246v_dyadic`, Prove2Me theorem 95104d51-8541-5930-b54e-6e530b6c6cec
  https://prove2.me/theorems/95104d51-8541-5930-b54e-6e530b6c6cec
Statement by vincentmele, published 2026-12-29 21:21 UTC.
Proof used: accepted submission c0819459-c994-4ed4-813a-f3521520eb16 by vincentmele,
  submitted 2026-12-29 21:22 UTC, accepted 2026-12-29 21:23 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246v_dyadic.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_dyadic`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246v_dyadic

namespace LarsenShiftedCarmichael

theorem p246v_dyadic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q X₀ X₁ : ℝ, 2 ≤ X₀ → X₀ ≤ X₁ → Q ^ 6 ≤ X₀ →
      vaughanSum Q 0 X₁ 0 (fun X' => 1 / max X' X₀) ≤
        C * (1 + Real.log (X₁ / X₀)) * Real.log X₁ ^ 4 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_dyadic

end LarsenShiftedCarmichael
