/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_pm_basic`, Prove2Me theorem 6bccb479-e747-5a58-aaa0-f20927e0259e
  https://prove2.me/theorems/6bccb479-e747-5a58-aaa0-f20927e0259e
Statement by vincentmele, published 2026-12-30 00:42 UTC.
Proof used: accepted submission 68b30ca7-f51f-4d5b-9cdb-0ed7888cac75 by vincentmele,
  submitted 2026-12-30 01:01 UTC, accepted 2026-12-30 01:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_pm_basic.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_pm_basic`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_pm_basic

namespace LarsenShiftedCarmichael

theorem p246r_pm_basic {α : Type*} [DecidableEq α] (Γ : Finset α) (p : α → ℝ) :
    ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) = 1 ∧
    ∀ (B : Finset α), B ⊆ Γ → ∀ (g : Finset α → ℝ), (∀ S, g S = g (S \ B)) →
      ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * (if B ⊆ S then g S else 0) =
        (∏ a ∈ B, p a) * ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * g S := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_pm_basic

end LarsenShiftedCarmichael
