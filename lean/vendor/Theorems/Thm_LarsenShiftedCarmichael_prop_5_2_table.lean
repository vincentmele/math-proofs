/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.prop_5_2_table`, Prove2Me theorem f19f9960-fdde-5aa4-a7e3-e8f01c3e6daa
  https://prove2.me/theorems/f19f9960-fdde-5aa4-a7e3-e8f01c3e6daa
Statement by vincentmele, published 2026-12-27 00:34 UTC.
Proof used: accepted submission 7e301543-ae7f-4315-8920-b0ba1461ec6e by vincentmele,
  submitted 2026-12-28 01:24 UTC, accepted 2026-12-28 01:25 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_prop_5_2_table.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 00:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_5_2_table`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_prop_5_2_table

namespace LarsenShiftedCarmichael

theorem prop_5_2_table :
    (∀ t ∈ multiplierTable, AdmissibleMultiplier t.1 t.2.1 t.2.2) ∧
    (∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → |b| ≤ 1000 → ∃ P : ℕ, (a, b, P) ∈ multiplierTable) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_5_2_table

end LarsenShiftedCarmichael
