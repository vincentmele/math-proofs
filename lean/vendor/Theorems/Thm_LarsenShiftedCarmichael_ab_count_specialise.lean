/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.ab_count_specialise`, Prove2Me theorem 42b0f8b4-1181-55f0-9c3e-d2fd13eff6ef
  https://prove2.me/theorems/42b0f8b4-1181-55f0-9c3e-d2fd13eff6ef
Statement by vincentmele, published 2026-12-31 02:26 UTC.
Proof used: accepted submission 8e38b7e2-8331-4741-be50-b7f8bdf18636 by vincentmele,
  submitted 2026-12-31 02:43 UTC, accepted 2026-12-31 02:44 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_ab_count_specialise.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_count_specialise`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Definitions.Def_LarsenShiftedCarmichaelLC
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_ab_count_specialise

namespace LarsenShiftedCarmichael

theorem ab_count_specialise (a b : ℤ) (hb : Odd b) (m : ℕ) (r : ℤ) (x : ℝ) :
    (abCountAP a b 0 1 x : ℝ) = ABCarmichael.countPrimeTo a b (2 * b) x ∧
    abCountAP 1 1 r m x = carmichaelCountAP r m x ∧ abCountAP (-1) (-1) r m x = lcCountAP r m x := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_count_specialise

end LarsenShiftedCarmichael
