/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246x_tail`, Prove2Me theorem f523b9f6-e84f-50fd-9df2-d1b472a24584
  https://prove2.me/theorems/f523b9f6-e84f-50fd-9df2-d1b472a24584
Statement by vincentmele, published 2026-12-30 00:31 UTC.
Proof used: accepted submission 68cc71fd-af48-4549-b910-5edc686389b6 by vincentmele,
  submitted 2026-12-30 00:35 UTC, accepted 2026-12-30 00:36 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246x_tail.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_tail`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246x_tail

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_tail {ι : Type} (P S : Finset ι) (J m : ℕ) (hmJ : m ≤ J) :
    (((P.powersetCard J).filter fun P₀ => (P₀ ∩ S).card < m).card : ℝ) ≤
      (J.choose m : ℝ) * (((P \ S).card : ℝ) / P.card) ^ (J - m) * ((P.powersetCard J).card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_tail

end LarsenShiftedCarmichael
