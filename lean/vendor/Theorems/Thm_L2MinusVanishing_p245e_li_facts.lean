/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_li_facts`, Prove2Me theorem 3cf73688-62ff-5290-bb0a-67e0a52d6031
  https://prove2.me/theorems/3cf73688-62ff-5290-bb0a-67e0a52d6031
Statement by vincentmele, published 2026-12-27 01:42 UTC.
Proof used: accepted submission c6842b2c-987e-4d46-9a17-c84c25da2be1 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_li_facts.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_li_facts`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_li_facts

namespace L2MinusVanishing

theorem p245e_li_facts : ∃ t₂ : ℝ, 2 ≤ t₂ ∧ ∀ t : ℝ, t₂ ≤ t →
    1 ≤ Real.log (li t / 2) ∧ li t / 2 ≤ t ∧ Real.log t / 2 ≤ Real.log (li t / 2) ∧
      t ≤ 8 * (li t / 2 * Real.log (li t / 2)) ∧ t ≤ 4 * (li t / 2) * Real.log t := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_li_facts

end L2MinusVanishing
