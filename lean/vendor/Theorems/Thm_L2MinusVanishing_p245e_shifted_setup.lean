/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_shifted_setup`, Prove2Me theorem add2a4c1-8870-5483-8ff9-b08e1036f24d
  https://prove2.me/theorems/add2a4c1-8870-5483-8ff9-b08e1036f24d
Statement by vincentmele, published 2026-12-27 01:41 UTC.
Proof used: accepted submission b8a02092-29a0-45b5-af28-bb75ff353e2e by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_shifted_setup.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_shifted_setup`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_shifted_setup

namespace L2MinusVanishing

theorem p245e_shifted_setup :
    VanishesOff {p : ℕ | 5 ≤ p} omegaShifted ∧ Omega1 omegaShifted 2 ∧
      (∀ t z : ℝ, siftedCount (shiftedSeq t) {p : ℕ | 5 ≤ p} z = Ssifted t z) ∧
      (∀ z : ℝ, sieveW omegaShifted z = Vprod z) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_shifted_setup

end L2MinusVanishing
