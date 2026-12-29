/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.kappa0_bounds`, Prove2Me theorem a596f99c-e8e0-5e80-a048-964f35093545
  https://prove2.me/theorems/a596f99c-e8e0-5e80-a048-964f35093545
Statement by vincentmele, published 2026-12-26 20:40 UTC.
Proof used: accepted submission cf29aa34-8807-4737-b5cb-38433ef6bc2c by vincentmele,
  submitted 2026-12-27 02:04 UTC, accepted 2026-12-27 02:09 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_kappa0_bounds.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_kappa0_bounds`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_kappa0_bounds

namespace L2MinusVanishing

theorem kappa0_bounds : (1.8 : ℝ) < kappa0 ∧ kappa0 < 1.81 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_kappa0_bounds

end L2MinusVanishing
