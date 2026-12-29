/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245a_jacobi_factor`, Prove2Me theorem bc7f4566-63dd-5ad0-b508-36762239eb98
  https://prove2.me/theorems/bc7f4566-63dd-5ad0-b508-36762239eb98
Statement by vincentmele, published 2026-12-27 01:18 UTC.
Proof used: accepted submission 68843831-dd9c-4da9-8fc7-c5ff99aa7948 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245a_jacobi_factor.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:18 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_jacobi_factor`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245a_jacobi_factor
open Polynomial

namespace L2MinusVanishing

theorem p245a_jacobi_factor (a : ℤ) (n : ℕ) (hn : n ≠ 0) :
    jacobiSym a n = ∏ p ∈ n.primeFactors, jacobiSym a p ^ n.factorization p := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_jacobi_factor

end L2MinusVanishing
