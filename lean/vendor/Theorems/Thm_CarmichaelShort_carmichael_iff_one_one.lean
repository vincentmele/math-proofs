/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.carmichael_iff_one_one`, Prove2Me theorem 0a7cd7d6-6492-5ff1-9ab1-f88644c34eed
  https://prove2.me/theorems/0a7cd7d6-6492-5ff1-9ab1-f88644c34eed
Statement by vincentmele, published 2026-12-22 21:22 UTC.
Proof used: accepted submission d859ad97-a51f-4aec-aa41-ee4ab879247b by vincentmele,
  submitted 2026-12-22 22:28 UTC, accepted 2026-12-22 22:29 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_carmichael_iff_one_one.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_carmichael_iff_one_one`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_carmichael_iff_one_one
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem carmichael_iff_one_one (n : ℕ) : IsCarmichael n ↔ ABCarmichael.IsABCarmichael 1 1 n := by
  p2m_close @P2MRelease.sol_CarmichaelShort_carmichael_iff_one_one

end CarmichaelShort
