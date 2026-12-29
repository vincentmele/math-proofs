/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.supplyOne_to_supply`, Prove2Me theorem be71ec75-f112-5dbb-9435-af9144b5da5a
  https://prove2.me/theorems/be71ec75-f112-5dbb-9435-af9144b5da5a
Statement by vincentmele, published 2026-12-22 21:22 UTC.
Proof used: accepted submission 81201131-2189-4cbd-9859-97af2353d39d by vincentmele,
  submitted 2026-12-22 22:30 UTC, accepted 2026-12-22 22:31 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_supplyOne_to_supply.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_supplyOne_to_supply`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_supplyOne_to_supply
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem supplyOne_to_supply (θ : ℝ) (h : SupplyOne θ) : ABCarmichael.Supply 1 1 1 θ := by
  p2m_close @P2MRelease.sol_CarmichaelShort_supplyOne_to_supply

end CarmichaelShort
