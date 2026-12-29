/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ArtinPrimitiveRoots.mertens_product`, Prove2Me theorem fe3358fb-cb55-41dd-b18d-946e48527d97
  https://prove2.me/theorems/fe3358fb-cb55-41dd-b18d-946e48527d97
Statement by dbenbenn, published 2026-10-08 09:27 UTC.
Proof used: accepted submission 584271d4-3eca-4590-8f1e-6dc4c721ef0e by dbenbenn,
  submitted 2026-10-08 10:57 UTC, accepted 2026-10-08 10:59 UTC;
  its module is `vendor/Proofs/Sol_ArtinPrimitiveRoots_mertens_product.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 09:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_mertens_product`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinSieve
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_mertens_product

namespace ArtinPrimitiveRoots

open Real Filter Topology

theorem mertens_product :
    Tendsto (fun y : ℝ => mertensProduct y * log y) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_mertens_product

end ArtinPrimitiveRoots
