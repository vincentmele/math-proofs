/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_4_5_kappa_limit`, Prove2Me theorem f9e4fade-a022-59b0-a6c5-d3291c148639
  https://prove2.me/theorems/f9e4fade-a022-59b0-a6c5-d3291c148639
Statement by vincentmele, published 2026-12-26 20:40 UTC.
Proof used: accepted submission 2c3ba70f-56f7-46f8-a11a-7882471369ec by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:08 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_4_5_kappa_limit.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_5_kappa_limit`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_4_5_kappa_limit

namespace L2MinusVanishing

open Filter Topology

theorem lemma_4_5_kappa_limit :
    Tendsto (fun z : ℝ => Real.log z ^ 2 * Vprod z) atTop (𝓝 kappa0) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_5_kappa_limit

end L2MinusVanishing
