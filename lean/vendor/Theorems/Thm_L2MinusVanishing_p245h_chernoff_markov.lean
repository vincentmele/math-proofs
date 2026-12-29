/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245h_chernoff_markov`, Prove2Me theorem 0a7e7149-27a1-596c-9cc4-6689fc25d5a1
  https://prove2.me/theorems/0a7e7149-27a1-596c-9cc4-6689fc25d5a1
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Proof used: accepted submission 85d3113c-c81f-4cc3-adcb-949f33cd158e by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245h_chernoff_markov.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245h_chernoff_markov`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245h_chernoff_markov

namespace L2MinusVanishing

open Classical in
theorem p245h_chernoff_markov (Y w c : ℝ) (hw : 0 ≤ w) (hc : 0 < c) :
    ∑ R ∈ (primesIcc5 Y).powerset, (if VR R < c then rhoR Y R else 0) ≤
      c ^ w * ∏ ℓ ∈ primesIcc5 Y, (1 + (((1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) - 1) / ℓ)) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245h_chernoff_markov

end L2MinusVanishing
