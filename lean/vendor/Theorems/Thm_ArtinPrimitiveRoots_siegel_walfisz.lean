/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ArtinPrimitiveRoots.siegel_walfisz`, Prove2Me theorem 821f2b17-0a65-4c7b-a7da-9a5ebf37c3fb
  https://prove2.me/theorems/821f2b17-0a65-4c7b-a7da-9a5ebf37c3fb
Statement by dbenbenn, published 2026-10-08 09:27 UTC.
Proof used: accepted submission 036be4d5-4c6b-41b3-b0f8-53f574da7890 by dbenbenn,
  submitted 2026-10-08 20:33 UTC, accepted 2026-10-08 20:46 UTC;
  its module is `vendor/Proofs/Sol_ArtinPrimitiveRoots_siegel_walfisz.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 09:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_siegel_walfisz`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinSieve
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_siegel_walfisz

namespace ArtinPrimitiveRoots

open Real

theorem siegel_walfisz (A N : ℝ) (hA : 0 < A) (hN : 0 < N) :
    ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ log Y ^ N →
      ∀ v : ℕ, Nat.Coprime v q →
        |(primeCountingAP Y q v : ℝ) - logIntegral Y / Nat.totient q| ≤
          C * (Y * log Y ^ (-A)) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_siegel_walfisz

end ArtinPrimitiveRoots
