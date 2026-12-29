/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ArtinPrimitiveRoots.bombieri_vinogradov`, Prove2Me theorem dbd3ab85-7d0a-428f-82a1-40ed9790e616
  https://prove2.me/theorems/dbd3ab85-7d0a-428f-82a1-40ed9790e616
Statement by dbenbenn, published 2026-10-08 09:27 UTC.
Proof used: accepted submission a5d4e8ee-ec45-4da4-b776-0021a44ae312 by dbenbenn,
  submitted 2026-10-08 16:44 UTC, accepted 2026-10-08 20:46 UTC;
  its module is `vendor/Proofs/Sol_ArtinPrimitiveRoots_bombieri_vinogradov.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 09:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_bombieri_vinogradov`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinSieve
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_bombieri_vinogradov

namespace ArtinPrimitiveRoots

open Real

theorem bombieri_vinogradov (A' η : ℝ) (hA' : 0 < A') (hη : 0 < η) :
    ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η)⌉₊).filter (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η)),
          |(primeCountingAP Y q (v q) : ℝ) - logIntegral Y / Nat.totient q| ≤
        C * (Y * log Y ^ (-A')) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_bombieri_vinogradov

end ArtinPrimitiveRoots
