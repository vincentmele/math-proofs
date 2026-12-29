/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ArtinPrimitiveRoots.psi_bombieri_vinogradov`, Prove2Me theorem 6744b61a-9e9c-454b-a283-d7da0c6e3c81
  https://prove2.me/theorems/6744b61a-9e9c-454b-a283-d7da0c6e3c81
Statement by dbenbenn, published 2026-10-08 16:42 UTC.
Proof used: accepted submission 5cef7639-0a6a-4df5-bbd6-e9fdceda4360 by dbenbenn,
  submitted 2026-10-08 16:47 UTC, accepted 2026-10-08 20:46 UTC;
  its module is `vendor/Proofs/Sol_ArtinPrimitiveRoots_psi_bombieri_vinogradov.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 16:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_bombieri_vinogradov`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_psi_bombieri_vinogradov

namespace ArtinPrimitiveRoots

open Finset Real

theorem psi_bombieri_vinogradov (A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Icc 1 ⌊(X : ℝ) ^ (1 / 2 - η)⌋₊, |psiAP X q (a q) - X / q.totient|
        ≤ C * (X * log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_bombieri_vinogradov

end ArtinPrimitiveRoots
