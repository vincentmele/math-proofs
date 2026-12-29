/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ArtinPrimitiveRoots.psi_large_conductor_bound`, Prove2Me theorem b17838ac-829a-4f78-96b1-3156bd543062
  https://prove2.me/theorems/b17838ac-829a-4f78-96b1-3156bd543062
Statement by dbenbenn, published 2026-10-08 16:42 UTC.
Proof used: accepted submission 3c1df7ca-e80b-4ec1-b664-87f4bd23e0e0 by dbenbenn,
  submitted 2026-10-08 16:47 UTC, accepted 2026-10-08 16:54 UTC;
  its module is `vendor/Proofs/Sol_ArtinPrimitiveRoots_psi_large_conductor_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 16:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_large_conductor_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_psi_large_conductor_bound

namespace ArtinPrimitiveRoots

open Finset Real

theorem psi_large_conductor_bound (A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η) →
      ∑ d ∈ Ioc R (2 * R), (1 / (d.totient : ℝ)) * ∑ χ ∈ primChars d, ‖psiChar χ X‖
        ≤ C * X * (log X ^ 4 / R + log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_large_conductor_bound

end ArtinPrimitiveRoots
