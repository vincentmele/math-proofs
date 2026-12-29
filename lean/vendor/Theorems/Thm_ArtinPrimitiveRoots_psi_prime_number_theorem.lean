/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ArtinPrimitiveRoots.psi_prime_number_theorem`, Prove2Me theorem 602312bc-4b5d-419c-bc5f-dcb64e83f854
  https://prove2.me/theorems/602312bc-4b5d-419c-bc5f-dcb64e83f854
Statement by dbenbenn, published 2026-10-08 16:42 UTC.
Proof used: accepted submission 4233ea3d-04ef-409a-9b67-3a76b445e575 by dbenbenn,
  submitted 2026-10-08 16:44 UTC, accepted 2026-10-08 20:46 UTC;
  its module is `vendor/Proofs/Sol_ArtinPrimitiveRoots_psi_prime_number_theorem.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 16:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_prime_number_theorem`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_psi_prime_number_theorem

namespace ArtinPrimitiveRoots

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

theorem psi_prime_number_theorem (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → |(∑ n ∈ Ioc 0 X, Λ n) - X| ≤ C * (X * log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_prime_number_theorem

end ArtinPrimitiveRoots
