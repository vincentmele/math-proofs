/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ArtinPrimitiveRoots.psi_small_conductor_bound`, Prove2Me theorem f3731b95-55e2-4baa-bcb1-af3bf06be634
  https://prove2.me/theorems/f3731b95-55e2-4baa-bcb1-af3bf06be634
Statement by dbenbenn, published 2026-10-08 16:42 UTC.
Proof used: accepted submission 02080888-e292-49c9-91cc-c87ff4fbc624 by dbenbenn,
  submitted 2026-10-08 16:44 UTC, accepted 2026-10-08 20:46 UTC;
  its module is `vendor/Proofs/Sol_ArtinPrimitiveRoots_psi_small_conductor_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 16:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_small_conductor_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_psi_small_conductor_bound

namespace ArtinPrimitiveRoots

open Real

theorem psi_small_conductor_bound (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ log X ^ B →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖psiChar χ X‖ ≤ C * (X * log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_small_conductor_bound

end ArtinPrimitiveRoots
