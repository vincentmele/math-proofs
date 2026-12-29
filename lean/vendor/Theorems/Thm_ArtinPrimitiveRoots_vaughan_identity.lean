/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ArtinPrimitiveRoots.vaughan_identity`, Prove2Me theorem bf5c703e-00b9-4f74-8100-70d32df27ca7
  https://prove2.me/theorems/bf5c703e-00b9-4f74-8100-70d32df27ca7
Statement by dbenbenn, published 2026-10-08 16:42 UTC.
Proof used: accepted submission 26dfb879-6daf-4544-9b8a-45ac977c3e8b by dbenbenn,
  submitted 2026-10-08 16:44 UTC, accepted 2026-10-08 16:45 UTC;
  its module is `vendor/Proofs/Sol_ArtinPrimitiveRoots_vaughan_identity.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 16:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_vaughan_identity`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_vaughan_identity

namespace ArtinPrimitiveRoots

open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem vaughan_identity (U V : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      trunc Λ V + trunc (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log
        - trunc (μ : ArithmeticFunction ℝ) U * trunc Λ V * (ζ : ArithmeticFunction ℝ)
        + (Λ - trunc Λ V) * (1 - trunc (μ : ArithmeticFunction ℝ) U * (ζ : ArithmeticFunction ℝ)) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_vaughan_identity

end ArtinPrimitiveRoots
