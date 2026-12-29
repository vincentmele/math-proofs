/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ArtinPrimitiveRoots.vaughan_identity`, Prove2Me theorem bf5c703e-00b9-4f74-8100-70d32df27ca7
  https://prove2.me/theorems/bf5c703e-00b9-4f74-8100-70d32df27ca7
Submission 26dfb879-6daf-4544-9b8a-45ac977c3e8b by dbenbenn,
  submitted 2026-10-08 16:44 UTC, accepted 2026-10-08 16:45 UTC.
Statement by dbenbenn, published 2026-10-08 16:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-10-08 16:45 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ArtinPrimitiveRoots_vaughan_identity`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinBV

section

end

section
/-!
# Elementary divisor-sum estimates
-/

namespace ArtinPrimitiveRoots.BV

open Finset

end ArtinPrimitiveRoots.BV
end

section
/-!
# Vaughan's identity and the resulting decomposition of `ψ(X, χ)`
-/

namespace ArtinPrimitiveRoots.BV

open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- **Vaughan's identity.** -/
private theorem vaughan_identity (U V : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      trunc Λ V + trunc (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log
        - trunc (μ : ArithmeticFunction ℝ) U * trunc Λ V * (ζ : ArithmeticFunction ℝ)
        + (Λ - trunc Λ V) * (1 - trunc (μ : ArithmeticFunction ℝ) U * (ζ : ArithmeticFunction ℝ)) := by
  have key : trunc (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log =
      trunc (μ : ArithmeticFunction ℝ) U * Λ * (ζ : ArithmeticFunction ℝ) := by
    rw [mul_assoc, ArithmeticFunction.vonMangoldt_mul_zeta]
  rw [key]
  ring

end ArtinPrimitiveRoots.BV
end

open ArtinPrimitiveRoots in
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta in
theorem _root_.P2MRelease.sol_ArtinPrimitiveRoots_vaughan_identity (U V : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      trunc Λ V + trunc (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log
        - trunc (μ : ArithmeticFunction ℝ) U * trunc Λ V * (ζ : ArithmeticFunction ℝ)
        + (Λ - trunc Λ V) * (1 - trunc (μ : ArithmeticFunction ℝ) U * (ζ : ArithmeticFunction ℝ)) :=
  ArtinPrimitiveRoots.BV.vaughan_identity U V
