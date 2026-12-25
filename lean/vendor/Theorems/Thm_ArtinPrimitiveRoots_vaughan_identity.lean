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
