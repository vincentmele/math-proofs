import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186v_large_cond

namespace ABCarmichael

theorem p186v_large_cond (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ X : ℕ, 3 ≤ X → ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B) →
        ∑ d ∈ Finset.Ioc R (2 * R), (1 / (d.totient : ℝ)) *
            ∑ χ ∈ ArtinPrimitiveRoots.primChars d, ‖ArtinPrimitiveRoots.psiChar χ X‖
          ≤ C * X * (Real.log X ^ 4 / R + Real.log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186v_large_cond

end ABCarmichael
