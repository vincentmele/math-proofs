import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212d_size_orthogonality
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212d_size_orthogonality {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (L : ℕ) [NeZero L]
    (g g' : ℤ) (hgg : ((g * g' : ℤ) : ZMod L) = 1) (R : ℕ) :
    (Nat.totient L : ℂ) * (subsetProductSizeProb P' qs ρ L g R : ℂ) =
      ∑ ϑ : DirichletCharacter ℂ L, ϑ ((g' : ℤ) : ZMod L) *
        ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
          if B.card + K.card = R then
            ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
              ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L)
          else 0 := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_size_orthogonality

end ABCarmichaelOmega
