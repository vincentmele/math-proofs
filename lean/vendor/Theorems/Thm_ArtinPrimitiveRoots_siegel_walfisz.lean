import Mathlib
import Definitions.Def_ArtinSieve
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_siegel_walfisz

namespace ArtinPrimitiveRoots

open Real

theorem siegel_walfisz (A N : ℝ) (hA : 0 < A) (hN : 0 < N) :
    ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ log Y ^ N →
      ∀ v : ℕ, Nat.Coprime v q →
        |(primeCountingAP Y q v : ℝ) - logIntegral Y / Nat.totient q| ≤
          C * (Y * log Y ^ (-A)) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_siegel_walfisz

end ArtinPrimitiveRoots
