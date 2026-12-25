import Mathlib
import Definitions.Def_ArtinSieve
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_bombieri_vinogradov

namespace ArtinPrimitiveRoots

open Real

theorem bombieri_vinogradov (A' η : ℝ) (hA' : 0 < A') (hη : 0 < η) :
    ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η)⌉₊).filter (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η)),
          |(primeCountingAP Y q (v q) : ℝ) - logIntegral Y / Nat.totient q| ≤
        C * (Y * log Y ^ (-A')) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_bombieri_vinogradov

end ArtinPrimitiveRoots
