import Mathlib
import Definitions.Def_ArtinSieve
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_bombieri_vinogradov_of_psi

namespace ArtinPrimitiveRoots

open Finset Real

theorem bombieri_vinogradov_of_psi
    (h : ∀ A η : ℝ, 0 < A → 0 < η → ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∀ a : ℕ → ℕ,
      (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Icc 1 ⌊(X : ℝ) ^ (1 / 2 - η)⌋₊, |psiAP X q (a q) - X / q.totient|
        ≤ C * (X * log X ^ (-A)))
    (A' η : ℝ) (hA' : 0 < A') (hη : 0 < η) :
    ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η)⌉₊).filter (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η)),
          |(primeCountingAP Y q (v q) : ℝ) - logIntegral Y / Nat.totient q| ≤
        C * (Y * log Y ^ (-A')) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_bombieri_vinogradov_of_psi

end ArtinPrimitiveRoots
