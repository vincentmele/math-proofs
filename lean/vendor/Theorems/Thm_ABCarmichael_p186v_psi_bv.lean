import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186v_psi_bv

namespace ABCarmichael

theorem p186v_psi_bv (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B)⌋₊,
          |ArtinPrimitiveRoots.psiAP X q (a q) - X / q.totient| ≤ C * (X * Real.log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186v_psi_bv

end ABCarmichael
