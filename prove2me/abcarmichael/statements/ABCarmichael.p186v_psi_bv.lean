import Mathlib
import Definitions.Def_ArtinBV

namespace ABCarmichael

theorem p186v_psi_bv (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B)⌋₊,
          |ArtinPrimitiveRoots.psiAP X q (a q) - X / q.totient| ≤ C * (X * Real.log X ^ (-A)) := by
  sorry

end ABCarmichael
