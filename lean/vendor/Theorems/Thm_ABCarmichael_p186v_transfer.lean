import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186v_transfer

namespace ABCarmichael

theorem p186v_transfer
    (h : ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 < B ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ,
      (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B)⌋₊,
          |ArtinPrimitiveRoots.psiAP X q (a q) - X / q.totient| ≤ C * (X * Real.log X ^ (-A)))
    (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ (y : ℕ → ℝ) (j : ℕ → ℕ), (∀ q, 2 ≤ y q ∧ y q ≤ x) → (∀ q, Nat.Coprime (j q) q) →
        ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * (Real.log x) ^ (-B)⌋₊,
            |(((Finset.range (⌊y q⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℝ) -
              (∫ t in (2 : ℝ)..(y q), 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
          C * x / (Real.log x) ^ A := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186v_transfer

end ABCarmichael
