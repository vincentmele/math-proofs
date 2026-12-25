import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem bombieri_vinogradov (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ (y : ℕ → ℝ) (j : ℕ → ℕ), (∀ q, 2 ≤ y q ∧ y q ≤ x) → (∀ q, Nat.Coprime (j q) q) →
        ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * (Real.log x) ^ (-B)⌋₊,
            |(((Finset.range (⌊y q⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℝ) -
              (∫ t in (2 : ℝ)..(y q), 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
          C * x / (Real.log x) ^ A := by
  sorry

end ABCarmichael
