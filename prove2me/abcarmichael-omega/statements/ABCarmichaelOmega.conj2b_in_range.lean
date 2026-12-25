import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem conj2b_in_range (hGRH : GRHStatement) (I : Set ℝ) (hI : IsCompact I)
    (hIsub : I ⊆ Set.Ioo lichtmanExp 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      (k : ℝ) * Real.log (Real.log X) / Real.log X ∈ I →
        X ^ (1 - (k : ℝ) * Real.log (Real.log X) / Real.log X - ε) ≤
          ({n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ X}.ncard : ℝ) ∧
        ({n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ X}.ncard : ℝ) ≤
          X ^ (1 - (k : ℝ) * Real.log (Real.log X) / Real.log X + ε) := by
  sorry

end ABCarmichaelOmega
