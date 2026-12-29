import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem rankin_lambda_sum :
    ∃ c : ℝ → ℝ, (∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < c σ) ∧
      (∀ K : Set ℝ, K ⊆ Set.Ioo 0 1 → IsCompact K → BddAbove (c '' K)) ∧
      ∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ, 3 ≤ x → ∀ X' : ℝ, 1 ≤ X' → X' ≤ x → ∀ k : ℕ, 1 ≤ k →
        ∑ m ∈ (Finset.Icc 1 ⌊X'⌋₊).filter (fun m => Squarefree m ∧ m.primeFactors.card ≤ k),
            (1 : ℝ) / (carmLambda m : ℝ) ≤
          ((k : ℝ) + 1) * (1 + Real.log X') * X' ^ σ * Real.exp (c σ * k * Real.log x ^ (1 - σ)) := by
  sorry

end GP2aLowerHalf
