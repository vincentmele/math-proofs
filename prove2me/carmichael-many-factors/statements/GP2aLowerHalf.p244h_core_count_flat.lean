import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244h_core_count_flat (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ B τ ε Y : ℝ, 2 < B → 0 < τ → 0 < ε → ε < 1 / 2 →
      Admissible C₁ X₀ B τ ε Y → ∀ R : ℕ, Rminus B τ Y ≤ (R : ℝ) → (R : ℝ) ≤ Rplus τ Y →
        Y ^ ((1 - 1 / B - ε) * R) ≤
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
            (carmLambda n : ℝ) ≤ Dmod B Y}.ncard : ℝ) := by
  sorry

end GP2aLowerHalf
