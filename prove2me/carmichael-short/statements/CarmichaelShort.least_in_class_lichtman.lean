import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem least_in_class_lichtman (hGRH : ABCarmichael.GRHStatement) :
    (∀ τ : ℝ, 2 < τ → τ < 1 / ABCarmichael.lichtmanExp → ∀ ε : ℝ, 0 < ε →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
        a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
        ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧
          (n : ℝ) ≤ (m : ℝ) ^ (2 * τ / (τ - 2) + ε)) ∧
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∀ p ∈ m.primeFactors, Real.log m ^ (3.52 : ℝ) < p) →
      ∀ a : ℤ, Int.gcd a m = 1 →
        ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (4.64 : ℝ) := by
  sorry

end CarmichaelShort
