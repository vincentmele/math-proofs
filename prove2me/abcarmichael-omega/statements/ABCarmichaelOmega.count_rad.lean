import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem count_rad (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hrad : ∀ p ∈ b.natAbs.primeFactors, (p : ℤ) ∣ a) (ε : ℝ) (hε : 0 < ε) :
    (∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) ^ ((1 / ((2961 : ℝ) / 10000) - 1 - ε) * R) ≤
        countExact a b ((R : ℝ) ^ ((R : ℝ) / ((2961 : ℝ) / 10000))) R) ∧
    (0 < a → ∀ α : ℝ, lichtmanExp < α → α < 1 / 2 →
      ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤ countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R) := by
  sorry

end ABCarmichaelOmega
