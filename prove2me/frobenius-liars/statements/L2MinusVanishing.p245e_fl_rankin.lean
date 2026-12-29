import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_fl_rankin (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ ω : ℕ → ℝ, Omega1 ω A₁ → Omega2 ω κ A₂ → ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime) → ∀ z y : ℝ, 2 ≤ z → (∀ p ∈ Q, (p : ℝ) < z) → z ^ Y ≤ y →
      (1 / 2 : ℝ) * ∏ p ∈ Q, (1 - ω p / p)⁻¹ ≤
        ∑ l ∈ (∏ p ∈ Q, p).divisors,
          if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) else 0 := by
  sorry

end L2MinusVanishing
