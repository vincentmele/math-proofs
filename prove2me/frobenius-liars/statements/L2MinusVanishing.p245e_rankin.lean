import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_rankin (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (z y : ℝ) (hz : 2 ≤ z)
    (hQz : ∀ p ∈ Q, (p : ℝ) < z) (hy : z ^ 16 ≤ y) :
    (1 / 2 : ℝ) * ∏ p ∈ Q, (1 + 1 / ((p : ℝ) - 1)) ≤
      ∑ l ∈ (∏ p ∈ Q, p).divisors,
        if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0 := by
  sorry

end L2MinusVanishing
