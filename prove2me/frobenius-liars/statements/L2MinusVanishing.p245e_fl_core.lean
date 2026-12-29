import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_fl_core (κ α A₁ A₂ A₀' U : ℝ) (C₀ K : ℝ → ℝ)
    (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA₀' : 1 ≤ A₀')
    (hU : 1 ≤ U) :
    ∃ u₀ C : ℝ, ∀ (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L : ℝ),
      1 < X → 1 ≤ L → VanishesOff P ω → Omega1 ω A₁ → Omega2 ω κ A₂ → CondR0 A P ω X L A₀' →
      (∀ U' : ℝ, 1 ≤ U' → 0 < C₀ U' ∧ CondR1 A P ω X κ α U' (C₀ U') (K U')) →
      ∀ z : ℝ, 2 ≤ z → z ≤ X → u₀ ≤ Real.log X / Real.log z →
        |(siftedCount A P z : ℝ) - X * sieveW ω z| ≤
          C * (X * sieveW ω z) *
            (Real.exp (-α * (Real.log X / Real.log z) *
                (Real.log (Real.log X / Real.log z) -
                  Real.log (Real.log (3 * (Real.log X / Real.log z))) - Real.log (κ / α) - 2)) +
              L * Real.log X ^ (-U)) := by
  sorry

end L2MinusVanishing
