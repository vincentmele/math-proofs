import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_fl_w (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) :
    ∃ (K : ℕ → ℝ) (κ₁ cW : ℝ), 0 ≤ κ₁ ∧ 0 < cW ∧ ∀ ω : ℕ → ℝ, Omega1 ω A₁ → Omega2 ω κ A₂ →
      (∀ (b : ℕ) (z' z : ℝ), 2 ≤ z' → z' ≤ z → z ≤ z' ^ b → sieveW ω z' ≤ K b * sieveW ω z) ∧
      (∀ z : ℝ, 2 ≤ z → cW * Real.log z ^ (-κ₁) ≤ sieveW ω z) := by
  sorry

end L2MinusVanishing
