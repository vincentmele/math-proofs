import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_fl_blocks (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (ω : ℕ → ℝ)
    (hΩ1 : Omega1 ω A₁) (hΩ2 : Omega2 ω κ A₂) (z : ℝ) (hz : 2 ≤ z) (k : ℕ) (hk : 0 < k) :
    let ℓ : ℕ → ℕ := fun p => ⌊Real.logb 2 (Real.log z / Real.log p)⌋₊
    (∀ p : ℕ, p.Prime → (p : ℝ) < z →
      ℓ p / k < ⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ / k + 1) ∧
    (∀ p : ℕ, p.Prime → (p : ℝ) < z → (p : ℝ) ≤ Real.exp (Real.log z / 2 ^ (k * (ℓ p / k)))) ∧
    (∀ (j : ℕ) (Q : Finset ℕ), (∀ p ∈ Q, p.Prime ∧ (p : ℝ) < z ∧ ℓ p / k = j) →
      ∑ p ∈ Q, ω p / p ≤ k * (2 * κ + A₂ / Real.log 2)) ∧
    (((⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ / k + 1 : ℕ) : ℝ) ≤ 3 * Real.log z + 1) := by
  sorry

end L2MinusVanishing
