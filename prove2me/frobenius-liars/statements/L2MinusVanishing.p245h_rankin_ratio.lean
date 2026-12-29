import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245h_rankin_ratio (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (v σ : ℝ) (hv : ∀ p ∈ s, (p : ℝ) ≤ v)
    (hσ0 : 0 < σ) (hσv : σ * Real.log v ≤ 1) (hσ5 : σ * Real.log 5 ≤ 1 / 10) :
    ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹ ≤
      Real.exp (4 * σ * ∑ p ∈ s, Real.log p / p) * ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ := by
  sorry

end L2MinusVanishing
