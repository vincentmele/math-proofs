import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_4_11_scales (c : ℝ) (hc : 0 < c) (S : Set ℝ) (cnt : ℝ → ℝ) (hmono : Monotone cnt)
    (hdense : ∀ η : ℝ, 0 < η → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      ∃ s ∈ S, 1 < s ∧ s ≤ X ∧ Real.log X ≤ (1 + η) * Real.log s)
    (hcount : ∀ ε : ℝ, 0 < ε → ∃ s₁ : ℝ, ∀ s ∈ S, s₁ ≤ s → s ^ (c - ε) < cnt s) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → X ^ (c - ε) < cnt X := by
  sorry

end LarsenShiftedCarmichael
