import Mathlib

namespace LarsenShiftedCarmichael

theorem p246i_vdc (n : ℕ) (hn : 1 ≤ n) (lam a b t₁ T : ℝ) (ht₁ : 1 ≤ t₁) (hT : t₁ ≤ T) (h h' : ℝ → ℂ)
    (hd : ∀ t ∈ Set.Icc t₁ T, HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Set.Icc t₁ T))
    (ha : ∀ t ∈ Set.Icc t₁ T, ‖h t‖ ≤ a * t ^ (-(1 / 2 : ℝ)))
    (hb : ∀ t ∈ Set.Icc t₁ T, ‖h' t‖ ≤ b * t ^ (-(3 / 2 : ℝ))) :
    ‖∫ t in t₁..T, Complex.exp ((((lam * t - (n : ℝ) * (t * Real.log t - t)) : ℝ) : ℂ) * Complex.I) * h t‖ ≤
      1000 * (a + b) := by
  sorry

end LarsenShiftedCarmichael
