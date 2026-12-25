import Mathlib

namespace ABCarmichaelOmega

theorem p217e_theta_ge (δ : ℝ) (hδ : 0 < δ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) * Real.log R + (1 - δ) * R * Real.log (Real.log R) ≤
        ∑ i ∈ Finset.range R, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) := by
  sorry

end ABCarmichaelOmega
