import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217b_scale

namespace ABCarmichaelOmega

theorem p217b_scale (α η' η x₀ : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) (hη'₀ : 0 < η') (hη'η : η' ≤ η)
    (hη₁ : η < 1) (hη'α : η' ≤ (1 - α) / 2) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      x₀ ≤ (k : ℝ) ^ (1 / (1 - η')) ∧
      ((k : ℝ) ^ (1 / (1 - η'))) ^ α * Real.log ((k : ℝ) ^ (1 / (1 - η'))) ≤ k ∧
      (k : ℝ) ≤ ((k : ℝ) ^ (1 / (1 - η'))) ^ (1 - η') ∧
      ((k : ℝ) ^ (1 / (1 - η'))) ^ k ≤ (k : ℝ) ^ ((k : ℝ) / (1 - η)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217b_scale

end ABCarmichaelOmega
