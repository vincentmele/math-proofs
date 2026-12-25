import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217e_scale

namespace ABCarmichaelOmega

theorem p217e_scale (C : ℝ) (hC : 1 ≤ C) (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) (X δ : ℝ)
    (hδ : 0 < δ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ x : ℝ, X ≤ x ∧ x ^ α * Real.log x ≤ R ∧
      (R : ℝ) * (98 + 8 * (C - 1) * Real.log (Real.log x)) * (2 * Real.log x ^ C) ≤ 0.015 * x ∧
      Real.log x ≤ Real.log R + (C + δ) * Real.log (Real.log R) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_scale

end ABCarmichaelOmega
