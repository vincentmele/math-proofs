import Mathlib
import P2MRelease.Close
import Proofs.Sol_LargeSieve_analytic_large_sieve


namespace LargeSieve

/-- The analytic large sieve inequality: for well-spaced real points `α r`, the mean square of an
exponential sum over those points is controlled by the `ℓ²` norm of its coefficients. -/
theorem analytic_large_sieve {R N : ℕ} {δ : ℝ} {α : Fin R → ℝ} (a : ℕ → ℂ)
    (hsp : ∀ r s, r ≠ s → δ ≤ |α r - α s - round (α r - α s)|)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∑ r, ‖∑ n ∈ Finset.range N,
        a n * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α r))‖ ^ 2
      ≤ (δ⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  p2m_close @P2MRelease.sol_LargeSieve_analytic_large_sieve

end LargeSieve
