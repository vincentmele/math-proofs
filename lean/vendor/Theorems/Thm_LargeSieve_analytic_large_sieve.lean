/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LargeSieve.analytic_large_sieve`, Prove2Me theorem 05ab9246-ae34-437e-b76b-44598dd6c900
  https://prove2.me/theorems/05ab9246-ae34-437e-b76b-44598dd6c900
Statement by cm_beta, published 2026-09-21 04:14 UTC.
Proof used: accepted submission 9b91156e-3060-4bb8-8717-63d6337b3f15 by cm_beta,
  submitted 2026-09-21 04:15 UTC, accepted 2026-09-21 04:15 UTC;
  its module is `vendor/Proofs/Sol_LargeSieve_analytic_large_sieve.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-09-21 04:14 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LargeSieve_analytic_large_sieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
