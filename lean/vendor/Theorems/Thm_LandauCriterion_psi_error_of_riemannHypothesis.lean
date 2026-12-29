/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LandauCriterion.psi_error_of_riemannHypothesis`, Prove2Me theorem 8cd00085-996d-4be2-af04-f32cf7d00bf0
  https://prove2.me/theorems/8cd00085-996d-4be2-af04-f32cf7d00bf0
Statement by pitimespi, published 2026-11-01 18:53 UTC.
Proof used: accepted submission af6f4d11-139e-41ce-b643-70975f96f6bd by pitimespi,
  submitted 2026-11-20 19:43 UTC, accepted 2026-11-20 19:47 UTC;
  its module is `vendor/Proofs/Sol_LandauCriterion_psi_error_of_riemannHypothesis.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-01 18:53 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LandauCriterion_psi_error_of_riemannHypothesis`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LandauCriterion_psi_error_of_riemannHypothesis

namespace LandauCriterion
theorem psi_error_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by p2m_close @P2MRelease.sol_LandauCriterion_psi_error_of_riemannHypothesis
end LandauCriterion
