/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217b_scale`, Prove2Me theorem 7a92383c-70b5-597c-8592-a790f9359890
  https://prove2.me/theorems/7a92383c-70b5-597c-8592-a790f9359890
Statement by vincentmele, published 2026-12-25 04:35 UTC.
Proof used: accepted submission 2e68df53-a617-4e0e-b433-a4af5374d28b by vincentmele,
  submitted 2026-12-25 04:39 UTC, accepted 2026-12-25 04:39 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217b_scale.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217b_scale`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
