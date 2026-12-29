/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217e_scale`, Prove2Me theorem bad8d0db-0413-5a08-ae8b-cddcffa87fdb
  https://prove2.me/theorems/bad8d0db-0413-5a08-ae8b-cddcffa87fdb
Statement by vincentmele, published 2026-12-25 04:39 UTC.
Proof used: accepted submission 1f3d26e8-c6a2-446e-bf89-ccda9228bbad by vincentmele,
  submitted 2026-12-25 04:43 UTC, accepted 2026-12-25 04:44 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217e_scale.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_scale`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
