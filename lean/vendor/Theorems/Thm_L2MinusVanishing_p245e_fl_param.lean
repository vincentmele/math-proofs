/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_param`, Prove2Me theorem 0b8a03c5-4d71-5315-98e9-572e31cbef23
  https://prove2.me/theorems/0b8a03c5-4d71-5315-98e9-572e31cbef23
Statement by vincentmele, published 2026-12-27 01:37 UTC.
Proof used: accepted submission 369d2590-7c76-41eb-8664-0c9bf63e7b42 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 02:00 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_param.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_param`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_param

namespace L2MinusVanishing

theorem p245e_fl_param (κ α A₁ c₁ : ℝ) (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1) (hA₁ : 1 ≤ A₁)
    (hc₁ : 1 ≤ c₁) :
    ∃ u₀ : ℝ, 3 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∃ k m : ℕ, 2 ≤ k ∧ Even m ∧ 0 < m ∧
      (m : ℝ) * (1 + 4 / 2 ^ k) ≤ α * u - α * u / (2 * Real.log u) ∧
      Real.exp 1 * (k * c₁) / m ≤ 1 / 2 ∧
      Real.exp 1 * (4 * Real.exp (A₁ * (k * c₁)) * (Real.exp 1 * (k * c₁) / m) ^ m) ≤
        Real.exp (-α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2)) ∧
      Real.exp (-α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2)) ≤ 1 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_param

end L2MinusVanishing
