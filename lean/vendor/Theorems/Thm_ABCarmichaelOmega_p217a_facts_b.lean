/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217a_facts_b`, Prove2Me theorem 1a564568-a026-53cc-bd4d-89e568c513be
  https://prove2.me/theorems/1a564568-a026-53cc-bd4d-89e568c513be
Statement by vincentmele, published 2026-12-25 04:33 UTC.
Proof used: accepted submission 06ae5744-e90f-41c8-a36b-5b5d197637ed by vincentmele,
  submitted 2026-12-25 04:39 UTC, accepted 2026-12-25 04:39 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217a_facts_b.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217a_facts_b`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217a_facts_b
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217a_facts_b (α η ε e₁ CL : ℝ) (hα₀ : 0 < α) (hη₀ : 0 < η) (hε : 0 < ε) (he₁ : 0 < e₁)
    (he₁ε : e₁ ≤ ε * η / 4) (he₁8 : e₁ ≤ 1 / 32) (hCL : 0 ≤ CL) :
    ∀ᶠ x : ℝ in Filter.atTop, (1 / x ^ α + (Real.log 2 + e₁ * Real.log x) / (η * Real.log x) +
        (CL + 2) / (η * (Real.log x) ^ 2) ≤ ε ∧
      Real.log (10 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α ∧
      1 < x ^ α ∧ 1 < x) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217a_facts_b

end ABCarmichaelOmega
