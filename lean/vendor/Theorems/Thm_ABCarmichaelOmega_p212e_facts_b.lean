/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212e_facts_b`, Prove2Me theorem 26fedf65-6ea4-55bd-b535-06cc996ab67b
  https://prove2.me/theorems/26fedf65-6ea4-55bd-b535-06cc996ab67b
Statement by vincentmele, published 2026-12-25 00:37 UTC.
Proof used: accepted submission 4de704ca-4d1f-4708-a166-e7c9940c6efb by vincentmele,
  submitted 2026-12-25 00:57 UTC, accepted 2026-12-25 00:58 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212e_facts_b.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_facts_b`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_facts_b
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_facts_b (α ε e₁ CL : ℝ) (hα₀ : 0 < α) (hε : 0 < ε) (he₁ : 0 < e₁)
    (he₁ε : e₁ ≤ ε * α / 4) (he₁8 : e₁ ≤ 1 / 32) (hCL : 0 ≤ CL) :
    ∀ᶠ x : ℝ in Filter.atTop, (1 / x ^ α + (Real.log 2 + e₁ * Real.log x) / (α * Real.log x) +
        (CL + 2) / (α * (Real.log x) ^ 2) ≤ ε ∧
      Real.log (10 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α ∧
      1 < x ^ α ∧ 1 < x) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_facts_b

end ABCarmichaelOmega
