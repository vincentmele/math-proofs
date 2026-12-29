/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217a_facts_c`, Prove2Me theorem 6da86d22-3fa5-5af0-9a67-7707ec36ad58
  https://prove2.me/theorems/6da86d22-3fa5-5af0-9a67-7707ec36ad58
Statement by vincentmele, published 2026-12-25 04:33 UTC.
Proof used: accepted submission 606b06e6-cb8b-41ff-a18e-bd417c3c26f0 by vincentmele,
  submitted 2026-12-25 04:38 UTC, accepted 2026-12-25 04:39 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217a_facts_c.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217a_facts_c`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217a_facts_c
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217a_facts_c (η e₁ : ℝ) (he₁ : 0 < e₁) (he₁η : e₁ ≤ η / 2) (he₁8 : e₁ ≤ 1 / 32) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (4 * x ^ (1 - η) ≤ x ^ (1 - e₁) / 2 ∧
      16 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) * x ^ (1 - η) ≤
        0.09 * x ^ (1 - e₁)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217a_facts_c

end ABCarmichaelOmega
