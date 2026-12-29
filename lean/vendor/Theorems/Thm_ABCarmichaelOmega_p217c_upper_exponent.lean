/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217c_upper_exponent`, Prove2Me theorem e0f3c1c1-f41c-5618-bdc0-b33d67a36715
  https://prove2.me/theorems/e0f3c1c1-f41c-5618-bdc0-b33d67a36715
Statement by vincentmele, published 2026-12-25 04:36 UTC.
Proof used: accepted submission f4bc9c8c-66f7-4e92-95fa-1a2cdc2c8e4d by vincentmele,
  submitted 2026-12-25 04:39 UTC, accepted 2026-12-25 04:40 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217c_upper_exponent.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217c_upper_exponent`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217c_upper_exponent
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217c_upper_exponent (m : ℝ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      m ≤ (k : ℝ) * Real.log (Real.log X) / Real.log X →
      (k : ℝ) * Real.log (Real.log X) / Real.log X ≤ 1 →
        ({n : ℕ | (n : ℝ) ≤ X ∧ k ≤ n.primeFactors.card}.ncard : ℝ) ≤
          X ^ (1 - (k : ℝ) * Real.log (Real.log X) / Real.log X + ε) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217c_upper_exponent

end ABCarmichaelOmega
