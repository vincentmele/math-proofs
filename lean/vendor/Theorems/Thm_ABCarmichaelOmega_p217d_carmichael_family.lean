/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217d_carmichael_family`, Prove2Me theorem 46bb409f-ec0c-53bc-8e82-a566834b8f8c
  https://prove2.me/theorems/46bb409f-ec0c-53bc-8e82-a566834b8f8c
Statement by vincentmele, published 2026-12-25 04:37 UTC.
Proof used: accepted submission 8d119677-a2c1-4e41-84e2-48efc972544b by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:47 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217d_carmichael_family.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217d_carmichael_family`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217d_carmichael_family
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217d_carmichael_family (hGRH : GRHStatement) (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ n : ℕ, IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧
      (k : ℝ) ≤ Real.log n ∧ Real.log n ≤ k * Real.log k / (1 - η) ∧
      Real.log ((n.primeFactors.sup id : ℕ) : ℝ) ≤ Real.log k / (1 - η) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217d_carmichael_family

end ABCarmichaelOmega
