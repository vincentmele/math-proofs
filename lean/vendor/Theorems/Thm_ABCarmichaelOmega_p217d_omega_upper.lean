/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217d_omega_upper`, Prove2Me theorem 0e3d353a-33ad-5aeb-a954-70a33aebb542
  https://prove2.me/theorems/0e3d353a-33ad-5aeb-a954-70a33aebb542
Statement by vincentmele, published 2026-12-25 04:36 UTC.
Proof used: accepted submission 8ca08c84-fc8a-48f2-8a47-981ce9f09c40 by vincentmele,
  submitted 2026-12-25 04:38 UTC, accepted 2026-12-25 04:39 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217d_omega_upper.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217d_omega_upper`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217d_omega_upper
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217d_omega_upper (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Squarefree n →
    (n.primeFactors.card : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 + η := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217d_omega_upper

end ABCarmichaelOmega
