/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212b_one_factor`, Prove2Me theorem 664a14d6-2069-5758-bfd1-1cdc0777db03
  https://prove2.me/theorems/664a14d6-2069-5758-bfd1-1cdc0777db03
Statement by vincentmele, published 2026-12-25 00:35 UTC.
Proof used: accepted submission a09113a5-fab7-4c89-afcf-e7dc5fdd2b73 by vincentmele,
  submitted 2026-12-25 00:50 UTC, accepted 2026-12-25 00:50 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212b_one_factor.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212b_one_factor`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212b_one_factor

namespace ABCarmichaelOmega

theorem p212b_one_factor (N : ℕ) (ρ : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z * phase θ‖ ^ N) ≤
      ∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212b_one_factor

end ABCarmichaelOmega
