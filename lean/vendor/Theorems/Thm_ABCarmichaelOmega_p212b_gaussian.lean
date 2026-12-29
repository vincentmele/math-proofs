/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212b_gaussian`, Prove2Me theorem 02b96d0e-aa2b-5d2c-bd3b-9e0148f28ca9
  https://prove2.me/theorems/02b96d0e-aa2b-5d2c-bd3b-9e0148f28ca9
Statement by vincentmele, published 2026-12-25 00:35 UTC.
Proof used: accepted submission 3364005e-9ea9-4636-89d3-35f02fd2d9b1 by vincentmele,
  submitted 2026-12-25 00:50 UTC, accepted 2026-12-25 00:51 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212b_gaussian.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212b_gaussian`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212b_gaussian

namespace ABCarmichaelOmega

theorem p212b_gaussian (N : ℕ) (hN : 1 ≤ N) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N) ≤
      Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * N)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212b_gaussian

end ABCarmichaelOmega
