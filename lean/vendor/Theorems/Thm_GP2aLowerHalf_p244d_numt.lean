/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244d_numt`, Prove2Me theorem 3ad99f2c-6483-5713-b02d-e47300bda06f
  https://prove2.me/theorems/3ad99f2c-6483-5713-b02d-e47300bda06f
Statement by vincentmele, published 2026-12-27 01:06 UTC.
Proof used: accepted submission 4e1f32c4-4336-4c58-9905-2119f57a1f2e by vincentmele,
  submitted 2026-12-27 01:46 UTC, accepted 2026-12-27 01:48 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244d_numt.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_numt`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244d_numt

namespace GP2aLowerHalf

theorem p244d_numt (κ m n' : ℕ) (η D : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hn' : 1 ≤ n')
    (hm2 : (m : ℝ) ^ 2 ≤ 5 * η ^ 2 * n') (hD : 0 ≤ D)
    (h : 40 * Real.exp 2 * ((κ : ℝ) + 1) * Real.sqrt m * D * (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) ≤ 1) :
    40 * ((κ : ℝ) + 1) * D * Real.sqrt m *
      ((3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
        Real.exp (4 / 3 * ((m : ℝ) / n') * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n'))) ≤ 1 := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_numt

end GP2aLowerHalf
