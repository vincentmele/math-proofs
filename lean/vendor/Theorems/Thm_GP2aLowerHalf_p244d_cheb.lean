/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244d_cheb`, Prove2Me theorem babf4935-1e96-5884-9090-f9a0f33c2c25
  https://prove2.me/theorems/babf4935-1e96-5884-9090-f9a0f33c2c25
Statement by vincentmele, published 2026-12-27 00:55 UTC.
Proof used: accepted submission 466831ff-ac86-48c8-a4fb-faf25656de8f by vincentmele,
  submitted 2026-12-27 01:11 UTC, accepted 2026-12-27 01:14 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244d_cheb.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 00:55 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_cheb`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244d_cheb

namespace GP2aLowerHalf

theorem p244d_cheb : ∃ Cπ : ℝ, 1 ≤ Cπ ∧
    ∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Cπ * t / Real.log t := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_cheb

end GP2aLowerHalf
