/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246m_invphi`, Prove2Me theorem 26599099-e5c8-5e7b-b513-f72c9edde845
  https://prove2.me/theorems/26599099-e5c8-5e7b-b513-f72c9edde845
Statement by vincentmele, published 2026-12-29 17:42 UTC.
Proof used: accepted submission f7a26ea4-8222-4181-8fc4-117dcae92927 by vincentmele,
  submitted 2026-12-29 17:45 UTC, accepted 2026-12-29 17:45 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246m_invphi.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_invphi`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246m_invphi

namespace LarsenShiftedCarmichael

theorem p246m_invphi (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient n : ℝ) ≤ 3 * (1 + Real.log N) ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_invphi

end LarsenShiftedCarmichael
