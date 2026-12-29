/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.davenport_form`, Prove2Me theorem 0f96e101-0635-5b44-b792-7133e6b7adca
  https://prove2.me/theorems/0f96e101-0635-5b44-b792-7133e6b7adca
Statement by vincentmele, published 2026-12-24 16:27 UTC.
Proof used: accepted submission 90fd1fef-e930-4c43-903e-4fece1eb30b6 by vincentmele,
  submitted 2026-12-24 16:50 UTC, accepted 2026-12-24 17:00 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_davenport_form.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_davenport_form`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_davenport_form
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem davenport_form
    (h : ∀ N : ℕ, ∃ L : ℕ, N ≤ L ∧
      2 * (Monoid.exponent (ZMod L)ˣ : ℝ) * (1 + Real.log (Nat.totient L)) <
        ({p : ℕ | InHoweP 3 L p}.ncard : ℝ)) :
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ IsRigidCarmichael 3 n := by p2m_close @P2MRelease.sol_HigherCarmichael_davenport_form

end HigherCarmichael
