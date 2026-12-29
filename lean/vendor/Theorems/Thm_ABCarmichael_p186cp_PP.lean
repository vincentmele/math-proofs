/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cp_PP`, Prove2Me theorem 4e938a44-a951-5018-ba20-7af77d44c4c1
  https://prove2.me/theorems/4e938a44-a951-5018-ba20-7af77d44c4c1
Statement by vincentmele, published 2026-12-23 04:46 UTC.
Proof used: accepted submission bb2260b7-1262-4983-b8cf-0f88429f1455 by vincentmele,
  submitted 2026-12-23 04:55 UTC, accepted 2026-12-23 04:56 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cp_PP.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:46 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cp_PP`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_PP
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_PP (c : ℕ) (a : ℤ) (X : ℝ) (hX : 1 < X) (P : Finset ℕ) {k : ℕ}
    (qs : Fin k → ℕ) (hPp : ∀ p ∈ P, p.Prime)
    (hP : ∀ p ∈ P, Real.sqrt X < p)
    (hq : ∀ j, 0 < (c : ℤ) * qs j - a ∧ (((c : ℤ) * qs j - a : ℤ) : ℝ) ≤ X ^ ((3 : ℝ) / 2)) :
    (P \ P.filter (fun p => ∀ j, p ≠ qs j ∧ ¬ ((p : ℤ) ∣ (c : ℤ) * qs j - a))).card ≤ 4 * k := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_PP

end ABCarmichael
