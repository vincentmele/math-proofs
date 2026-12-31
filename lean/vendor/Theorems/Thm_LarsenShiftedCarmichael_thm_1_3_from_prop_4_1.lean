/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_1_3_from_prop_4_1`, Prove2Me theorem 3e207d72-dfa5-57b9-b8d1-fd44f01b6d8e
  https://prove2.me/theorems/3e207d72-dfa5-57b9-b8d1-fd44f01b6d8e
Statement by vincentmele, published 2026-12-27 00:32 UTC.
Proof used: accepted submission c05756db-a63b-437e-8f4e-4651b86ef8d8 by vincentmele,
  submitted 2026-12-28 01:33 UTC, accepted 2026-12-28 01:34 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_1_3_from_prop_4_1.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 00:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3_from_prop_4_1`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_1_3_from_prop_4_1

namespace LarsenShiftedCarmichael

theorem thm_1_3_from_prop_4_1 (hseed : SeedProperty (1 / 108)) (a b : ℤ) (ha : a = 1 ∨ a = -1)
    (hb : Odd b) (hP : ∃ P : ℕ, AdmissibleMultiplier a b P) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3_from_prop_4_1

end LarsenShiftedCarmichael
