/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_1_6_b_from_prop_4_1`, Prove2Me theorem 82cd01a7-a7e4-54ea-8b3a-bf8b323a9a33
  https://prove2.me/theorems/82cd01a7-a7e4-54ea-8b3a-bf8b323a9a33
Statement by vincentmele, published 2026-12-27 18:20 UTC.
Proof used: accepted submission 7dcfaf89-a46c-436c-b4d9-49909c6efba2 by vincentmele,
  submitted 2026-12-28 01:37 UTC, accepted 2026-12-28 01:38 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_1_6_b_from_prop_4_1.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 18:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_6_b_from_prop_4_1`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_1_6_b_from_prop_4_1

namespace LarsenShiftedCarmichael

theorem thm_1_6_b_from_prop_4_1 (hseed : SeedProperty (1 / 108)) (m : ℕ) (hm : 1 ≤ m) (r : ℤ)
    (hr : Int.gcd r m = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_6_b_from_prop_4_1

end LarsenShiftedCarmichael
