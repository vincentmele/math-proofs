/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.thm_1_2_mod12`, Prove2Me theorem 3be1f904-a8a4-5ff4-bb75-a12b4ca8915c
  https://prove2.me/theorems/3be1f904-a8a4-5ff4-bb75-a12b4ca8915c
Statement by vincentmele, published 2026-12-26 20:23 UTC.
Proof used: accepted submission dfeb250f-a228-4434-9d69-8b52ce1be90b by vincentmele,
  submitted 2026-12-27 02:31 UTC, accepted 2026-12-27 02:32 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_thm_1_2_mod12.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_thm_1_2_mod12`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_thm_1_2_mod12

namespace L2MinusVanishing

theorem thm_1_2_mod12 (n : ℕ) (hn : IsOddComposite n) :
    (n % 4 = 3 → IsMinusLiar n 0 1 ∧ 1 ≤ L2minus n) ∧
    (n % 3 = 2 → IsMinusLiar n 1 1 ∧ 1 ≤ L2minus n) ∧
    (n % 4 = 1 → 3 ∣ n → L2minus n = 0) ∧
    (n % 12 = 9 → L2minus n = 0) ∧
    (IsSquare n → L2minus n = 0) ∧
    (n % 12 = 1 → 7 ∣ n → L2minus n = 0) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_thm_1_2_mod12

end L2MinusVanishing
