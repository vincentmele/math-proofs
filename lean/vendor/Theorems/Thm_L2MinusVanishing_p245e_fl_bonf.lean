/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_bonf`, Prove2Me theorem 06606e80-7782-5704-a5dd-d59d107e05da
  https://prove2.me/theorems/06606e80-7782-5704-a5dd-d59d107e05da
Statement by vincentmele, published 2026-12-27 01:36 UTC.
Proof used: accepted submission d344f2a8-935e-4d80-bb52-a2d0eae0cdb1 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_bonf.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_bonf`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_bonf

namespace L2MinusVanishing

theorem p245e_fl_bonf (T : Finset ℕ) (m : ℕ) (y : ℕ → ℝ) (hy : ∀ p ∈ T, 0 ≤ y p ∧ y p ≤ 1) :
    0 ≤ (-1 : ℝ) ^ m * ((∑ S ∈ T.powerset with S.card ≤ m, (-1 : ℝ) ^ S.card * ∏ p ∈ S, y p) -
        ∏ p ∈ T, (1 - y p)) ∧
    (-1 : ℝ) ^ m * ((∑ S ∈ T.powerset with S.card ≤ m, (-1 : ℝ) ^ S.card * ∏ p ∈ S, y p) -
        ∏ p ∈ T, (1 - y p)) ≤ (∑ p ∈ T, y p) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_bonf

end L2MinusVanishing
