/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_classes`, Prove2Me theorem 8261a969-f5f4-506f-852a-5ece0b7b4d4a
  https://prove2.me/theorems/8261a969-f5f4-506f-852a-5ece0b7b4d4a
Statement by vincentmele, published 2026-12-30 02:13 UTC.
Proof used: accepted submission 98c981fb-9df6-40fe-b2d2-553bd254f941 by vincentmele,
  submitted 2026-12-30 02:27 UTC, accepted 2026-12-30 02:29 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_classes.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_classes`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_classes

namespace LarsenShiftedCarmichael

theorem p246u_classes (d d' : ℕ) (hdd : d ≠ d') (a : ℤ) (ha : a = 1 ∨ a = -1) (p : ℕ) (hp : p.Prime) :
    ((Finset.range p).filter (fun r : ℕ => r = 0 ∨ (p : ℤ) ∣ 2 * d * r + a ∨ (p : ℤ) ∣ 2 * d' * r + a)).card ≤ 3 ∧
    1 - ((((Finset.range p).filter (fun r : ℕ => r = 0 ∨ (p : ℤ) ∣ 2 * d * r + a ∨
        (p : ℤ) ∣ 2 * d' * r + a)).card - 1 : ℕ) : ℝ) / p ≤
      (1 - 1 / (p : ℝ)) ^ 2 *
        ((if p = 2 then 4 else 1) * (if p ≠ 2 ∧ p ∣ d * d' then 1 + 6 / (p : ℝ) else 1) *
          (if p ≠ 2 ∧ ¬ p ∣ d * d' ∧ p ∣ ((d : ℤ) - d').natAbs then 1 + 1 / ((p : ℝ) - 2) else 1)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_classes

end LarsenShiftedCarmichael
