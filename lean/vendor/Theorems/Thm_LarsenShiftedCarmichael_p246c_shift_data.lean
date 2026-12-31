/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246c_shift_data`, Prove2Me theorem b8edbaa6-b1dd-52e8-bb09-858e28b33b87
  https://prove2.me/theorems/b8edbaa6-b1dd-52e8-bb09-858e28b33b87
Statement by vincentmele, published 2026-12-28 01:07 UTC.
Proof used: accepted submission 701cf370-2245-48be-8faf-fe141037b100 by vincentmele,
  submitted 2026-12-28 01:13 UTC, accepted 2026-12-28 01:14 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246c_shift_data.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-28 01:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_shift_data`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246c_shift_data

namespace LarsenShiftedCarmichael

theorem p246c_shift_data (a : ℤ) (ha : a = 1 ∨ a = -1) (T n p : ℕ) (hn : 2 ^ 100 < n) (hp : p.Prime)
    (hnp : n ≤ p) (hp2 : p < 2 * n) (hT : InTT T (halfShift a p))
    (hmin : (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ)) :
    (p : ℤ) = 2 * (halfShift a p : ℤ) + a ∧ Odd p ∧ Odd (halfShift a p) ∧ halfShift a p ≤ n ∧
      (∀ ℓ ∈ (halfShift a p).primeFactors, (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ℓ) ∧
      (halfShift a p).primeFactors.card ≤ 100 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_shift_data

end LarsenShiftedCarmichael
