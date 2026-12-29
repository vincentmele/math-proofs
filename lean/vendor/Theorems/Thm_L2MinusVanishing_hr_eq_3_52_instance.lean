/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.hr_eq_3_52_instance`, Prove2Me theorem cf027112-cdbd-599c-8661-9582af29d4d5
  https://prove2.me/theorems/cf027112-cdbd-599c-8661-9582af29d4d5
Statement by vincentmele, published 2026-12-26 20:42 UTC.
Proof used: accepted submission 7f03ec8a-a665-4b64-be18-d85077124cf6 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:56 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_hr_eq_3_52_instance.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_hr_eq_3_52_instance`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_hr_eq_3_52_instance

namespace L2MinusVanishing

theorem hr_eq_3_52_instance (t : ℝ) (ht : 2 ≤ t) (d : ℕ) (hd : Squarefree d) (hd6 : Nat.Coprime d 6) :
    |sieveRem (shiftedSeq t) omegaShifted (li t / 2) d| ≤
      (2 : ℝ) ^ d.primeFactors.card * (Ebv t (4 * d) + 1) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_hr_eq_3_52_instance

end L2MinusVanishing
