/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246v_badcount`, Prove2Me theorem f1c06194-8140-5f8a-85c9-f5ea94185f70
  https://prove2.me/theorems/f1c06194-8140-5f8a-85c9-f5ea94185f70
Statement by vincentmele, published 2026-12-29 21:24 UTC.
Proof used: accepted submission 6cd56660-3834-42ee-a17a-dbf081c156ae by vincentmele,
  submitted 2026-12-29 21:24 UTC, accepted 2026-12-29 21:25 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246v_badcount.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_badcount`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246v_badcount

namespace LarsenShiftedCarmichael

theorem p246v_badcount (N w : ℕ) (hN : Squarefree N) (hodd : ¬ 2 ∣ N)
    (hw : 2 * w < N.primeFactors.card) (P : ℝ) (hP : 1 < P)
    (hNP : ∀ p ∈ N.primeFactors, (p : ℝ) ≤ P) (q : ℕ) (hq : 1 ≤ q) (L : ℝ) (hL : 1 ≤ L) :
    ((((Nat.divisors N).filter fun d => d.primeFactors.card = w).filter
        fun d => 2 * (q : ℝ) / L < (Nat.gcd q (2 * d) : ℝ)).card : ℝ) ≤
      L * (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) *
        (1 / 2 : ℝ) ^ (Real.log (q / L) / Real.log P) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_badcount

end LarsenShiftedCarmichael
