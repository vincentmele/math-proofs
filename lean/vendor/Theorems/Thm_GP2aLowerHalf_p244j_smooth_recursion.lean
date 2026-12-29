/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244j_smooth_recursion`, Prove2Me theorem 9de5bca5-8ec5-583a-894f-bd719d2e8152
  https://prove2.me/theorems/9de5bca5-8ec5-583a-894f-bd719d2e8152
Statement by vincentmele, published 2026-12-27 13:27 UTC.
Proof used: accepted submission e79ec45b-6618-465a-98bb-12ad596ea427 by vincentmele,
  submitted 2026-12-27 13:28 UTC, accepted 2026-12-27 13:30 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244j_smooth_recursion.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_smooth_recursion`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244j_smooth_recursion

namespace GP2aLowerHalf

theorem p244j_smooth_recursion (y t : ℝ) (K : ℕ) (hy : 2 ≤ y) (hyt : y ≤ t) (hK : t < 2 ^ (K + 1)) :
    (PsiSmooth t y : ℝ) * Real.log (t / y) ≤
      ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 K,
          Real.log p * (PsiSmooth (t / p ^ k) y : ℝ) +
        (PsiSmooth (t / y) y : ℝ) * Real.log t := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_smooth_recursion

end GP2aLowerHalf
