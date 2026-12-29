/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244j_powersmooth_recursion`, Prove2Me theorem 230d41fb-935b-526f-8e8e-4bb68c6f5b22
  https://prove2.me/theorems/230d41fb-935b-526f-8e8e-4bb68c6f5b22
Statement by vincentmele, published 2026-12-27 13:28 UTC.
Proof used: accepted submission e9a31664-ecfd-4fd6-8b74-feb9e3068eab by vincentmele,
  submitted 2026-12-27 13:31 UTC, accepted 2026-12-27 13:32 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244j_powersmooth_recursion.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_powersmooth_recursion`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244j_powersmooth_recursion

namespace GP2aLowerHalf

theorem p244j_powersmooth_recursion (y z t : ℝ) (hy : 1 ≤ y) (ht : 1 ≤ t)
    (hπ : 3 * (Real.log t / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊z⌋₊ : ℝ)) :
    (1 / 2) * ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p * (PsiStar (t / p) y : ℝ) ≤
      (PsiStar t y : ℝ) * Real.log t := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_powersmooth_recursion

end GP2aLowerHalf
