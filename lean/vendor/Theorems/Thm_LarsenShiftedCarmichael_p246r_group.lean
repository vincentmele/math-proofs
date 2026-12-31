/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_group`, Prove2Me theorem f3ac694e-62d9-5c43-a1b2-e71f1f1a87a1
  https://prove2.me/theorems/f3ac694e-62d9-5c43-a1b2-e71f1f1a87a1
Statement by vincentmele, published 2026-12-30 00:51 UTC.
Proof used: accepted submission d7c2e894-450c-4dc8-a1dd-bbc9118ca70c by vincentmele,
  submitted 2026-12-30 01:11 UTC, accepted 2026-12-30 01:12 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_group.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:51 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_group`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_group

namespace LarsenShiftedCarmichael

theorem p246r_group (y Y : ℝ) (hy : 1 ≤ y) (hY : 1 ≤ Y) (ℓ : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, Odd q ∧ 3 ≤ q ∧ (q : ℝ) ≤ y ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card = ℓ)
    (B : Finset ℕ) :
    ∑ q ∈ Q.filter (fun q => ¬ Disjoint ((q - 1) / 2).primeFactors B),
        ∏ p ∈ ((q - 1) / 2).primeFactors \ B, (Y / p) ≤
      ((B.powerset.filter fun C => C.Nonempty ∧ C.card ≤ ℓ).card : ℝ) *
        (Y ^ (ℓ - 1) * (1 + Real.log y)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_group

end LarsenShiftedCarmichael
