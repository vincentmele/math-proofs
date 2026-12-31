/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_count`, Prove2Me theorem 81e4e724-4e55-59af-b67c-4cb7808f67ee
  https://prove2.me/theorems/81e4e724-4e55-59af-b67c-4cb7808f67ee
Statement by vincentmele, published 2026-12-30 04:42 UTC.
Proof used: accepted submission 9b5de2aa-8359-41b0-ad9e-766e1780795d by vincentmele,
  submitted 2026-12-30 05:45 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_count

namespace LarsenShiftedCarmichael

theorem p246f_count (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hm : 0 < m) (hmo : Odd m) (hms : Squarefree m) (hbm : Int.gcd b m = 1) (hE : ¬ InE (b * m))
    (hq₀ : 0 < q₀) (hq₀e : Even q₀) (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2)
    (hℓ₀ : 0 < ℓ₀) (hpar : a = -1 → Even ℓ₀)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (η : ℝ) (hη : 0 < η) :
    ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      X ^ ((1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) - η) < (seedCount a b m q₀ a₀ ℓ₀ X : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_count

end LarsenShiftedCarmichael
