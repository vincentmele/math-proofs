/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_square`, Prove2Me theorem c68fd0d5-b957-5ce5-9971-417979537133
  https://prove2.me/theorems/c68fd0d5-b957-5ce5-9971-417979537133
Statement by vincentmele, published 2026-12-30 04:57 UTC.
Proof used: accepted submission 96bdc600-850d-4979-aeb8-58025cb90568 by vincentmele,
  submitted 2026-12-30 05:13 UTC, accepted 2026-12-30 05:14 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_square.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_square`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_square

namespace LarsenShiftedCarmichael

theorem p246f_square (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (b : ℤ) (m τ : ℕ)
    (hodd : ∀ q ∈ Q, Odd (orderOf ((b * m : ℤ) : ZMod q)))
    (hmτ : (m : ℤ) * τ ≡ b [ZMOD ((∏ q ∈ Q, q : ℕ) : ℤ)]) :
    IsSquare ((τ : ℕ) : ZMod (∏ q ∈ Q, q)) ∧ Nat.Coprime τ (∏ q ∈ Q, q) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_square

end LarsenShiftedCarmichael
