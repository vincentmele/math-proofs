/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_atysum`, Prove2Me theorem 6524b549-52e7-509c-85ac-0cfefc0a2d81
  https://prove2.me/theorems/6524b549-52e7-509c-85ac-0cfefc0a2d81
Statement by vincentmele, published 2026-12-30 00:52 UTC.
Proof used: accepted submission 6d19b7fc-589f-41e4-94d5-f583c9e07145 by vincentmele,
  submitted 2026-12-30 01:12 UTC, accepted 2026-12-30 01:13 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_atysum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:52 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_atysum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_atysum

namespace LarsenShiftedCarmichael

open Classical in
theorem p246r_atysum (y : ℝ) (hy : 1 ≤ y) (Q₀ : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime ∧ (q : ℝ) ≤ y)
    (m : ℕ) (π₃ r : ℝ) (hπ₃ : 0 ≤ π₃) (hm : 4 * m ≤ Q₀.card)
    (hr : 16 * (m : ℝ) ^ 2 * y ^ 2 * π₃ ≤ r * (Q₀.card : ℝ) ^ 2) (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    ∑ T ∈ Q₀.powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ m ∧
        ∃ χ : DirichletCharacter ℂ (∏ q ∈ T, q), χ.IsPrimitive ∧
          (Q₀.card.choose (2 * T.card) : ℝ) / 4 <
            ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖),
      π₃ ^ T.card ≤ 480 * r := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_atysum

end LarsenShiftedCarmichael
