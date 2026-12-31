/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_far`, Prove2Me theorem ee6e6ca6-9178-50d1-bf85-f335e4a6cd16
  https://prove2.me/theorems/ee6e6ca6-9178-50d1-bf85-f335e4a6cd16
Statement by vincentmele, published 2026-12-30 00:50 UTC.
Proof used: accepted submission 919c3ccb-63c3-4658-a49b-bb898fdf9535 by vincentmele,
  submitted 2026-12-30 01:10 UTC, accepted 2026-12-30 01:12 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_far.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_far`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_far

namespace LarsenShiftedCarmichael

theorem p246r_far (Q₀ T : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime) (hT : T ⊆ Q₀) (hs : 1 ≤ T.card)
    (hN : 4 * T.card ^ 2 + 2 * T.card ≤ Q₀.card)
    (χ : DirichletCharacter ℂ (∏ q ∈ T, q))
    (htyp : ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
      (Q₀.card.choose (2 * T.card) : ℝ) / 4)
    (β : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ((Q₀ \ T).card : ℝ) ≤ 128 * Real.pi ^ 2 * T.card *
        (Real.logb 4 (16 * Real.pi ^ 2 * T.card) + 1) ^ 2 * η ^ 2 *
        (((Q₀ \ T).filter fun q : ℕ => η ≤
          distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β)).card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_far

end LarsenShiftedCarmichael
