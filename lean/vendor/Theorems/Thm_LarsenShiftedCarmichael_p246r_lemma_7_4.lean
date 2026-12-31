/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_lemma_7_4`, Prove2Me theorem 553ec41d-84e4-5f81-ae2a-cab077889b49
  https://prove2.me/theorems/553ec41d-84e4-5f81-ae2a-cab077889b49
Statement by vincentmele, published 2026-12-30 00:44 UTC.
Proof used: accepted submission 9ed03ce8-c195-4278-b371-4e6592e6559c by vincentmele,
  submitted 2026-12-30 01:01 UTC, accepted 2026-12-30 01:03 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_lemma_7_4.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_7_4`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_lemma_7_4

namespace LarsenShiftedCarmichael

theorem p246r_lemma_7_4 (Q₀ T : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime) (hT : T ⊆ Q₀) (hs : 1 ≤ T.card)
    (hN : 4 * T.card ^ 2 + 2 * T.card ≤ Q₀.card)
    (χ : DirichletCharacter ℂ (∏ q ∈ T, q))
    (htyp : ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
      (Q₀.card.choose (2 * T.card) : ℝ) / 4)
    (β : ℝ) :
    ((Q₀ \ T).card : ℝ) ≤ 8 * Real.pi ^ 2 * T.card *
      ∑ q ∈ Q₀ \ T, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β) ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_7_4

end LarsenShiftedCarmichael
