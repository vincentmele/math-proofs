/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_4_10_double`, Prove2Me theorem a3b26330-0d1a-50a3-8c7f-cf5c0965c817
  https://prove2.me/theorems/a3b26330-0d1a-50a3-8c7f-cf5c0965c817
Statement by vincentmele, published 2026-12-29 18:21 UTC.
Proof used: accepted submission 7ab7e928-fe11-48c4-8f56-337d3c6459e5 by vincentmele,
  submitted 2026-12-29 19:03 UTC, accepted 2026-12-29 19:04 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_4_10_double.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_10_double`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_4_10_double

namespace LarsenShiftedCarmichael

theorem lemma_4_10_double {α : Type} [DecidableEq α] (U : Finset α) (J' : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (hγ' : γ < 1 / 4) (hJ'U : (1 / 2 + γ) * (J' : ℝ) ≤ (U.card : ℝ) / 2)
    (Z : Finset (Finset α))
    (hZ : ∀ T ∈ Z, T ⊆ U ∧ (1 / 2 - γ) * (J' : ℝ) ≤ (T.card : ℝ) ∧ (T.card : ℝ) ≤ (1 / 2 + γ) * (J' : ℝ))
    (M δ : ℝ) (hM : 0 ≤ M)
    (hgood : (1 - δ) * ((U.powersetCard J').card : ℝ) ≤
      (((U.powersetCard J').filter fun Ps => M ≤ (((Z.filter fun T => T ⊆ Ps).card : ℕ) : ℝ)).card : ℝ)) :
    (1 - δ) * ((U.card.choose ⌈(1 / 2 - γ) * (J' : ℝ)⌉₊ : ℕ) : ℝ) * M / (2 : ℝ) ^ J' ≤ (Z.card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_10_double

end LarsenShiftedCarmichael
