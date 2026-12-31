/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_4_8_davenport`, Prove2Me theorem da468cc0-94f4-59bd-a13f-8f559ec849b9
  https://prove2.me/theorems/da468cc0-94f4-59bd-a13f-8f559ec849b9
Statement by vincentmele, published 2026-12-29 18:20 UTC.
Proof used: accepted submission 3a735a5c-b523-4401-bbfe-645b224fce7b by vincentmele,
  submitted 2026-12-29 18:58 UTC, accepted 2026-12-29 19:00 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_4_8_davenport.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_8_davenport`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_4_8_davenport

namespace LarsenShiftedCarmichael

open Classical in
theorem lemma_4_8_davenport {A : Type} [CommGroup A] [Fintype A] (lam : ℕ) (hlam : 2 ≤ lam)
    (hA : (Monoid.exponent A : ℝ) * (2 + Real.log (Fintype.card A)) ≤ (lam : ℝ) ^ 2) :
    (∀ (n : ℕ), lam ^ 2 ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1) ∧
    (∀ (n : ℕ), 2 * lam ^ 2 ≤ n → ∀ s : Fin n → A,
      (2 : ℝ) ^ n / (n : ℝ) ^ (lam ^ 2 + 1) ≤
        ((((Finset.univ : Finset (Fin n)).powerset.filter fun I => ∏ i ∈ I, s i = 1).card : ℕ) : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_8_davenport

end LarsenShiftedCarmichael
