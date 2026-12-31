/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_7_5_janson`, Prove2Me theorem d8fe9107-ce67-5ca2-a97c-8c03f9efa786
  https://prove2.me/theorems/d8fe9107-ce67-5ca2-a97c-8c03f9efa786
Statement by vincentmele, published 2026-12-27 19:16 UTC.
Proof used: accepted submission 0e5d38c5-7da0-4735-930a-83d31f3545ec by vincentmele,
  submitted 2026-12-28 01:21 UTC, accepted 2026-12-28 01:22 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_7_5_janson.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 19:16 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_5_janson`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_7_5_janson

namespace LarsenShiftedCarmichael

theorem lemma_7_5_janson {α ι : Type*} [DecidableEq α] (Γ : Finset α) (F : Finset ι) (A : ι → Finset α)
    (ℓ D : ℕ) (hA : ∀ q ∈ F, A q ⊆ Γ ∧ (A q).card = ℓ)
    (hD : ∀ g ∈ Γ, (F.filter fun q => g ∈ A q).card ≤ D) :
    ((Γ.powerset.filter fun Γ' =>
          ((F.filter fun q => A q ⊆ Γ').card : ℝ) ≤ (F.card : ℝ) / 2 ^ ℓ / 2).card : ℝ) /
        2 ^ Γ.card ≤
      Real.exp (-((F.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_5_janson

end LarsenShiftedCarmichael
