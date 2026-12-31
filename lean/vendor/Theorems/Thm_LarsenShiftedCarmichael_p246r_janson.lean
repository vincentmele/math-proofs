/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_janson`, Prove2Me theorem a5dd8851-c8a0-5950-bce2-c458d0e6a35c
  https://prove2.me/theorems/a5dd8851-c8a0-5950-bce2-c458d0e6a35c
Statement by vincentmele, published 2026-12-30 00:43 UTC.
Proof used: accepted submission 851883da-1841-4d36-8d8b-37598b2188b1 by vincentmele,
  submitted 2026-12-30 01:11 UTC, accepted 2026-12-30 01:14 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_janson.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_janson`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_janson

namespace LarsenShiftedCarmichael

theorem p246r_janson {α ι : Type*} [DecidableEq α] [DecidableEq ι] (Γ : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ Γ, 0 ≤ p a ∧ p a ≤ 1) (F : Finset ι) (A : ι → Finset α) (hA : ∀ q ∈ F, A q ⊆ Γ)
    (μ Δ : ℝ) (hμ : μ = ∑ q ∈ F, ∏ a ∈ A q, p a)
    (hΔ : Δ = ∑ q ∈ F, ∑ q' ∈ F,
      if q = q' ∨ ¬ Disjoint (A q) (A q') then ∏ a ∈ A q ∪ A q', p a else 0) :
    ∑ S ∈ Γ.powerset.filter (fun S => ((F.filter fun q => A q ⊆ S).card : ℝ) ≤ μ / 2),
        (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) ≤ Real.exp (-(μ ^ 2 / (8 * Δ))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_janson

end LarsenShiftedCarmichael
