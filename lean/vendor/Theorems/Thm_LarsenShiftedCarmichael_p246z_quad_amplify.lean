/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_quad_amplify`, Prove2Me theorem 6114c7b4-a693-5c29-b660-5516c432d24a
  https://prove2.me/theorems/6114c7b4-a693-5c29-b660-5516c432d24a
Statement by vincentmele, published 2026-12-30 02:22 UTC.
Proof used: accepted submission fd8af6cd-7080-490a-b3c7-2dd6cd7f9aa2 by vincentmele,
  submitted 2026-12-30 02:23 UTC, accepted 2026-12-30 02:26 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_quad_amplify.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_amplify`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_quad_amplify

namespace LarsenShiftedCarmichael

theorem p246z_quad_amplify (𝔅 : Finset ℕ) (h𝔅 : ∀ B ∈ 𝔅, Odd B ∧ Squarefree B) (M : ℕ) (hM : ∀ B ∈ 𝔅, B ≤ M)
    (w : ℕ → ℝ) (hw : ∀ B ∈ 𝔅, 0 ≤ w B) (hW : 0 < ∑ B ∈ 𝔅, w B) (𝒬 : Finset ℕ) (Y₀ t j : ℕ)
    (h𝒬 : ∀ q ∈ 𝒬, Odd q ∧ q ≤ Y₀ ∧ ArithmeticFunction.cardFactors q ≤ t)
    (ε₀ : ℝ) (hjε : (j : ℝ) * ε₀ ≤ 1 / 4)
    (hbad : ∀ q ∈ 𝒬, ∑ B ∈ 𝔅.filter (fun B : ℕ => jacobiSym (B : ℤ) q ≠ 1), w B ≤ ε₀ * ∑ B ∈ 𝔅, w B) :
    ((𝒬.card.choose j : ℕ) : ℝ) ≤ ((j * t + 1 : ℕ) : ℝ) ^ (t * j) *
      (4 * ((Y₀ : ℝ) ^ j + 1) * (∑ B ∈ 𝔅, w B ^ 2) / (∑ B ∈ 𝔅, w B) ^ 2 + 16 * (M : ℝ) ^ 2) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_amplify

end LarsenShiftedCarmichael
