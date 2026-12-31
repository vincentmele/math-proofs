/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_quad_mean`, Prove2Me theorem 4c08ceb0-3e23-5211-bba0-1658d87e9c16
  https://prove2.me/theorems/4c08ceb0-3e23-5211-bba0-1658d87e9c16
Statement by vincentmele, published 2026-12-30 02:20 UTC.
Proof used: accepted submission 745f8136-469a-410d-8675-4fe320df2bf0 by vincentmele,
  submitted 2026-12-30 02:20 UTC, accepted 2026-12-30 02:22 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_quad_mean.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_mean`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_quad_mean

namespace LarsenShiftedCarmichael

theorem p246z_quad_mean (𝔅 : Finset ℕ) (h𝔅 : ∀ B ∈ 𝔅, Odd B ∧ Squarefree B) (M : ℕ) (hM : ∀ B ∈ 𝔅, B ≤ M)
    (w : ℕ → ℝ) (hw : ∀ B ∈ 𝔅, 0 ≤ w B) (Q : ℕ) :
    ∑ n ∈ (Finset.range (Q + 1)).filter Odd, (∑ B ∈ 𝔅, w B * (jacobiSym (B : ℤ) n : ℝ)) ^ 2 ≤
      ((Q : ℝ) + 1) * ∑ B ∈ 𝔅, w B ^ 2 + 4 * (M : ℝ) ^ 2 * (∑ B ∈ 𝔅, w B) ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_mean

end LarsenShiftedCarmichael
