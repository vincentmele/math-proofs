/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.powersmooth_count`, Prove2Me theorem fda95fc2-f6ca-5035-8896-7da031a2b020
  https://prove2.me/theorems/fda95fc2-f6ca-5035-8896-7da031a2b020
Statement by vincentmele, published 2026-12-27 02:22 UTC.
Proof used: accepted submission c01262ce-3189-41ea-9630-cc8e7dd693cb by vincentmele,
  submitted 2026-12-27 13:37 UTC, accepted 2026-12-27 13:41 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_powersmooth_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_powersmooth_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_powersmooth_count

namespace GP2aLowerHalf

theorem powersmooth_count (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x y : ℝ, M ≤ x → M ≤ y → M ≤ Real.log x / Real.log y → Real.log x ^ (1 + ε) ≤ y →
      x * Real.exp (-((1 + δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) ≤
          (PsiStar x y : ℝ) ∧
        PsiStar x y ≤ PsiSmooth x y ∧
        (PsiSmooth x y : ℝ) ≤
          x * Real.exp (-((1 - δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_powersmooth_count

end GP2aLowerHalf
