/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.large_scales_admissible`, Prove2Me theorem 4a926558-9af0-5a05-8f62-0966ee70a916
  https://prove2.me/theorems/4a926558-9af0-5a05-8f62-0966ee70a916
Statement by vincentmele, published 2026-12-26 21:10 UTC.
Proof used: accepted submission 3c8da822-26a5-4b2b-b715-b449bf31ce7f by vincentmele,
  submitted 2026-12-27 01:53 UTC, accepted 2026-12-27 02:01 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_large_scales_admissible.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:10 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_large_scales_admissible`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_large_scales_admissible

namespace GP2aLowerHalf

theorem large_scales_admissible (C₁ X₀ : ℝ) (hC₁ : 1 ≤ C₁) (B τ ε : ℝ) (hB : 2 < B)
    (hτ : 0 < τ) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hVS : VS B) :
    ∃ Ystar : ℝ, ∀ Y : ℝ, Ystar ≤ Y → Admissible C₁ X₀ B τ ε Y := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_large_scales_admissible

end GP2aLowerHalf
