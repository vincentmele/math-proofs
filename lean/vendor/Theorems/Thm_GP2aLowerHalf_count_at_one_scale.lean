/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.count_at_one_scale`, Prove2Me theorem 4ec79cee-89f6-5a08-b390-be76e4acef25
  https://prove2.me/theorems/4ec79cee-89f6-5a08-b390-be76e4acef25
Statement by vincentmele, published 2026-12-26 21:15 UTC.
Proof used: accepted submission 20763f88-db9e-4d61-acc8-b9aba408fdd3 by vincentmele,
  submitted 2026-12-27 02:21 UTC, accepted 2026-12-27 02:23 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_count_at_one_scale.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:15 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_count_at_one_scale`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_count_at_one_scale

namespace GP2aLowerHalf

theorem count_at_one_scale (hGRH : ABCarmichael.GRHStatement) (B : ℝ) (hB : 2 < B) (hVS : VS B)
    (τ : ℝ) (hτ : 0 < τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Ystar : ℝ, ∀ Y : ℝ, Ystar ≤ Y → ∀ R : ℕ,
      Real.log Y ^ (B - 1 + τ) ≤ (R : ℝ) → (R : ℝ) ≤ Real.log Y ^ (1 / τ) →
        Y ^ ((1 - 1 / B - ε) * R) ≤ ((ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y R).ncard : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_count_at_one_scale

end GP2aLowerHalf
