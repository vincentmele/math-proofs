/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244f_scale_count`, Prove2Me theorem ba6d0bab-087b-52b6-ac8f-6fb847eb7b69
  https://prove2.me/theorems/ba6d0bab-087b-52b6-ac8f-6fb847eb7b69
Statement by vincentmele, published 2026-12-27 13:01 UTC.
Proof used: accepted submission 5d160de8-e412-43a9-8cde-9a628d3fc48e by vincentmele,
  submitted 2026-12-27 13:48 UTC, accepted 2026-12-27 13:55 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244f_scale_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:01 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_scale_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244f_scale_count

namespace GP2aLowerHalf

theorem p244f_scale_count (hGRH : ABCarmichael.GRHStatement) (θ B : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1)
    (hB : 1 < B) (hθB : 1 / 2 < θ * (1 - 1 / B)) (hAP : APStarB θ B) (a a' : ℝ) (ha : B - 1 < a)
    (haa' : a ≤ a') (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ R : ℕ, Real.log Y ^ a ≤ (R : ℝ) → (R : ℝ) ≤ Real.log Y ^ a' →
      Y ^ ((θ * (1 - 1 / B) - ε) * (R : ℝ)) ≤ ((ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y R).ncard : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_scale_count

end GP2aLowerHalf
