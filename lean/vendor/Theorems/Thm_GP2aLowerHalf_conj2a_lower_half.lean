/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.conj2a_lower_half`, Prove2Me theorem 4fe4b458-d25f-570d-b9f6-4b55fe9fcc76
  https://prove2.me/theorems/4fe4b458-d25f-570d-b9f6-4b55fe9fcc76
Statement by vincentmele, published 2026-12-26 21:19 UTC.
Proof used: accepted submission 4e94b53c-6786-4de7-945e-9f690a79f9d7 by vincentmele,
  submitted 2026-12-27 02:28 UTC, accepted 2026-12-27 02:30 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_conj2a_lower_half.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_conj2a_lower_half`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_conj2a_lower_half

namespace GP2aLowerHalf

theorem conj2a_lower_half (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU)
    (ν : ℝ) (hν₀ : 1 / 2 < ν) (hν₁ : ν < 1) (k : ℝ → ℕ)
    (hk : Filter.Tendsto (fun x => nu (k x) x) Filter.atTop (nhds ν)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in Filter.atTop, x ^ (ν - ε) ≤ carmichaelCount (k x) x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_conj2a_lower_half

end GP2aLowerHalf
