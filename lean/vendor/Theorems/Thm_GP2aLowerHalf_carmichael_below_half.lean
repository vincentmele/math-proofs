/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.carmichael_below_half`, Prove2Me theorem fa574581-3ae1-512e-b3c4-e62681fcb456
  https://prove2.me/theorems/fa574581-3ae1-512e-b3c4-e62681fcb456
Statement by vincentmele, published 2026-12-27 02:20 UTC.
Proof used: accepted submission d27217a8-efeb-46f3-91cd-7e2543fe020d by vincentmele,
  submitted 2026-12-27 14:16 UTC, accepted 2026-12-27 14:19 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_carmichael_below_half.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_below_half`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_carmichael_below_half

namespace GP2aLowerHalf

theorem carmichael_below_half (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioc (1 / 3) (1 / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ ((3 * nu k x - 1) / (2 * nu k x) - ε) ≤ carmichaelCount k x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_below_half

end GP2aLowerHalf
