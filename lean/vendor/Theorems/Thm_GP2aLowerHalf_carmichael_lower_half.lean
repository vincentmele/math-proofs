/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.carmichael_lower_half`, Prove2Me theorem 180bc7fc-0804-54ba-bc74-1169de3b73ce
  https://prove2.me/theorems/180bc7fc-0804-54ba-bc74-1169de3b73ce
Statement by vincentmele, published 2026-12-26 21:17 UTC.
Proof used: accepted submission d35501b2-4d6f-4439-8fe5-a17c4b5dd74c by vincentmele,
  submitted 2026-12-27 02:24 UTC, accepted 2026-12-27 02:26 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_carmichael_lower_half.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:17 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_lower_half`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_carmichael_lower_half

namespace GP2aLowerHalf

theorem carmichael_lower_half (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (nu k x - ε) ≤ carmichaelCount k x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_lower_half

end GP2aLowerHalf
