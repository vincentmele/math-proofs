/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.carmichael_one_supply`, Prove2Me theorem d0f03a36-50c0-527c-b81a-192c23bf66e7
  https://prove2.me/theorems/d0f03a36-50c0-527c-b81a-192c23bf66e7
Statement by vincentmele, published 2026-12-26 21:17 UTC.
Proof used: accepted submission 134d2b7a-b7a5-403f-b216-ef0f64f67523 by vincentmele,
  submitted 2026-12-27 02:23 UTC, accepted 2026-12-27 02:24 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_carmichael_one_supply.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:17 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_one_supply`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_carmichael_one_supply

namespace GP2aLowerHalf

theorem carmichael_one_supply (hGRH : ABCarmichael.GRHStatement) (B : ℝ) (hB : 2 < B) (hVS : VS B)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 - 1 / B) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (1 - 1 / B - ε) ≤ carmichaelCount k x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_one_supply

end GP2aLowerHalf
