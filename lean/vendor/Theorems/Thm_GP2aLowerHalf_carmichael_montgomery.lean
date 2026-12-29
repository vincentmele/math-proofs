/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.carmichael_montgomery`, Prove2Me theorem 6d88daea-6484-596e-9507-e7fb99993f8e
  https://prove2.me/theorems/6d88daea-6484-596e-9507-e7fb99993f8e
Statement by vincentmele, published 2026-12-27 02:24 UTC.
Proof used: accepted submission ca331970-9f36-4d62-8e42-c4857b6fd119 by vincentmele,
  submitted 2026-12-27 14:19 UTC, accepted 2026-12-27 14:22 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_carmichael_montgomery.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_montgomery`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_carmichael_montgomery

namespace GP2aLowerHalf

theorem carmichael_montgomery (hGRH : ABCarmichael.GRHStatement) (hM : HypothesisM)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (nu k x - ε) ≤ carmichaelCount k x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_montgomery

end GP2aLowerHalf
