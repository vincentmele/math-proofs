/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.carmichael_hierarchy`, Prove2Me theorem 4bdef3b5-19be-5daa-8468-0afcd9173a48
  https://prove2.me/theorems/4bdef3b5-19be-5daa-8468-0afcd9173a48
Statement by vincentmele, published 2026-12-27 02:27 UTC.
Proof used: accepted submission 2dd493c6-8b47-40c0-b2a4-7f586ed34beb by vincentmele,
  submitted 2026-12-27 14:16 UTC, accepted 2026-12-27 14:19 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_carmichael_hierarchy.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_hierarchy`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_carmichael_hierarchy

namespace GP2aLowerHalf

theorem carmichael_hierarchy (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1) :
    (APStar θ → ∀ I : Set ℝ, IsCompact I → I ⊆ Set.Ioo (1 / (1 + 2 * θ)) 1 → ∀ ε : ℝ, 0 < ε →
      ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
        x ^ (cTheta θ (nu k x) - ε) ≤ carmichaelCount k x) ∧
    ((∀ B : ℝ, 2 * θ < B → APStarB θ B) → ∀ I : Set ℝ, IsCompact I → I ⊆ Set.Ioo (1 / (2 * θ)) 1 →
      ∀ ε : ℝ, 0 < ε → ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
        x ^ (cTheta θ (nu k x) - ε) ≤ carmichaelCount k x) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_hierarchy

end GP2aLowerHalf
