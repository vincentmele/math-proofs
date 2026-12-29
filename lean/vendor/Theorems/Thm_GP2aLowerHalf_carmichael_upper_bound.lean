/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.carmichael_upper_bound`, Prove2Me theorem 3cf7118f-53e0-5c51-87a1-34bb5b20cd75
  https://prove2.me/theorems/3cf7118f-53e0-5c51-87a1-34bb5b20cd75
Statement by vincentmele, published 2026-12-27 02:20 UTC.
Proof used: accepted submission 074b594e-fb93-43bd-b6f1-738915d7002b by vincentmele,
  submitted 2026-12-27 13:42 UTC, accepted 2026-12-27 13:48 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_carmichael_upper_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_upper_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_carmichael_upper_bound

namespace GP2aLowerHalf

theorem carmichael_upper_bound :
    (∀ I : Set ℝ, IsCompact I → I ⊆ Set.Ioo 0 1 → ∀ ε : ℝ, 0 < ε →
      ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
        carmichaelCount k x ≤ x ^ (2 / (3 - nu k x) + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c x₀ : ℝ, 0 < c ∧ ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, 3 ≤ k →
      (k : ℝ) ≤ Real.log x ^ c → carmichaelCount k x ≤ x ^ (2 / 3 + ε)) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_carmichael_upper_bound

end GP2aLowerHalf
