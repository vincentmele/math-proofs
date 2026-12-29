/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.compactness_uniform_general`, Prove2Me theorem 948db423-41c0-5c4e-8a4c-016a6aaabfd9
  https://prove2.me/theorems/948db423-41c0-5c4e-8a4c-016a6aaabfd9
Statement by vincentmele, published 2026-12-27 02:37 UTC.
Proof used: accepted submission b377ff55-21de-42f9-ba40-5d112fdfe240 by vincentmele,
  submitted 2026-12-27 02:37 UTC, accepted 2026-12-27 02:39 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_compactness_uniform_general.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_compactness_uniform_general`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_compactness_uniform_general

namespace GP2aLowerHalf

theorem compactness_uniform_general (F : ℕ → ℝ → ℝ) (I : Set ℝ) (hI : IsCompact I) (f : ℝ → ℝ)
    (hloc : ∀ ν₀ ∈ I, ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ k : ℕ, nu k x ∈ Set.Ioo a b ∩ I → x ^ (f (nu k x) - ε) ≤ F k x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I → x ^ (f (nu k x) - ε) ≤ F k x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_compactness_uniform_general

end GP2aLowerHalf
