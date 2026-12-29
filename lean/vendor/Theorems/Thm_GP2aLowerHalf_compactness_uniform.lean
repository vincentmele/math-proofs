/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.compactness_uniform`, Prove2Me theorem 640e7d54-46cf-586a-ab89-7f82b8c3ed4f
  https://prove2.me/theorems/640e7d54-46cf-586a-ab89-7f82b8c3ed4f
Statement by vincentmele, published 2026-12-27 02:19 UTC.
Proof used: accepted submission 02a1e879-8d3a-4b68-8fda-a5df80122903 by vincentmele,
  submitted 2026-12-27 02:39 UTC, accepted 2026-12-27 02:41 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_compactness_uniform.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_compactness_uniform`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_compactness_uniform

namespace GP2aLowerHalf

theorem compactness_uniform (I : Set ℝ) (hI : IsCompact I) (f : ℝ → ℝ)
    (hloc : ∀ ν₀ ∈ I, ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ k : ℕ, nu k x ∈ Set.Ioo a b ∩ I → x ^ (f (nu k x) - ε) ≤ carmichaelCount k x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I → x ^ (f (nu k x) - ε) ≤ carmichaelCount k x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_compactness_uniform

end GP2aLowerHalf
