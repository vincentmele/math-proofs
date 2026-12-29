/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.below_half_near_point`, Prove2Me theorem 5c8e6b08-a72b-5274-8baa-2dc08e656389
  https://prove2.me/theorems/5c8e6b08-a72b-5274-8baa-2dc08e656389
Statement by vincentmele, published 2026-12-27 02:21 UTC.
Proof used: accepted submission d0ed5f62-65de-4e7d-8389-2198ec0a533d by vincentmele,
  submitted 2026-12-27 14:10 UTC, accepted 2026-12-27 14:13 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_below_half_near_point.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_below_half_near_point`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_below_half_near_point

namespace GP2aLowerHalf

theorem below_half_near_point (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU)
    (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioc (1 / 3) (1 / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
      x ^ ((3 * nu k x - 1) / (2 * nu k x) - ε) ≤ carmichaelCount k x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_below_half_near_point

end GP2aLowerHalf
