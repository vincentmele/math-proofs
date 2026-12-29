/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.upper_bound_three_classes`, Prove2Me theorem b057769d-8a85-5c18-9bb5-e6fff970cba7
  https://prove2.me/theorems/b057769d-8a85-5c18-9bb5-e6fff970cba7
Statement by vincentmele, published 2026-12-27 02:21 UTC.
Proof used: accepted submission a5c0c2e0-4beb-4aab-a071-f8b5c478bfa5 by vincentmele,
  submitted 2026-12-27 13:36 UTC, accepted 2026-12-27 13:42 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_upper_bound_three_classes.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_upper_bound_three_classes`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_upper_bound_three_classes

namespace GP2aLowerHalf

theorem upper_bound_three_classes :
    ∃ c : ℝ → ℝ, (∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < c σ) ∧
      (∀ K : Set ℝ, K ⊆ Set.Ioo 0 1 → IsCompact K → BddAbove (c '' K)) ∧
      ∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ, 3 ≤ x → ∀ k : ℕ, 1 ≤ k → ∀ s t : ℝ, 0 < s → 0 < t → t + s ≤ 1 →
        2 ≤ x ^ s →
        carmichaelCount k x ≤ x ^ t + 2 * x ^ (1 - s) + x ^ (t + s) +
          ((k : ℝ) + 1) * (1 + Real.log x) * x ^ (1 - t + σ * (t + s)) *
            Real.exp (c σ * k * Real.log x ^ (1 - σ)) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_upper_bound_three_classes

end GP2aLowerHalf
