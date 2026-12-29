/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.core_count`, Prove2Me theorem b86ab881-570d-52b1-95ea-3bcefa17f892
  https://prove2.me/theorems/b86ab881-570d-52b1-95ea-3bcefa17f892
Statement by vincentmele, published 2026-12-26 21:13 UTC.
Proof used: accepted submission 45624cb8-e9d9-4558-8fc3-28288c605325 by vincentmele,
  submitted 2026-12-27 02:17 UTC, accepted 2026-12-27 02:21 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_core_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_core_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_core_count

namespace GP2aLowerHalf

theorem core_count (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ B τ ε Y : ℝ, 2 < B → 0 < τ → 0 < ε → ε < 1 / 2 →
      Admissible C₁ X₀ B τ ε Y → ∀ R : ℕ, Rminus B τ Y ≤ (R : ℝ) → (R : ℝ) ≤ Rplus τ Y →
        Y ^ ((1 - 1 / B - ε) * R) ≤ ((ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y R).ncard : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_core_count

end GP2aLowerHalf
