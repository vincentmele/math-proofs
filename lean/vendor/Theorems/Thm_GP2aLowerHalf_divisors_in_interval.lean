/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.divisors_in_interval`, Prove2Me theorem 13ff3f83-2ad4-5eae-b6c2-db7d0cb80142
  https://prove2.me/theorems/13ff3f83-2ad4-5eae-b6c2-db7d0cb80142
Statement by vincentmele, published 2026-12-27 02:22 UTC.
Proof used: accepted submission 78ac7d9f-bae6-4cc8-a4bb-923e48f6742d by vincentmele,
  submitted 2026-12-27 13:24 UTC, accepted 2026-12-27 13:27 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_divisors_in_interval.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_divisors_in_interval`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_divisors_in_interval

namespace GP2aLowerHalf

theorem divisors_in_interval (b₁ b₂ ε : ℝ) (hb : 1 < b₁) (hbb : b₁ ≤ b₂) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ y : ℝ, 1 ≤ y →
      b₁ ≤ Real.log y / Real.log (Real.log T) → Real.log y / Real.log (Real.log T) ≤ b₂ →
        T ^ (1 - 1 / (Real.log y / Real.log (Real.log T)) - δ) ≤ ((divisorsIn (lcmUpTo y) T ε).card : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_divisors_in_interval

end GP2aLowerHalf
