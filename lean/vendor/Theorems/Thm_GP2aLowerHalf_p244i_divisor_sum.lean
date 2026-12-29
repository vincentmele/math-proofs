/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244i_divisor_sum`, Prove2Me theorem 8e1a29d1-0378-56a2-97b0-fe00371572c5
  https://prove2.me/theorems/8e1a29d1-0378-56a2-97b0-fe00371572c5
Statement by vincentmele, published 2026-12-27 12:57 UTC.
Proof used: accepted submission 099b7970-3982-464a-878a-a4dd81badd21 by vincentmele,
  submitted 2026-12-27 13:20 UTC, accepted 2026-12-27 13:21 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244i_divisor_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 12:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244i_divisor_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244i_divisor_sum

namespace GP2aLowerHalf

theorem p244i_divisor_sum : ∃ c : ℝ → ℝ, (∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < c σ) ∧
    (∀ K : Set ℝ, K ⊆ Set.Ioo 0 1 → IsCompact K → BddAbove (c '' K)) ∧
    ∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ L : ℕ, 1 ≤ L →
      ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) ≤ Real.exp (c σ * Real.log L ^ (1 - σ)) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244i_divisor_sum

end GP2aLowerHalf
