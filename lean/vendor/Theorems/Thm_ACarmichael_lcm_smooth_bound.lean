/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ACarmichael.lcm_smooth_bound`, Prove2Me theorem 0e24ee14-c535-5a7c-a38b-1fe733ab100d
  https://prove2.me/theorems/0e24ee14-c535-5a7c-a38b-1fe733ab100d
Statement by vincentmele, published 2026-12-22 15:43 UTC.
Proof used: accepted submission 606ba88b-4f3f-415c-9cf9-11bb1c04c0be by vincentmele,
  submitted 2026-12-22 16:03 UTC, accepted 2026-12-22 16:03 UTC;
  its module is `vendor/Proofs/Sol_ACarmichael_lcm_smooth_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 15:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ACarmichael_lcm_smooth_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_lcm_smooth_bound
open Real Filter
open scoped Topology

namespace ACarmichael

theorem lcm_smooth_bound (S : Finset ℕ) (u : ℕ → ℕ) (y B : ℝ) (hy : 0 ≤ y) (hB : 1 ≤ B)
    (hu : ∀ s ∈ S, u s ≠ 0 ∧ (u s : ℝ) ≤ B ∧ ∀ q ∈ (u s).primeFactors, (q : ℝ) ≤ y) :
    Real.log (S.lcm u : ℕ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log B := by
  p2m_close @P2MRelease.sol_ACarmichael_lcm_smooth_bound

end ACarmichael
