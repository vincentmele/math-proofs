/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.divisors_of_modulus`, Prove2Me theorem e9392eba-5986-5b3e-a41f-9cef87a31301
  https://prove2.me/theorems/e9392eba-5986-5b3e-a41f-9cef87a31301
Statement by vincentmele, published 2026-12-26 21:21 UTC.
Proof used: accepted submission 62ff9226-58ed-440a-a926-d349df945248 by vincentmele,
  submitted 2026-12-27 01:48 UTC, accepted 2026-12-27 01:50 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_divisors_of_modulus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_divisors_of_modulus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_divisors_of_modulus

namespace GP2aLowerHalf

theorem divisors_of_modulus (A C ε : ℝ) (hA : 1 < A) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ Y₁ : ℝ, ∀ Y : ℝ, Y₁ ≤ Y → ∀ L : ℕ, 1 ≤ L → Real.log (L : ℝ) ≤ C * Real.log Y ^ A →
      ((L.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card : ℝ) ≤ Y ^ (1 - 1 / A + ε) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_divisors_of_modulus

end GP2aLowerHalf
