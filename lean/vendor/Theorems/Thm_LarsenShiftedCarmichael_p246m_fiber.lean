/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246m_fiber`, Prove2Me theorem 2b0bec1b-9b40-507e-bf42-5dd5ec45d88a
  https://prove2.me/theorems/2b0bec1b-9b40-507e-bf42-5dd5ec45d88a
Statement by vincentmele, published 2026-12-29 17:44 UTC.
Proof used: accepted submission 39325e4c-28e9-4187-99af-624e683682cd by vincentmele,
  submitted 2026-12-29 17:50 UTC, accepted 2026-12-29 17:51 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246m_fiber.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_fiber`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246m_fiber

namespace LarsenShiftedCarmichael

theorem p246m_fiber (y z : ℝ) (hz : 0 < z) (hyz : y < 2 * (z / 2) ^ 7) (G : Finset ℕ)
    (hG : ∀ p ∈ G, p.Prime ∧ z / 2 ≤ (p : ℝ)) (T : ℕ → Finset ℕ)
    (hT : ∀ p ∈ G, ∀ k ∈ T p, 1 ≤ k) (W : Finset ℕ)
    (hW : ∀ p ∈ G, ∀ k ∈ T p, 2 * p * k + 1 ∈ W) (hWy : ∀ q ∈ W, (q : ℝ) ≤ y) :
    ∑ p ∈ G, (T p).card ≤ 6 * W.card := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_fiber

end LarsenShiftedCarmichael
