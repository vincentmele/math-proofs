/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246m_mult`, Prove2Me theorem c08aef5e-329a-550e-898f-6182cf539a9d
  https://prove2.me/theorems/c08aef5e-329a-550e-898f-6182cf539a9d
Statement by vincentmele, published 2026-12-29 17:44 UTC.
Proof used: accepted submission 4c200904-c135-4709-a4d3-7c9a55e5b0c6 by vincentmele,
  submitted 2026-12-29 17:51 UTC, accepted 2026-12-29 17:52 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246m_mult.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_mult`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246m_mult

namespace LarsenShiftedCarmichael

theorem p246m_mult (z : ℝ) (hz : 0 < z) (G : Finset ℕ) (hG : ∀ p ∈ G, p.Prime ∧ z / 2 ≤ (p : ℝ))
    (M : ℕ) (hM : (M : ℝ) < (z / 2) ^ 4) (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ p ∈ G, ∑ q ∈ (Finset.Icc 1 M).filter (fun q => 2 * p ∣ q), f q ≤
      3 * ∑ q ∈ Finset.Icc 1 M, f q := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_mult

end LarsenShiftedCarmichael
