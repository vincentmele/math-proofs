/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_fiber`, Prove2Me theorem 33857058-5c6b-5eca-99aa-b58463f025fb
  https://prove2.me/theorems/33857058-5c6b-5eca-99aa-b58463f025fb
Statement by vincentmele, published 2026-12-30 02:12 UTC.
Proof used: accepted submission 4093122c-b47f-40df-9c99-06175f3b89c8 by vincentmele,
  submitted 2026-12-30 02:20 UTC, accepted 2026-12-30 02:21 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_fiber.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_fiber`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_fiber

namespace LarsenShiftedCarmichael

theorem p246u_fiber (x z : ℝ) (hz : 1 < z) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ z < p)
    (S : ℕ → Finset ℕ) (hS : ∀ p ∈ P, ∀ k' ∈ S p, 1 ≤ k' ∧ ((2 * p * k' : ℕ) : ℝ) ≤ x) :
    ∑ p ∈ P, ((S p).card : ℝ) ≤
      (Real.log x / Real.log z) * ((P.biUnion fun p => (S p).image fun k' => 2 * p * k').card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_fiber

end LarsenShiftedCarmichael
