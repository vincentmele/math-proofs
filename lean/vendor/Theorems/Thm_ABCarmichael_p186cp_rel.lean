/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cp_rel`, Prove2Me theorem 3cd6fe2b-f14b-5ee2-819c-b7185d2b1350
  https://prove2.me/theorems/3cd6fe2b-f14b-5ee2-819c-b7185d2b1350
Statement by vincentmele, published 2026-12-23 04:47 UTC.
Proof used: accepted submission cb2a41d4-125a-4070-a6cb-1bd65e9e937a by vincentmele,
  submitted 2026-12-23 04:53 UTC, accepted 2026-12-23 04:54 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cp_rel.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:47 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cp_rel`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_rel
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_rel (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (X : ℝ) (hX : 0 < X)
    (hbig : (c : ℝ) * X + |(a : ℝ)| < (0.55 * X) ^ 2) (hcX : (c : ℝ) < 0.55 * X)
    (haX : |(a : ℝ)| < 0.55 * X) (q : ℕ) (hq : q.Prime) (hq1 : 0.55 * X < q)
    (hq2 : (q : ℝ) < 0.95 * X) (S : Set ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ 0.55 * X < r ∧ (r : ℝ) < 0.95 * X ∧
      (((r : ℤ) ∣ (c : ℤ) * q - a) ∨ ((q : ℤ) ∣ (c : ℤ) * r - a))) :
    S.ncard ≤ 2 := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_rel

end ABCarmichael
