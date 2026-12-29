/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186ct_bt`, Prove2Me theorem 6b7d84b1-8dc3-5c64-9ae7-fac9288ea1ac
  https://prove2.me/theorems/6b7d84b1-8dc3-5c64-9ae7-fac9288ea1ac
Statement by vincentmele, published 2026-12-23 07:07 UTC.
Proof used: accepted submission 3b6a470f-f3e0-448a-9a7f-426e2d15e5b0 by vincentmele,
  submitted 2026-12-23 07:13 UTC, accepted 2026-12-23 07:14 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186ct_bt.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186ct_bt`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186ct_bt
open Real Filter
open scoped Topology

namespace ABCarmichael
theorem p186ct_bt (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) (j : ℤ) (t z : ℝ), 1 ≤ q → IsCoprime j (q : ℤ) → 0 ≤ t → K * q ≤ z →
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
        (2 + ε) * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186ct_bt
end ABCarmichael
