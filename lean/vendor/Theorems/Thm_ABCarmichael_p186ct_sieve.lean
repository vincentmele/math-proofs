/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186ct_sieve`, Prove2Me theorem a8185b0c-0695-5fed-9d01-47441c556c3c
  https://prove2.me/theorems/a8185b0c-0695-5fed-9d01-47441c556c3c
Statement by vincentmele, published 2026-12-23 07:06 UTC.
Proof used: accepted submission 2fdb0843-836e-448f-98ae-ba1faf2e6067 by vincentmele,
  submitted 2026-12-23 07:11 UTC, accepted 2026-12-23 07:13 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186ct_sieve.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186ct_sieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186ct_sieve
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186ct_sieve (q : ℕ) (j : ℤ) (t z y : ℝ) (hq : 1 ≤ q)
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hy : 1 < y) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log y) + 2 * y * (1 + Real.log y) ^ 3 +
        Real.sqrt y := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186ct_sieve

end ABCarmichael
