/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ACarmichael.card_large_prime_divisors`, Prove2Me theorem 081c15c0-c437-5a8f-a38a-c7eed331e782
  https://prove2.me/theorems/081c15c0-c437-5a8f-a38a-c7eed331e782
Statement by vincentmele, published 2026-12-22 15:44 UTC.
Proof used: accepted submission a039b873-3f42-45f7-b7d5-b05009bb24eb by vincentmele,
  submitted 2026-12-22 16:02 UTC, accepted 2026-12-22 16:03 UTC;
  its module is `vendor/Proofs/Sol_ACarmichael_card_large_prime_divisors.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 15:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ACarmichael_card_large_prime_divisors`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_card_large_prime_divisors
open Real Filter
open scoped Topology

namespace ACarmichael

theorem card_large_prime_divisors (M : ℕ) (hM : M ≠ 0) (r : ℝ) (hr : 1 < r) :
    ((M.primeFactors.filter (fun p : ℕ => r < p)).card : ℝ) * Real.log r ≤ Real.log M := by
  p2m_close @P2MRelease.sol_ACarmichael_card_large_prime_divisors

end ACarmichael
