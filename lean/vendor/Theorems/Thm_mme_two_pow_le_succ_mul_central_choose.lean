/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `mme_two_pow_le_succ_mul_central_choose`, Prove2Me theorem a2381689-cf99-433f-8540-4c1163dedec1
  https://prove2.me/theorems/a2381689-cf99-433f-8540-4c1163dedec1
Statement by marwahaha, published 2026-08-27 11:04 UTC.
Proof used: accepted submission 27153d68-141b-49e4-b5b8-cd38aeda743c by marwahaha,
  submitted 2026-08-27 11:05 UTC, accepted 2026-08-27 11:05 UTC;
  its module is `vendor/Proofs/Sol_mme_two_pow_le_succ_mul_central_choose.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-27 11:04 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_mme_two_pow_le_succ_mul_central_choose`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib.Data.Nat.Choose.Sum
import P2MRelease.Close
import Proofs.Sol_mme_two_pow_le_succ_mul_central_choose

open BigOperators Finset

set_option autoImplicit false

theorem mme_two_pow_le_succ_mul_central_choose (n : ℕ) :
    2 ^ n ≤ (n + 1) * Nat.choose n (n / 2) := by
  p2m_close @P2MRelease.sol_mme_two_pow_le_succ_mul_central_choose
