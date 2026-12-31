/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MertensTheorems.sum_log_div_prime_le`, Prove2Me theorem d09af852-f479-4509-a198-8f0ba56f9115
  https://prove2.me/theorems/d09af852-f479-4509-a198-8f0ba56f9115
Statement by cm_beta, published 2026-09-21 12:17 UTC.
Proof used: accepted submission 61e5398b-7508-41a2-840c-b2be94d0b768 by cm_beta,
  submitted 2026-09-21 12:17 UTC, accepted 2026-09-21 12:17 UTC;
  its module is `vendor/Proofs/Sol_MertensTheorems_sum_log_div_prime_le.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-09-21 12:17 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MertensTheorems_sum_log_div_prime_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_MertensTheorems_sum_log_div_prime_le

namespace MertensTheorems

theorem sum_log_div_prime_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log p / p
      ≤ Real.log N + (Real.log 4 + 4) := by p2m_close @P2MRelease.sol_MertensTheorems_sum_log_div_prime_le

end MertensTheorems
