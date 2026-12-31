/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246g_l2_sieve_lower`, Prove2Me theorem 58459528-aace-5991-a9fd-731a6fa78fd7
  https://prove2.me/theorems/58459528-aace-5991-a9fd-731a6fa78fd7
Statement by vincentmele, published 2026-12-29 17:40 UTC.
Proof used: accepted submission a41e7529-c68f-4f62-96cb-61d55cb8e9c1 by vincentmele,
  submitted 2026-12-29 17:44 UTC, accepted 2026-12-29 17:45 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246g_l2_sieve_lower.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_sieve_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246g_l2_sieve_lower

namespace LarsenShiftedCarmichael

theorem p246g_l2_sieve_lower (S : BoundingSieve) (μ : ℕ → ℝ)
    (hμ : ∀ n : ℕ, n ∣ S.prodPrimes → ∑ d ∈ n.divisors, μ d ≤ if n = 1 then 1 else 0) :
    S.totalMass * S.mainSum μ - S.errSum μ ≤ S.siftedSum := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_sieve_lower

end LarsenShiftedCarmichael
