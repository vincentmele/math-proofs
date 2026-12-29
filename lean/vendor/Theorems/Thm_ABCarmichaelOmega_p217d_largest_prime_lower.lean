/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217d_largest_prime_lower`, Prove2Me theorem 5890511b-bfc9-5cc8-a92e-879844149703
  https://prove2.me/theorems/5890511b-bfc9-5cc8-a92e-879844149703
Statement by vincentmele, published 2026-12-25 04:36 UTC.
Proof used: accepted submission 4b1284e2-67df-440c-870f-9b28c450ccaa by vincentmele,
  submitted 2026-12-25 04:39 UTC, accepted 2026-12-25 04:40 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217d_largest_prime_lower.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217d_largest_prime_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217d_largest_prime_lower
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217d_largest_prime_lower (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Squarefree n →
    1 - η ≤ Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log (Real.log (n : ℝ)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217d_largest_prime_lower

end ABCarmichaelOmega
