/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_two_part`, Prove2Me theorem 62388fbe-c644-56fd-9db8-a8884e8c4038
  https://prove2.me/theorems/62388fbe-c644-56fd-9db8-a8884e8c4038
Statement by vincentmele, published 2026-12-30 03:25 UTC.
Proof used: accepted submission a5002e03-a419-4794-8196-e7c0ecf0b2e4 by vincentmele,
  submitted 2026-12-30 03:26 UTC, accepted 2026-12-30 03:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_two_part.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 03:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_two_part`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_two_part

namespace LarsenShiftedCarmichael

theorem p246z_two_part (k T : ℕ) (hk4 : k % 4 = 2)
    (hT : ∀ p : ℕ, p.Prime → p ∣ k / 2 → ¬ 2 ^ T ∣ p - 1) :
    padicValNat 2 (Nat.totient k) ≤ (T - 1) * (k / 2).primeFactors.card := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_two_part

end LarsenShiftedCarmichael
