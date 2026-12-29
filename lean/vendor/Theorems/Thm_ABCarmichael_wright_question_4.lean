/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.wright_question_4`, Prove2Me theorem 284b31c1-c8d8-5ea0-bfff-12c29b0ed794
  https://prove2.me/theorems/284b31c1-c8d8-5ea0-bfff-12c29b0ed794
Statement by vincentmele, published 2026-12-22 20:43 UTC.
Proof used: accepted submission 79a8d9fd-eff5-43f3-aa9b-30e4d7992960 by vincentmele,
  submitted 2026-12-23 06:28 UTC, accepted 2026-12-23 08:05 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_wright_question_4.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_wright_question_4`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_wright_question_4
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem wright_question_4 :
    (GRHStatement → ∀ a : ℤ, a ≠ 0 → ∀ Q : ℕ, Q.Prime → Odd Q → ¬ (Q : ℤ) ∣ a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsABCarmichael a a n ∧ Nat.Coprime n a.natAbs ∧ Q ∣ n ∧
          (n : ℝ) ≤ T}.ncard : ℝ)) ∧
    (∀ a : ℤ, a ≠ 0 → ∀ n : ℕ, IsABCarmichael a a n → Nat.Coprime n a.natAbs → ¬ Even n) := by
  p2m_close @P2MRelease.sol_ABCarmichael_wright_question_4

end ABCarmichael
