/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246q_survivors`, Prove2Me theorem a56df4bc-849f-5394-848b-f987abdcfd87
  https://prove2.me/theorems/a56df4bc-849f-5394-848b-f987abdcfd87
Statement by vincentmele, published 2026-12-29 21:42 UTC.
Proof used: accepted submission b6fe557a-9712-4d9a-9c85-ebb57a6683b8 by vincentmele,
  submitted 2026-12-29 21:49 UTC, accepted 2026-12-29 21:52 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246q_survivors.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_survivors`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246q_survivors

namespace LarsenShiftedCarmichael

theorem p246q_survivors (M : ℝ) (hM : 0 < M) : ∃ c : ℝ, 0 < c ∧ ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 ≤ q) →
    ∑ q ∈ S, 1 / ((q : ℝ) - 1) ≤ M → ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z →
      c * Z / Real.log Z ≤ ((((Finset.Ioc Z (2 * Z)).filter
        (fun p : ℕ => p.Prime ∧ ∀ q ∈ S, ¬ q ∣ p - 1)).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_survivors

end LarsenShiftedCarmichael
