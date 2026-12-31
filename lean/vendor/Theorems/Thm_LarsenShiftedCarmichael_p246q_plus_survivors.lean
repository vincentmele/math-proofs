/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246q_plus_survivors`, Prove2Me theorem 57887930-0c18-5587-9127-560b8a646918
  https://prove2.me/theorems/57887930-0c18-5587-9127-560b8a646918
Statement by vincentmele, published 2026-12-30 22:25 UTC.
Proof used: accepted submission ef49aa74-a811-4185-a259-2ee385101b47 by vincentmele,
  submitted 2026-12-30 22:33 UTC, accepted 2026-12-30 22:36 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246q_plus_survivors.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 22:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_plus_survivors`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246q_plus_survivors

namespace LarsenShiftedCarmichael

theorem p246q_plus_survivors (M : ℝ) (hM : 0 < M) : ∃ c : ℝ, 0 < c ∧ ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 ≤ q) →
    ∑ q ∈ S, 1 / ((q : ℝ) - 1) ≤ M → ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z →
      c * Z / Real.log Z ≤ ((((Finset.Ioc Z (2 * Z)).filter
        (fun p : ℕ => p.Prime ∧ ∀ q ∈ S, ¬ q ∣ p + 1)).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_plus_survivors

end LarsenShiftedCarmichael
