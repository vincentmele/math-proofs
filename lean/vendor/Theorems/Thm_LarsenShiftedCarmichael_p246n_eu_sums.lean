/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_eu_sums`, Prove2Me theorem d6daec33-bad9-5c9d-8ad4-38ff0a8ab341
  https://prove2.me/theorems/d6daec33-bad9-5c9d-8ad4-38ff0a8ab341
Statement by vincentmele, published 2026-12-30 05:25 UTC.
Proof used: accepted submission 23b5b1a1-1a58-408c-85ea-69372ad619c3 by vincentmele,
  submitted 2026-12-30 05:30 UTC, accepted 2026-12-30 05:33 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_eu_sums.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 05:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_sums`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_eu_sums

namespace LarsenShiftedCarmichael

theorem p246n_eu_sums : ∃ A₂ : ℝ, 0 < A₂ ∧ ∀ s : ℕ, 3 ≤ s → ∀ (N : ℕ) (B : Finset ℕ), B.card ≤ 3 →
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (if p ∈ B then 2 * (s : ℝ) else if p ≤ 4 * s ^ 2 then 3 * s * (p : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1)))
        else 5 * (s : ℝ) ^ 2 * ((p : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1)))) ^ 2) ≤
      A₂ * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_sums

end LarsenShiftedCarmichael
