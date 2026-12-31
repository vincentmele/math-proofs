/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_twoval`, Prove2Me theorem 5038a035-66c5-54e4-b069-d77913f50256
  https://prove2.me/theorems/5038a035-66c5-54e4-b069-d77913f50256
Statement by vincentmele, published 2026-12-30 02:15 UTC.
Proof used: accepted submission e524b892-d827-4130-b9d2-160252ee50ae by vincentmele,
  submitted 2026-12-30 02:40 UTC, accepted 2026-12-30 02:46 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_twoval.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:15 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_twoval`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_twoval

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_twoval (a : ℤ) (ha : a = 1 ∨ a = -1) (ι : ℝ) (hι : 0 < ι) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ d d' : ℕ, 0 < d → 0 < d' → d ≠ d' →
      (d : ℝ) ≤ x → (d' : ℝ) ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
          (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧ (((d' * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) ≤
        C * (∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ))) * Real.log (Real.log x) * x /
          Real.log x ^ 3 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_twoval

end LarsenShiftedCarmichael
