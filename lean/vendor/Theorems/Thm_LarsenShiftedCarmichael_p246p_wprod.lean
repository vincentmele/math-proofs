/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246p_wprod`, Prove2Me theorem 1fbb4109-3a70-5461-93a3-a3f29e978e97
  https://prove2.me/theorems/1fbb4109-3a70-5461-93a3-a3f29e978e97
Statement by vincentmele, published 2026-12-29 18:24 UTC.
Proof used: accepted submission 54d0f0f8-312e-4c8c-adad-e01c01937ac8 by vincentmele,
  submitted 2026-12-29 18:26 UTC, accepted 2026-12-29 18:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246p_wprod.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_wprod`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246p_wprod

namespace LarsenShiftedCarmichael

theorem p246p_wprod :
    ∃ C : ℝ, 0 < C ∧
      (∀ (z : ℝ) (E : Finset ℕ), 3 ≤ z →
        ∏ p ∈ (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧ p ∉ E),
            (1 - 2 / (p : ℝ)) ≤
          C * Real.exp (2 * ∑ p ∈ E.filter Nat.Prime, (1 : ℝ) / p) / Real.log z ^ 2) ∧
      (∃ Y₁ : ℝ, ∀ y : ℝ, Y₁ ≤ y →
        ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 100) ≤ (p : ℝ)), (1 : ℝ) / p ≤ 7) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_wprod

end LarsenShiftedCarmichael
