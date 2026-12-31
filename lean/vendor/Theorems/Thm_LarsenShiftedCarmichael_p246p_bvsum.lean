/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246p_bvsum`, Prove2Me theorem 06086c49-f0d4-521d-a40a-14946fb70f46
  https://prove2.me/theorems/06086c49-f0d4-521d-a40a-14946fb70f46
Statement by vincentmele, published 2026-12-29 18:23 UTC.
Proof used: accepted submission bff6b027-aed7-4a09-b52c-c0774beef8a0 by vincentmele,
  submitted 2026-12-29 18:27 UTC, accepted 2026-12-29 18:28 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246p_bvsum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_bvsum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246p_bvsum

namespace LarsenShiftedCarmichael

theorem p246p_bvsum : ∀ a : ℤ, (a = 1 ∨ a = -1) → ∀ (N : ℕ) (c : ℤ), 0 < N → Int.gcd c N = 1 →
    Int.gcd (c - a) N = 1 →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (D : ℕ) (s : Finset ℕ), (D : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) →
      (∀ d ∈ s, Squarefree d ∧ Nat.Coprime d N ∧ d < D) →
      ∑ d ∈ s, |(((Finset.Ico n (2 * n)).filter
            (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ c [ZMOD N] ∧ d ∣ halfShift a p)).card : ℝ) -
          (∏ q ∈ d.primeFactors, (if q = 2 then (1 / 2 : ℝ) else 1 / ((q : ℝ) - 1))) *
            (((∫ t in (2 : ℝ)..((2 * n - 1 : ℕ) : ℝ), 1 / Real.log t) -
              ∫ t in (2 : ℝ)..((n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N : ℝ))| ≤
        (n : ℝ) / Real.log n ^ 3 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_bvsum

end LarsenShiftedCarmichael
