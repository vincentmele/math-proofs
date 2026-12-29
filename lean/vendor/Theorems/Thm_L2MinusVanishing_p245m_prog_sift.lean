/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245m_prog_sift`, Prove2Me theorem d8116c2e-3b7e-549c-9a32-5ecd8b4cb3aa
  https://prove2.me/theorems/d8116c2e-3b7e-549c-9a32-5ecd8b4cb3aa
Statement by vincentmele, published 2026-12-27 03:07 UTC.
Proof used: accepted submission 3cda4c09-a445-4dcd-866e-252bd9987ed9 by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245m_prog_sift.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245m_prog_sift`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245m_prog_sift

namespace L2MinusVanishing

theorem p245m_prog_sift (Y : ℝ) (q b : ℕ) (hq : 1 ≤ q) (y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ ¬ p ∣ q) (hY : 0 ≤ Y) :
    (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
      (Y / q) / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0) +
        2 * ∑ d ∈ (∏ p ∈ Q, p).divisors, if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card else 0 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245m_prog_sift

end L2MinusVanishing
