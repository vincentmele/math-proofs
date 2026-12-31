/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246t_refl`, Prove2Me theorem 9d8a45cb-87ae-5ed0-ac7f-c8cdf4d08ae3
  https://prove2.me/theorems/9d8a45cb-87ae-5ed0-ac7f-c8cdf4d08ae3
Statement by vincentmele, published 2026-12-30 10:22 UTC.
Proof used: accepted submission 965f1e66-ac8c-4dcd-8ba9-91aeb160d2c6 by vincentmele,
  submitted 2026-12-30 10:29 UTC, accepted 2026-12-30 10:31 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246t_refl.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 10:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246t_refl`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246t_refl

namespace LarsenShiftedCarmichael

theorem p246t_refl (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (s : ℂ) (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    (Complex.Gammaℝ (1 - s) ^ r1 * Complex.Gammaℂ (1 - s) ^ r2) /
        (Complex.Gammaℝ s ^ r1 * Complex.Gammaℂ s ^ r2) =
      Complex.exp ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s) *
          (∏ j ∈ Finset.range m, (s + (j : ℂ))) ^ n /
        (Complex.Gamma (s + (m : ℂ)) ^ n * (2 * Complex.cos ((Real.pi : ℂ) * s / 2)) ^ r1 *
          (2 * Complex.sin ((Real.pi : ℂ) * s)) ^ r2) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246t_refl

end LarsenShiftedCarmichael
