/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246t_kmod`, Prove2Me theorem 9c92f3bc-269e-5fdb-bed8-09e47300b8f4
  https://prove2.me/theorems/9c92f3bc-269e-5fdb-bed8-09e47300b8f4
Statement by vincentmele, published 2026-12-30 10:23 UTC.
Proof used: accepted submission 5b3985eb-fe1e-46ac-8f01-de660ff00ea2 by vincentmele,
  submitted 2026-12-30 10:37 UTC, accepted 2026-12-30 10:41 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246t_kmod.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 10:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246t_kmod`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246t_kmod

namespace LarsenShiftedCarmichael

theorem p246t_kmod (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (hn2 : 2 ≤ n) (σ : ℝ)
    (hx : 2 * (n : ℝ) * (3 / 2 - (σ + (m : ℝ))) = 1)
    (hcos : 1 / 16 ≤ Real.cos (Real.pi * σ / 2) ^ 2) (hsin : 1 / 4 ≤ Real.sin (Real.pi * σ) ^ 2)
    (t : ℝ) :
    (1 / 2 ≤ |t| →
      (Real.pi * (1 / 4 + t ^ 2)) ^ n ≤
        8 ^ r1 * Real.sqrt (9 / 4 + t ^ 2) * Real.exp (3 / t ^ 2) *
          (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))‖ ^ (2 * n) *
            ‖2 * Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ^ (2 * r1) *
            ‖2 * Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * r2))) ∧
    (|t| ≤ 1 / 2 →
      1 ≤ 400 ^ n * 4 ^ r1 *
          (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))‖ ^ (2 * n) *
            ‖2 * Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ^ (2 * r1) *
            ‖2 * Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * r2))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246t_kmod

end LarsenShiftedCarmichael
