/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.cauchy_bound_size`, Prove2Me theorem 0d7db20c-ad6f-5ca8-b817-91a04b1a3e51
  https://prove2.me/theorems/0d7db20c-ad6f-5ca8-b817-91a04b1a3e51
Statement by vincentmele, published 2026-12-26 21:04 UTC.
Proof used: accepted submission ba38d2f9-2c04-45af-bcdd-4c937fd8783f by vincentmele,
  submitted 2026-12-27 01:58 UTC, accepted 2026-12-27 02:04 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_cauchy_bound_size.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_cauchy_bound_size`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_cauchy_bound_size

namespace GP2aLowerHalf

theorem cauchy_bound_size (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 3) (n' : ℕ) (hn' : 1 ≤ n')
    (κ : ℕ) (z : Fin n' → ℂ) (ζ : Fin κ → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (hζ : ∀ j, ‖ζ j‖ ≤ 1)
    (hsum : ‖∑ i, z i‖ ≤ 3 * η * n') (ρ : ℝ) (hρ₀ : 0 < ρ) (hρη : ρ ≤ η) (hρ4 : ρ ≤ 1 / 4)
    (m : ℕ) (hm : (m : ℝ) = ρ * n') :
    ‖((∏ i, (Polynomial.C (1 - (ρ : ℂ)) + Polynomial.C ((ρ : ℂ) * z i) * Polynomial.X)) *
        ∏ j, (Polynomial.C ((1 : ℂ) / 2) * (1 + Polynomial.C (ζ j) * Polynomial.X))).coeff (m + κ / 2)‖ ≤
      (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
        Real.exp (4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n')) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_cauchy_bound_size

end GP2aLowerHalf
