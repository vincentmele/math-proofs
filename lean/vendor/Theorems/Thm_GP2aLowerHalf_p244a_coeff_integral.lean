/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244a_coeff_integral`, Prove2Me theorem 661f685a-045b-5a28-a879-28b908f149b1
  https://prove2.me/theorems/661f685a-045b-5a28-a879-28b908f149b1
Statement by vincentmele, published 2026-12-27 00:58 UTC.
Proof used: accepted submission 609167cd-92f0-4355-b10f-8ffc52a4294d by vincentmele,
  submitted 2026-12-27 01:18 UTC, accepted 2026-12-27 01:22 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244a_coeff_integral.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 00:58 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244a_coeff_integral`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244a_coeff_integral

namespace GP2aLowerHalf

theorem p244a_coeff_integral (G : Polynomial ℂ) (R : ℕ) :
    (∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ)) *
        G.eval (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)))) = G.coeff R := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244a_coeff_integral

end GP2aLowerHalf
