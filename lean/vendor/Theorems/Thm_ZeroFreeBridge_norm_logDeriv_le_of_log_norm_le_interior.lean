/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ZeroFreeBridge.norm_logDeriv_le_of_log_norm_le_interior`, Prove2Me theorem e46b601f-53e0-4046-97cf-3a2754f81257
  https://prove2.me/theorems/e46b601f-53e0-4046-97cf-3a2754f81257
Statement by Johan Mercedes, published 2026-10-28 07:59 UTC.
Proof used: accepted submission 978f2304-75bf-4911-95dc-519e94a5be91 by Johan Mercedes,
  submitted 2026-10-28 07:59 UTC, accepted 2026-10-28 08:02 UTC;
  its module is `vendor/Proofs/Sol_ZeroFreeBridge_norm_logDeriv_le_of_log_norm_le_interior.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-28 07:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ZeroFreeBridge_norm_logDeriv_le_of_log_norm_le_interior`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Theorems.Thm_ZeroFreeBridge_log_branch_of_analytic_nonvanishing
import P2MRelease.Close
import Proofs.Sol_ZeroFreeBridge_norm_logDeriv_le_of_log_norm_le_interior
/- PHASE 4 (dVP frontier, the CENTRE→EVALUATION-POINT transfer — item 3, the sole remaining hard core):
   bound the entire part `logDeriv g` at an INTERIOR point `z₀`, not just the centre.

   `DlvpBCDeriv.norm_deriv_le_of_re_le` bounds `‖logDeriv g c‖` at the disk CENTRE.  The dVP BC-SUM
   (`bc_sum_blaschke`) needs `‖logDeriv g z₀‖` at the EVALUATION point `z₀` (off-centre, `Re ≈ 1`).
   Borel–Carathéodory turns the one-sided oscillation bound `log‖g w‖ - log‖g c‖ ≤ M'` on `ball c R`
   into a TWO-sided value bound `‖h w - h c‖ ≤ 2M'‖w-c‖/(R-‖w-c‖)` (`h = log g`, `Re h = log‖g‖`), for
   EVERY interior `w` — not just on one sphere.  A Cauchy estimate on the sphere `‖w - z₀‖ = (R-ρ)/2`
   (`ρ = ‖z₀-c‖`), which lies inside `ball c R`, then bounds the derivative at `z₀`:

     `‖logDeriv g z₀‖ ≤ 4 M' (R + ρ) / (R - ρ)²`.

   The `2M'‖w‖/(R-‖w‖)` value bound is increasing in `‖w‖`, so on that sphere it is `≤ 2M'(R+ρ)/(R-ρ)`;
   dividing by the Cauchy radius `(R-ρ)/2` gives the stated constant.  With `M' = O(L)` and `ρ, R = O(1)`
   this is `O(L)` — exactly `bc_sum_blaschke`'s `Bg`.  conjecture1_proved = False (NOT a proof of RH).
-/


open Complex Metric

section
namespace ZeroFreeBridge
end ZeroFreeBridge
open ZeroFreeBridge




theorem ZeroFreeBridge.norm_logDeriv_le_of_log_norm_le_interior {g : ℂ → ℂ} {c z₀ : ℂ} {R M' : ℝ}
    (hM' : 0 < M') (hρ : ‖z₀ - c‖ < R)
    (hg : DifferentiableOn ℂ g (ball c R)) (hne : ∀ z ∈ ball c R, g z ≠ 0)
    (hbound : ∀ z ∈ ball c R, Real.log ‖g z‖ - Real.log ‖g c‖ ≤ M') :
    ‖logDeriv g z₀‖ ≤ 4 * M' * (R + ‖z₀ - c‖) / (R - ‖z₀ - c‖) ^ 2 := by p2m_close @P2MRelease.sol_ZeroFreeBridge_norm_logDeriv_le_of_log_norm_le_interior
