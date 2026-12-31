/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `TaoFivePrimes.rh_high_height_complex_stirling`, Prove2Me theorem 552fceda-6502-4e94-b148-56f1d48d8dad
  https://prove2.me/theorems/552fceda-6502-4e94-b148-56f1d48d8dad
Statement by raresbuhai, published 2026-10-14 12:17 UTC.
Proof used: accepted submission e3a2ddbe-f006-4eb2-bda3-7c9047d0b6eb by raresbuhai,
  submitted 2026-10-14 12:17 UTC, accepted 2026-10-14 12:18 UTC;
  its module is `vendor/Proofs/Sol_TaoFivePrimes_rh_high_height_complex_stirling.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-14 12:17 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_TaoFivePrimes_rh_high_height_complex_stirling`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_TaoFivePrimes_rh_high_height_complex_stirling

theorem TaoFivePrimes.rh_high_height_complex_stirling :
  (∀ (z : ℂ), 0<z.re → 1≤z.im →
    ∃ ρ : ℂ, ‖ρ‖≤1/z.im^3 ∧
      Complex.Gamma z=Complex.exp ((z-1/2)*Complex.log z-z+(Real.log (2*Real.pi):ℂ)/2+1/(12*z)+ρ)) ∧
  (∀ (z : ℂ), 0<z.re → 1≤z.im →
    ‖Complex.Gamma z-Complex.exp ((z-1/2)*Complex.log z-z+(Real.log (2*Real.pi):ℂ)/2+1/(12*z))‖≤2*‖Complex.Gamma z‖/z.im^3) := by p2m_close @P2MRelease.sol_TaoFivePrimes_rh_high_height_complex_stirling
