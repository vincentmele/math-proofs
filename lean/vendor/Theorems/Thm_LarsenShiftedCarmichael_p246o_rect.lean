/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246o_rect`, Prove2Me theorem 83e4be26-9264-57fc-8d5d-b23406e4ce0a
  https://prove2.me/theorems/83e4be26-9264-57fc-8d5d-b23406e4ce0a
Statement by vincentmele, published 2026-12-30 04:45 UTC.
Proof used: accepted submission 7f3d2e53-19fc-4123-af4f-24331c874658 by vincentmele,
  submitted 2026-12-30 04:47 UTC, accepted 2026-12-30 04:48 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246o_rect.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246o_rect`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246o_rect

namespace LarsenShiftedCarmichael

theorem p246o_rect (x σ₁ κ T : ℝ) (hx : 0 < x) (hσ₁ : 0 < σ₁) (hσ₁1 : σ₁ < 1) (hκ : 1 < κ)
    (hT : 0 < T)
    (hzf : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ κ → |s.im| ≤ T → s ≠ 1 → riemannZeta s ≠ 0) :
    Complex.I * (∫ t in (-T)..T, (x : ℂ) ^ ((κ : ℂ) + t * Complex.I) /
        (((κ : ℂ) + t * Complex.I) * ((κ : ℂ) + t * Complex.I + 1) *
          riemannZeta ((κ : ℂ) + t * Complex.I))) -
      Complex.I * (∫ t in (-T)..T, (x : ℂ) ^ ((σ₁ : ℂ) + t * Complex.I) /
        (((σ₁ : ℂ) + t * Complex.I) * ((σ₁ : ℂ) + t * Complex.I + 1) *
          riemannZeta ((σ₁ : ℂ) + t * Complex.I))) =
    (∫ u in σ₁..κ, (x : ℂ) ^ ((u : ℂ) + T * Complex.I) /
        (((u : ℂ) + T * Complex.I) * ((u : ℂ) + T * Complex.I + 1) *
          riemannZeta ((u : ℂ) + T * Complex.I))) -
      ∫ u in σ₁..κ, (x : ℂ) ^ ((u : ℂ) - T * Complex.I) /
        (((u : ℂ) - T * Complex.I) * ((u : ℂ) - T * Complex.I + 1) *
          riemannZeta ((u : ℂ) - T * Complex.I)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246o_rect

end LarsenShiftedCarmichael
