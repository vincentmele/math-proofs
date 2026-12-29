/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GRH.nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free`, Prove2Me theorem d79e18ee-fc32-4c3c-bf2e-8f5561a90c14
  https://prove2.me/theorems/d79e18ee-fc32-4c3c-bf2e-8f5561a90c14
Statement by GeorgeCoote, published 2026-11-21 17:25 UTC.
Proof used: accepted submission bfa5d620-a662-4b4c-8d9f-a1649986ea24 by Yi,
  submitted 2026-11-21 18:02 UTC, accepted 2026-11-21 18:03 UTC;
  its module is `vendor/Proofs/Sol_GRH_nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-21 17:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GRH_nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import P2MRelease.Close
import Proofs.Sol_GRH_nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free

open Finset ArithmeticFunction MeasureTheory

namespace GRH

theorem nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (α σ : ℝ) (hα : 0 < α) (hασ : α < σ) (hσ : σ < 1)
    (hZero : ∀ z : ℂ, α < z.re → χ.LFunction z ≠ 0) :
    let s (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let F (t : ℝ) : ℂ := -logDeriv χ.LFunction (s t) / (s t * (s t - 1))
    Integrable F ∧ ∀ y : ℝ, 1 < y →
      (∑ n ∈ range (⌊y⌋₊ + 1), (vonMangoldt n : ℂ) * χ (n : ZMod q) *
        (max (y / (n : ℝ) - 1) 0 : ℝ)) +
        (y : ℂ) * (deriv χ.LFunction 1 / χ.LFunction 1) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, (y : ℂ) ^ s t * F t := by
  p2m_close @P2MRelease.sol_GRH_nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free

end GRH
