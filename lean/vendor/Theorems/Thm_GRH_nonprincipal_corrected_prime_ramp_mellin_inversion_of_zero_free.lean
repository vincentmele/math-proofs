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
