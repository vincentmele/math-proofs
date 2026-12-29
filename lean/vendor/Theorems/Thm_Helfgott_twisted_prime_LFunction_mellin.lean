/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Helfgott.twisted_prime_LFunction_mellin`, Prove2Me theorem ed8e6df2-839c-448b-842f-a96c8fdab1b2
  https://prove2.me/theorems/ed8e6df2-839c-448b-842f-a96c8fdab1b2
Statement by raresbuhai, published 2026-10-05 08:48 UTC.
Proof used: accepted submission e0f6a934-7a45-4028-b86d-948b6882e9b8 by raresbuhai,
  submitted 2026-10-05 08:53 UTC, accepted 2026-10-05 09:17 UTC;
  its module is `vendor/Proofs/Sol_Helfgott_twisted_prime_LFunction_mellin.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-05 08:48 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Helfgott_twisted_prime_LFunction_mellin`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P2MRelease.Close
import Proofs.Sol_Helfgott_twisted_prime_LFunction_mellin
open MeasureTheory Set



theorem Helfgott.twisted_prime_LFunction_mellin (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (σ x : ℝ) (hσ : 1 < σ) (hx : 0 < x)
    (f : ℝ → ℂ) (hf : MellinConvergent f (σ : ℂ))
    (hF : Complex.VerticalIntegrable (mellin f) σ)
    (hcont : ContinuousOn f (Ioi (0 : ℝ))) :
    Integrable (fun t : ℝ =>
      (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
      mellin f ((σ : ℂ) + (t : ℂ) * Complex.I) *
      (-deriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) /
        χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I))) ∧
    HasSum (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * f ((n : ℝ) / x))
      ((1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        mellin f ((σ : ℂ) + (t : ℂ) * Complex.I) *
        (-deriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) /
          χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I))) := by p2m_close @P2MRelease.sol_Helfgott_twisted_prime_LFunction_mellin
