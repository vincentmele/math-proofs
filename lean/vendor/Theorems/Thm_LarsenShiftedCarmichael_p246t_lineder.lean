/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246t_lineder`, Prove2Me theorem 88259c82-af12-5eed-84f6-e62d9c70c91c
  https://prove2.me/theorems/88259c82-af12-5eed-84f6-e62d9c70c91c
Statement by vincentmele, published 2026-12-30 10:22 UTC.
Proof used: accepted submission 58c9a04c-426b-4d0b-a00f-2952224433c2 by vincentmele,
  submitted 2026-12-30 10:34 UTC, accepted 2026-12-30 10:37 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246t_lineder.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 10:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246t_lineder`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246t_lineder

namespace LarsenShiftedCarmichael

theorem p246t_lineder (n r1 r2 m k : ℕ) (hn : r1 + 2 * r2 = n) (σ : ℝ)
    (hσ : ∀ j : ℤ, σ ≠ (j : ℝ)) (hm : 0 < σ + (m : ℝ)) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, f t =
      (Complex.Gammaℝ (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ r1 *
          Complex.Gammaℂ (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ r2) /
        ((Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I) ^ r1 *
            Complex.Gammaℂ ((σ : ℂ) + (t : ℂ) * Complex.I) ^ r2) *
          ∏ j ∈ Finset.range k, (((σ : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))
    (L : ℝ → ℂ)
    (hL : ∀ t : ℝ, L t =
      (n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ)
        - (n : ℂ) * Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))
        + (r1 : ℂ) * ((Real.pi : ℂ) / 2) *
            (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2) /
              Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2))
        - (r2 : ℂ) * (Real.pi : ℂ) *
            (Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) /
              Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
        + (n : ℂ) * ∑ j ∈ Finset.range m, 1 / ((σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))
        - ∑ j ∈ Finset.range k, 1 / ((σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))) :
    (∀ t : ℝ, HasDerivAt f (f t * (Complex.I * L t)) t) ∧
      Continuous (fun t : ℝ => f t * (Complex.I * L t)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246t_lineder

end LarsenShiftedCarmichael
