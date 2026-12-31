/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246h_rosser_cert_half`, Prove2Me theorem cb903757-fd5c-509e-bf40-967ee3e7bde9
  https://prove2.me/theorems/cb903757-fd5c-509e-bf40-967ee3e7bde9
Statement by vincentmele, published 2026-12-29 19:01 UTC.
Proof used: accepted submission eb69a218-5bf0-4776-8284-37b5841fb04c by vincentmele,
  submitted 2026-12-29 19:02 UTC, accepted 2026-12-29 19:03 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246h_rosser_cert_half.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 19:01 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246h_rosser_cert_half`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246h_rosser_cert_half

namespace LarsenShiftedCarmichael

theorem p246h_rosser_cert_half (P D : ℕ) (hP : Squarefree P) (hD : ∀ p ∈ P.primeFactors, p < D)
    (n : ℕ) (hn : n ∣ P) :
    ∑ d ∈ n.divisors, (if d ∈ P.divisors ∧ d < D ∧
          ∀ p ∈ d.primeFactors, Even (d.primeFactors.filter (fun q => p ≤ q)).card →
            (d.primeFactors.filter (fun q => p ≤ q)).prod id * p < D
        then (-1 : ℝ) ^ d.primeFactors.card else 0) ≤
      if n = 1 then 1 else 0 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246h_rosser_cert_half

end LarsenShiftedCarmichael
