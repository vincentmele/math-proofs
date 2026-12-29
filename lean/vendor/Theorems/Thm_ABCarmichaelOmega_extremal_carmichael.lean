/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.extremal_carmichael`, Prove2Me theorem 14cdb0fe-224e-5491-8e98-cabc4d766142
  https://prove2.me/theorems/14cdb0fe-224e-5491-8e98-cabc4d766142
Statement by vincentmele, published 2026-12-25 04:32 UTC.
Proof used: accepted submission 9eb7b04d-7229-43f3-b08c-8e12673afff0 by vincentmele,
  submitted 2026-12-25 04:41 UTC, accepted 2026-12-25 04:47 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_extremal_carmichael.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_extremal_carmichael`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_extremal_carmichael
open ABCarmichael

namespace ABCarmichaelOmega

theorem extremal_carmichael (hGRH : GRHStatement) :
    ((∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsABCarmichael 1 1 n →
        (n.primeFactors.card : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 + η) ∧
      (∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ IsABCarmichael 1 1 n ∧
        1 - η ≤ (n.primeFactors.card : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ∧
    ((∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsABCarmichael 1 1 n →
        1 - η ≤ Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log (Real.log (n : ℝ))) ∧
      (∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ IsABCarmichael 1 1 n ∧
        Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log (Real.log (n : ℝ)) ≤ 1 + η)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_extremal_carmichael

end ABCarmichaelOmega
