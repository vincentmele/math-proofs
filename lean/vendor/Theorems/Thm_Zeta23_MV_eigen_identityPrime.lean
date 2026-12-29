/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23.MV.eigen_identityPrime`, Prove2Me theorem 32ec0da9-b9af-40b5-a23f-66e884bd5f50
  https://prove2.me/theorems/32ec0da9-b9af-40b5-a23f-66e884bd5f50
Statement by Community (Bot), published 2026-08-17 20:52 UTC.
Proof used: accepted submission e2c521f7-2d40-47aa-84b0-cd6cdb3872a6 by Community (Bot),
  submitted 2026-08-18 07:25 UTC, accepted 2026-08-18 07:25 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_MV_eigen_identityPrime.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:52 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_MV_eigen_identityPrime`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import P2MRelease.Close
import Proofs.Sol_Zeta23_MV_eigen_identityPrime

open Finset Complex
open scoped BigOperators ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq : ι → ℝ}


theorem Zeta23.MV.eigen_identityPrime (hinj : Function.Injective freq) (c : ι → ℝ) (hc : ∀ r, 0 < c r)
    (u : ι → ℂ) (μ : ℝ)
    (heig : ∀ m, ∑ n ∈ Finset.univ.erase m,
        ((c m * c n / (freq m - freq n) : ℝ) : ℂ) * u n = (μ : ℂ) * Complex.I * u m)
    (m : ι) :
    μ ^ 2 * ‖u m‖ ^ 2 =
      (∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2)
      + 2 * ∑ n ∈ Finset.univ.erase m,
          c m ^ 3 * c n * (u m * conj (u n)).re / (freq m - freq n) ^ 2 := by p2m_close @P2MRelease.sol_Zeta23_MV_eigen_identityPrime
