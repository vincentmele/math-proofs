/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.rankin_lambda_sum`, Prove2Me theorem 55ad6f16-8f64-559e-a6b3-85253730eba7
  https://prove2.me/theorems/55ad6f16-8f64-559e-a6b3-85253730eba7
Statement by vincentmele, published 2026-12-27 02:25 UTC.
Proof used: accepted submission ec20c2bd-afc8-4c8a-a85f-b3ebb0f14b3c by vincentmele,
  submitted 2026-12-27 13:30 UTC, accepted 2026-12-27 13:32 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_rankin_lambda_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_rankin_lambda_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_rankin_lambda_sum

namespace GP2aLowerHalf

theorem rankin_lambda_sum :
    ∃ c : ℝ → ℝ, (∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < c σ) ∧
      (∀ K : Set ℝ, K ⊆ Set.Ioo 0 1 → IsCompact K → BddAbove (c '' K)) ∧
      ∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ, 3 ≤ x → ∀ X' : ℝ, 1 ≤ X' → X' ≤ x → ∀ k : ℕ, 1 ≤ k →
        ∑ m ∈ (Finset.Icc 1 ⌊X'⌋₊).filter (fun m => Squarefree m ∧ m.primeFactors.card ≤ k),
            (1 : ℝ) / (carmLambda m : ℝ) ≤
          ((k : ℝ) + 1) * (1 + Real.log X') * X' ^ σ * Real.exp (c σ * k * Real.log x ^ (1 - σ)) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_rankin_lambda_sum

end GP2aLowerHalf
