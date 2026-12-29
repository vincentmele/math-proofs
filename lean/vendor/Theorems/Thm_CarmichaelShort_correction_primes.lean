/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.correction_primes`, Prove2Me theorem 7039e4f0-59e5-5a88-bfaf-31381db9dcee
  https://prove2.me/theorems/7039e4f0-59e5-5a88-bfaf-31381db9dcee
Statement by vincentmele, published 2026-12-22 21:24 UTC.
Proof used: accepted submission c6f37dd6-b006-488a-9b60-af28d0924eec by vincentmele,
  submitted 2026-12-23 07:02 UTC, accepted 2026-12-23 07:13 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_correction_primes.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_correction_primes`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_correction_primes
open Real Filter
open scoped Topology

namespace CarmichaelShort

open Classical in
theorem correction_primes (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ U₀ X₀ : ℝ, 1 ≤ C₁ ∧ 0 ≤ U₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D T η : ℝ, X ≤ D → 0 ≤ T → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ η ^ 2 * P.card →
    ∀ (Q₀ : Finset ℕ) (k : ℕ), 1 ≤ k →
    (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) →
    12 * k * (k + Q₀.card) * Real.log X ≤ X →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        (∑ χ ∈ S.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖) +
          ∑ χ ∈ S, ∫ ω in exceptionalSet' P T η χ,
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ ≤
          9 / 2 * (3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) * (0.77 : ℝ) ^ k := by
  p2m_close @P2MRelease.sol_CarmichaelShort_correction_primes

end CarmichaelShort
