/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.t12_correction_T0`, Prove2Me theorem ca6e2b96-8bea-52c7-bd4f-13df46260c7e
  https://prove2.me/theorems/ca6e2b96-8bea-52c7-bd4f-13df46260c7e
Statement by vincentmele, published 2026-12-23 04:57 UTC.
Proof used: accepted submission 4fb42eb1-41e1-4161-a7db-85d98c264e3b by vincentmele,
  submitted 2026-12-23 05:12 UTC, accepted 2026-12-23 05:13 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_t12_correction_T0.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_t12_correction_T0`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_t12_correction_T0
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem t12_correction_T0 (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card →
    ∀ (Q₀ : Finset ℕ) (k : ℕ), 1 ≤ k →
    (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) →
    1000 * k * (k + Q₀.card) * Real.log X ≤ X →
    8 * (15 * X / (η ^ 2 * P.card * Real.log X)) * (0.77 : ℝ) ^ k ≤ 1 / 2 →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ χ.1 ≠ 1 ∧ η * P.card ≤ ‖∑ p ∈ P, χ.2 (p : ZMod χ.1)‖) →
        ∑ χ ∈ S, ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖ < 1 / 8 := by
  p2m_close @P2MRelease.sol_CarmichaelShort_t12_correction_T0

end CarmichaelShort
