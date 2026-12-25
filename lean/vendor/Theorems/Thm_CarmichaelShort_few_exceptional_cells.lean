import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_few_exceptional_cells
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem few_exceptional_cells (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ U₀ X₀ : ℝ, 1 ≤ C₁ ∧ 0 ≤ U₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D T η : ℝ, X ≤ D → 0 ≤ T → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ η ^ 2 * P.card →
    -- K = C₂ X / (η² N log X) with C₂ = 3 (2 + U₀)
    (∀ cells : Finset ((Σ f : ℕ, DirichletCharacter ℂ f) × ℝ),
        (∀ c ∈ cells, IsPrimCond D c.1 ∧ c.2 ∈ exceptionalSet P T η c.1) →
        (∀ c ∈ cells, ∀ c' ∈ cells, c ≠ c' → c.1 = c'.1 → 1 ≤ |c.2 - c'.2|) →
        (cells.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) ∧
    (∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ (exceptionalSet P T η χ).Nonempty) →
        (S.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) ∧
    (∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        ∑ χ ∈ S, (MeasureTheory.volume (exceptionalSet P T η χ)).toReal ≤
          2 * (3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X))) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_few_exceptional_cells

end CarmichaelShort
