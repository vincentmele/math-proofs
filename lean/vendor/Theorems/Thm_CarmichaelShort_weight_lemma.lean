import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_weight_lemma
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem weight_lemma (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) :
    ∃ Ψ Φ : ℝ → ℝ, Continuous Ψ ∧ (∀ v, 0 ≤ Ψ v ∧ Ψ v ≤ 1) ∧ (∀ v, v ∉ Set.Ioo 0 h → Ψ v = 0) ∧
      Continuous Φ ∧ (∀ ω, Φ (-ω) = Φ ω) ∧ MeasureTheory.Integrable Φ ∧
      -- (a)
      (∀ ω : ℝ, ∫ v : ℝ, (Ψ v : ℂ) * Complex.exp (-(Complex.I * ω * v)) =
          Complex.exp (-(Complex.I * ω * h / 2)) * (Φ ω : ℂ)) ∧
      -- (b)
      (∀ ω : ℝ, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) ∧
      -- (c)
      (∀ ω : ℝ, 1 ≤ Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) →
          |Φ ω| ≤ h / 2 * Real.exp 4 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) *
            Real.exp (-(2 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2))))) ∧
      -- (d)
      (∀ T : ℝ, 0 < T → 1 ≤ Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) →
          ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤
            10 ^ 3 * (Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) + 1) ^ 2 *
              Real.exp (-(2 * Real.sqrt (3 * h * T / (2 * Real.pi ^ 2))))) ∧
      -- (e)
      (∀ v : ℝ, (Ψ v : ℂ) =
          (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, (Φ ω : ℂ) * Complex.exp (Complex.I * ω * (v - h / 2))) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_weight_lemma

end CarmichaelShort
