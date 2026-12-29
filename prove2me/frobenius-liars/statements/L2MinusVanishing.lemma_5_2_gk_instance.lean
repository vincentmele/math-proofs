import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

open Filter Topology

theorem lemma_5_2_gk_instance (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hf1 : ∀ n : ℕ, ‖f n‖ ≤ 1) (α : ℂ)
    (hpnt : ∃ C' : ℝ, ∀ x : ℝ, 2 ≤ x →
      ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ) - α * x‖ ≤
        C' * x / Real.log x ^ (5 / 2 : ℝ)) :
    ∃ c : Fin 3 → ℂ, ∃ C : ℝ,
      Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime,
          (∑' j : ℕ, f (p ^ j) / (p : ℂ) ^ j) * (((1 - 1 / (p : ℝ) : ℝ) : ℂ) ^ α)) atTop (𝓝 (c 0)) ∧
      ∀ x : ℝ, 2 ≤ x →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n -
            x * ∑ j : Fin 3, c j * (Real.log x : ℂ) ^ (α - (j : ℕ) - 1) / Complex.Gamma (α - (j : ℕ))‖ ≤
          C * x * Real.log x ^ (-(5 / 2 : ℝ)) := by
  sorry

end L2MinusVanishing
