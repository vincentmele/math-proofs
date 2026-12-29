import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

open Filter Topology

theorem cor_1_4 :
    Tendsto (fun x : ℝ => ((Zcount x : ℝ) - x / 6) / x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => ((Vstar x : ℝ) - x / 3) / x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => (x / 6 - (Zcount x : ℝ)) / (V1count x : ℝ)) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      c * x * Real.log x ^ (-ε) ≤ x / 6 - (Zcount x : ℝ) := by
  sorry

end L2MinusVanishing
