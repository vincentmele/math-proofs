import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

open Filter Topology

open Classical in
theorem sec6_step4_sifting_density :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ R : Finset ℕ, R ⊆ primesIcc5 (y1 x) →
      -1 + (1 / 2) * VR R * (1 - η x) * (Lx x - 3 * Real.log (Lx x) - 3 * Real.log (Real.log (Lx x))) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 : ℝ) / p := by
  sorry

end L2MinusVanishing
