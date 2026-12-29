import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_sec6_step1_exceptional
import Theorems.Thm_L2MinusVanishing_p245k_type_bound
import Theorems.Thm_L2MinusVanishing_p245k_sum_types
import Theorems.Thm_L2MinusVanishing_p245k_type_exists

namespace L2MinusVanishing

open Classical in
theorem p245k_decomp : ∃ B x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    (V1count x : ℝ) ≤ x * Real.exp (-(Lx x ^ 3) / 5) +
      B * x * ∑ R ∈ (primesIcc5 (y1 x)).powerset, rhoR (y1 x) R *
        ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ)) := by
  sorry

end L2MinusVanishing
