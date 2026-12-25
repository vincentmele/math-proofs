import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_glue (α : ℝ) (hα₀ : 0 < α) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs : 0 ≤ 1 - α - ε / 2)
    (F : ℝ → ℝ) (hF : Monotone F)
    (key : ∀ᶠ x : ℝ in atTop,
      (x ^ ((1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (⌈x ^ α * Real.log x⌉₊ : ℝ))) ^ (1 - α - ε / 2) ≤
        F (x ^ ((1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (⌈x ^ α * Real.log x⌉₊ : ℝ)))) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤ F T := by
  sorry

end ABCarmichael
