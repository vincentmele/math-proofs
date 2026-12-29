import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244g_par_grh (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b μ s ν' θ ε' : ℝ, 0 < a ∧ a < ν₀ ∧ ν₀ < b ∧ b < 1 ∧ 0 < μ ∧ 1 - a < μ ∧ μ < s ∧ s < ν' ∧
      ν' < a ∧ 3 / 4 * ν' < s ∧ 0 < θ ∧ θ < 1 / 2 ∧ 0 < ε' ∧ ε' < 1 ∧
      0 < θ * (1 - (1 - a) / μ - 3 * ε') ∧ 1 - 1 / (2 * b) - ε < θ * (1 - (1 - a) / μ - 3 * ε') := by
  sorry

end GP2aLowerHalf
