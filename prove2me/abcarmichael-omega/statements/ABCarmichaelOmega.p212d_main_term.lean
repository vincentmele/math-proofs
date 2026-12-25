import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212d_main_term {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hmn : m < P'.card) (ρ : ℝ) (hρ : ρ = (m : ℝ) / P'.card) :
    3 / (20 * ((k : ℝ) + 1) * Real.sqrt m) ≤
      subsetProductSizeProb P' qs ρ 1 0 (m + k / 2) := by
  sorry

end ABCarmichaelOmega
