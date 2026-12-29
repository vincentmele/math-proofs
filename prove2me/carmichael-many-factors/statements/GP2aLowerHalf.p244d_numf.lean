import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem p244d_numf (Y B ε : ℝ) (hY : 1 < Y) (hB : 2 < B) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (κ R m n' : ℕ) (D φ : ℝ) (hφ : 0 < φ) (hφD : φ ≤ D) (hκR : κ ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hn : Y ^ (1 - 1 / B - ε / 2) * R ≤ n') (h2 : 8 * (κ : ℝ) ≤ ε * R)
    (h3 : Real.log (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) ≤ ε / 8 * R * Real.log Y) :
    Y ^ ((1 - 1 / B - ε) * (R : ℝ)) ≤
      1 / (10 * φ * ((κ : ℝ) + 1) * Real.sqrt m) * 2 ^ κ * (((m : ℝ) / n')⁻¹) ^ (R - κ) := by
  sorry

end GP2aLowerHalf
