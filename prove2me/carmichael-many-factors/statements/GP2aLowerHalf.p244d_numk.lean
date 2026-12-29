import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem p244d_numk (κ N n' m : ℕ) (K : ℝ) (hκ : 1 ≤ κ) (hm : 1 ≤ m) (hn' : n' + 3 * κ = N)
    (h4 : 4 * m ≤ n') (hρ : 12 * (κ : ℝ) * m ≤ 0.18 * n') (hK : 0 ≤ K)
    (hKb : ((κ : ℝ) + 1) * K * (0.71 : ℝ) ^ κ ≤ 1 / 100) :
    ((1 - 2 * ((m : ℝ) / n')) ^ (N - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ κ * K * Real.sqrt (Real.pi / (6 * m))) ≤
        1 / (40 * ((κ : ℝ) + 1) * Real.sqrt m) := by
  sorry

end GP2aLowerHalf
