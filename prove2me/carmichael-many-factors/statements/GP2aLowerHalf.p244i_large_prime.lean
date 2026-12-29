import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem p244i_large_prime (x s : ℝ) (hx : 1 ≤ x) (h2 : 2 ≤ x ^ s) :
    ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℝ) ≤ x ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ x ^ s < (p : ℝ)}.ncard : ℝ) ≤ 2 * x ^ (1 - s) := by
  sorry

end GP2aLowerHalf
