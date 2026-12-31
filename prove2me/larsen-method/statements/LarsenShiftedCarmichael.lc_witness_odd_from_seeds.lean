import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace LarsenShiftedCarmichael

theorem lc_witness_odd_from_seeds (hS : SeedProperty (1 / 108)) (m : ℕ) (hm : 0 < m) (r : ℤ) (M : ℕ)
    (hW : LCOddOrderWitness r m M) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧
          (n : ℝ) ≤ x}.ncard : ℝ) := by
  sorry

end LarsenShiftedCarmichael
