import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246z_two_part (k T : ℕ) (hk4 : k % 4 = 2)
    (hT : ∀ p : ℕ, p.Prime → p ∣ k / 2 → ¬ 2 ^ T ∣ p - 1) :
    padicValNat 2 (Nat.totient k) ≤ (T - 1) * (k / 2).primeFactors.card := by
  sorry

end LarsenShiftedCarmichael
