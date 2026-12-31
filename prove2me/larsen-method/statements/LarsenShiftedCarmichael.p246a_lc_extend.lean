import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace LarsenShiftedCarmichael

theorem p246a_lc_extend (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpm : m + 1 < p)
    (hpg : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Int.gcd r m → ¬ ℓ ∣ p + 1)
    (hpr : ((Nat.gcd m (p + 1) : ℕ) : ℤ) ∣ r + 1) :
    ∃ r₁ : ℤ, r₁ ≡ r [ZMOD m] ∧ r₁ ≡ 0 [ZMOD p] ∧ IsLCCompatible r₁ (p * m) ∧
      Int.gcd r₁ ((p * m : ℕ) : ℤ) = p * Int.gcd r m ∧
      lambdaA (-1) (p * Int.gcd r m) = Nat.lcm (lambdaA (-1) (Int.gcd r m)) (p + 1) := by
  sorry

end LarsenShiftedCarmichael
