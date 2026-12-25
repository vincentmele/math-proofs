import Mathlib
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_lift (ℓ k : ℕ) (hℓ : ℓ.Prime) (h3 : ℓ ≠ 3) (p q : ℤ) (hpq : (ℓ : ℤ) ∣ q - p)
    (hp : (ℓ : ℤ) ^ k ∣ p ^ 3 - 1) (hq : (ℓ : ℤ) ^ k ∣ q ^ 3 - 1) : (ℓ : ℤ) ^ k ∣ q - p := by
  sorry

end HigherCarmichael
