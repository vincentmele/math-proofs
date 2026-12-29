import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem lcmUpTo_facts :
    (∀ y : ℝ, 1 ≤ y → ∀ n : ℕ, 1 ≤ n → (n ∣ lcmUpTo y ↔ (primePowerPart n : ℝ) ≤ y)) ∧
    (∀ y : ℝ, 1 ≤ y → ∀ Y : ℝ, 1 < Y →
      ((supply Y y).card : ℤ) = (PiStar Y y : ℤ) - (PiStar (Real.sqrt Y) y : ℤ)) ∧
    (∀ Cπ : ℝ, 1 ≤ Cπ →
      (∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Cπ * t / Real.log t) →
      ∀ y : ℝ, 2 ≤ y →
        Real.log (lcmUpTo y : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log y ∧
          (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log y ≤ Cπ * y) := by
  sorry

end GP2aLowerHalf
