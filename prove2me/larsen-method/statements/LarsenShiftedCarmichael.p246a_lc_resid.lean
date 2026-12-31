import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace LarsenShiftedCarmichael

theorem p246a_lc_resid (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) :
    ∃ (ρ : ℤ) (μ : ℕ), 0 < μ ∧ r = (Int.gcd r m : ℤ) * ρ ∧ m = Int.gcd r m * μ ∧
      Int.gcd ρ μ = 1 ∧ Odd (Int.gcd r m) ∧
      (3 ∣ lambdaA (-1) (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m) ∧
      (¬ 3 ∣ lambdaA (-1) (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m → Int.gcd r m % 3 = 1) ∧
      (¬ 4 ∣ lambdaA (-1) (Int.gcd r m) → Int.gcd r m % 4 = 1) ∧
      (3 ∣ lambdaA (-1) (Int.gcd r m) → 3 ∣ m → r % 3 = 2) ∧
      (4 ∣ lambdaA (-1) (Int.gcd r m) → 4 ∣ m → r % 4 = 3) ∧
      (3 ∣ Int.gcd r m → 3 ∣ μ → ρ % 3 = 1) ∧
      (3 ∣ μ → ρ % 3 ≠ 0) ∧ (2 ∣ μ → ρ % 2 = 1) ∧ (4 ∣ m → 4 ∣ μ) ∧
      (3 ∣ m → 3 ∣ Int.gcd r m ∨ 3 ∣ μ) := by
  sorry

end LarsenShiftedCarmichael
