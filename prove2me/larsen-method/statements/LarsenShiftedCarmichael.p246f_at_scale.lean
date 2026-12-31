import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_at_scale (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hm : 0 < m) (hmo : Odd m) (hms : Squarefree m) (hbm : Int.gcd b m = 1) (hE : ¬ InE (b * m))
    (hq₀ : 0 < q₀) (hq₀e : Even q₀) (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2)
    (hℓ₀ : 0 < ℓ₀) (hpar : a = -1 → Even ℓ₀)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) :
    ∃ (H : ℕ) (y₁ : ℝ) (Jf Pf : ℝ → ℕ) (Nf : ℝ → ℝ), 1 ≤ H ∧ 2 ≤ y₁ ∧
      (∀ y, y₁ ≤ y → y ≤ (Jf y : ℝ) ∧ 2 ≤ Pf y ∧
        Real.log (Pf y) ≤ 7 * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y ∧
        Real.log (Jf y) ≤ 400 * y ^ (1 / 6 - 2 * ι) * Real.log y ∧
        y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y / 100 ≤ Real.log (Nf y) ∧ Real.log (Nf y) ≤ y) ∧
      ∀ η : ℝ, 0 < η → ∃ y₂ : ℝ, ∀ y, y₂ ≤ y → y₁ ≤ y → ∀ J' : ℕ, Jf y ^ 2 ≤ J' → (J' : ℝ) ≤ Nf y ^ ι →
        ((Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))) ^ ((1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) - η) <
          (seedCount a b m q₀ a₀ ℓ₀ ((Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))) : ℝ) := by
  sorry

end LarsenShiftedCarmichael
