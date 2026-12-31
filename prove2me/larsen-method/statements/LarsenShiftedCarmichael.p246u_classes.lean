import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_classes (d d' : ℕ) (hdd : d ≠ d') (a : ℤ) (ha : a = 1 ∨ a = -1) (p : ℕ) (hp : p.Prime) :
    ((Finset.range p).filter (fun r : ℕ => r = 0 ∨ (p : ℤ) ∣ 2 * d * r + a ∨ (p : ℤ) ∣ 2 * d' * r + a)).card ≤ 3 ∧
    1 - ((((Finset.range p).filter (fun r : ℕ => r = 0 ∨ (p : ℤ) ∣ 2 * d * r + a ∨
        (p : ℤ) ∣ 2 * d' * r + a)).card - 1 : ℕ) : ℝ) / p ≤
      (1 - 1 / (p : ℝ)) ^ 2 *
        ((if p = 2 then 4 else 1) * (if p ≠ 2 ∧ p ∣ d * d' then 1 + 6 / (p : ℝ) else 1) *
          (if p ≠ 2 ∧ ¬ p ∣ d * d' ∧ p ∣ ((d : ℤ) - d').natAbs then 1 + 1 / ((p : ℝ) - 2) else 1)) := by
  sorry

end LarsenShiftedCarmichael
