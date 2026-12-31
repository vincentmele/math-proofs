import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246c_shift_data (a : ℤ) (ha : a = 1 ∨ a = -1) (T n p : ℕ) (hn : 2 ^ 100 < n) (hp : p.Prime)
    (hnp : n ≤ p) (hp2 : p < 2 * n) (hT : InTT T (halfShift a p))
    (hmin : (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ)) :
    (p : ℤ) = 2 * (halfShift a p : ℤ) + a ∧ Odd p ∧ Odd (halfShift a p) ∧ halfShift a p ≤ n ∧
      (∀ ℓ ∈ (halfShift a p).primeFactors, (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ℓ) ∧
      (halfShift a p).primeFactors.card ≤ 100 := by
  sorry

end LarsenShiftedCarmichael
