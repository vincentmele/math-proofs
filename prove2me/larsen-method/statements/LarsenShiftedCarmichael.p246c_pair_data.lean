import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246c_pair_data (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (T n₂ n₃ : ℕ)
    (hn₂ : 2 ^ 100 < n₂) (hbn : (b.natAbs : ℝ) < (n₂ : ℝ) ^ ((1 : ℝ) / 100))
    (hn₃ : (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100)) (p₂ p₃ : ℕ)
    (hp₂ : p₂ ∈ P2set a T n₂) (hp₃ : p₃ ∈ P3set a b T n₂ n₃) :
    p₂.Prime ∧ p₃.Prime ∧ p₂ < p₃ ∧ 3 ≤ p₂ ∧ b.natAbs < p₂ ∧
      (p₂ : ℤ) = 2 * (halfShift a p₂ : ℤ) + a ∧ (p₃ : ℤ) = 2 * (halfShift a p₃ : ℤ) + a ∧
      Odd (halfShift a p₂) ∧ Odd (halfShift a p₃) ∧ halfShift a p₂ < p₃ ∧
      (∀ ℓ ∈ (halfShift a p₂).primeFactors, b.natAbs < ℓ) ∧ (∀ ℓ ∈ (halfShift a p₃).primeFactors, p₂ < ℓ) ∧
      Nat.Coprime (halfShift a p₂) p₂ ∧ Nat.Coprime (halfShift a p₃) p₃ := by
  sorry

end LarsenShiftedCarmichael
