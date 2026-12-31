import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246q_plus_kills : ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∃ Y₀ : ℕ, ∀ Y Z : ℕ, Y₀ ≤ Y → Y ≤ Z →
    (Z : ℝ) ≤ (Y : ℝ) ^ (1 + η) →
    ({p : ℕ | p.Prime ∧ Z < p ∧ p ≤ 2 * Z ∧ ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ p + 1}.ncard : ℝ) ≤
      C * η * Z / Real.log Z := by
  sorry

end LarsenShiftedCarmichael
