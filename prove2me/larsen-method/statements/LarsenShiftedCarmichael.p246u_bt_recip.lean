import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_bt_recip :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (A B : ℝ), 1 ≤ r → 2 * (r : ℝ) ≤ A → A ≤ B →
      ∑ ℓ ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ A < (ℓ : ℝ) ∧ ℓ ≡ 1 [MOD r]), (1 : ℝ) / ℓ ≤
        C * (Real.log (B / A) + 1) / (Nat.totient r * Real.log (A / r)) := by
  sorry

end LarsenShiftedCarmichael
