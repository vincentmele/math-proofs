import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem stable_form :
    ∀ a r m : ℕ, 2 ≤ a → 0 < m →
      ((∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) ↔
        (∀ M : ℕ, 0 < M → m ∣ M → ∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' M)) ∧
      ((∀ M : ℕ, 0 < M → m ∣ M → ∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' M) ↔
        (∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' (Nat.lcm m (2 * a ^ 2 * (a - 1))))) ∧
      ((∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' (Nat.lcm m (2 * a ^ 2 * (a - 1)))) ↔
        CountForm a r m) := by
  sorry

end PomeranceWagstaffBases
