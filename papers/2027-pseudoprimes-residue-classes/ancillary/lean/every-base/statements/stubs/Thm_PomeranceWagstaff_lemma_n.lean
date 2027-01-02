import Mathlib
import Definitions.Def_PomeranceWagstaff

open scoped Nat

namespace PomeranceWagstaff

theorem lemma_n :
    ∀ a r m : ℕ, 2 ≤ a → 0 < m → Even (Nat.gcd r m) →
      (∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) → CondH a r m ∧ CondIIIstar a r m := by
  sorry

end PomeranceWagstaff
