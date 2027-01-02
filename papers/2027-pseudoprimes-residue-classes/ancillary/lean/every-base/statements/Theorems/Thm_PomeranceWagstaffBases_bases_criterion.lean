import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem bases_criterion :
    ∀ a : ℕ, 2 ≤ a →
      ((∀ r m : ℕ, 0 < m → Even (Nat.gcd r m) → PWConditions a r m → CondIIIstar a r m) ↔
        BaseCondition a) := by
  sorry

end PomeranceWagstaffBases
