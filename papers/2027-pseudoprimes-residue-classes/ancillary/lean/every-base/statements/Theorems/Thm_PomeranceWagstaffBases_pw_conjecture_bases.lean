import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem pw_conjecture_bases :
    ∀ a : ℕ, 2 ≤ a →
      (BaseCondition a → ∀ r m : ℕ, 0 < m → PWConditions a r m → CountForm a r m) ∧
      (¬ BaseCondition a → ∃ r m : ℕ, 0 < m ∧ PWConditions a r m ∧ NoPseudoprimeInClass a r m) := by
  sorry

end PomeranceWagstaffBases
