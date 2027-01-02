import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem necessity :
    ∀ a r m n : ℕ, 2 ≤ a → 0 < m → n ≡ r [MOD m] → IsPseudoprime a n → PWConditions a r m := by
  sorry

end PomeranceWagstaffBases
